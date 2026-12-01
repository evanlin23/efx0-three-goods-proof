import EFX.Bridge
import EFX.CoreCase
import EFX.Exchanges

/-!
# Section 6: the algorithm, and Theorem 1

This file follows Section 6 of `paper/k3-short/main.tex`.

**The algorithm.** `run` peels (Section 2): while at least two agents remain, the first agent that can be peeled
leaves with nothing or with its favorite remaining good (`findPeel`); one remaining agent takes everything. If nobody
can be peeled, `core` runs on the remaining agents and goods with the ranking `rankingOf`: the draft of Lemma 2 in
the order of `agents`, then `loop`, which repeats `step`:
1. if (NC) fails for some `x`, apply Lemma 4 to the first such `x` (shift along the augmenting path, or rotate the
   envy cycle it meets);
2. otherwise, if some source can absorb the pool, or every agent holds its pair, stop with the first such agent;
3. otherwise rotate the exchange cycle of Theorem 3.
When the loop stops at `o`, the output is the completion of `o` (Definition 4).

**Results.**
- `loop_spec`: from a valid partial allocation, the loop stops within `4n + 1` steps at a valid partial allocation
  that satisfies (NC) and at an agent `o` that can absorb the pool (or every agent holds its pair); every exchange
  raises the potential by at least one, so there are at most `4n` exchanges (`coreExchanges_le`).
- `core_correct`: in the core case, `core` returns a complete EFX₀ allocation.
- `run_correct` (**Theorem 1**, lists): if every agent positively values at most three goods, `run` returns a
  complete EFX₀ allocation.
- `algorithm`, `main` (**Theorem 1**, the model of `EFX/Model.lean`): for every instance with `n ≥ 1` agents in
  which every agent positively values at most three goods, `algorithm I hn` is EFX₀ (`Inst.EFX0`; an allocation of
  the model gives every good to an agent, so it is complete). `efx0_exists`: such an allocation exists.
- `example_output`: the example of Appendix A.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EFX

variable {A G : Type} [DecidableEq A] [DecidableEq G]

/-- One step of the loop: stop at an agent, or move to a new partial allocation. -/
inductive Step (A : Type) where
  | done (o : A)
  | next (r : A → Nat)

/-- **One step of the loop** (Section 6). -/
def step (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) : Step A :=
  match agents.find? (fun x => decide (r x = 3 ∧ R.b x ∈ pool R agents goods r ∧ R.c x ∈ pool R agents goods r)) with
  | some x =>
    match walk (firstEnvier R agents r) (agents.length + 1) [x] with
    | .path js => .next (shift R r x js)
    | .cycle C => .next (rotate R r C (cnext C) (fun _ => none))
  | none =>
    match agents.find? (fun o => decide (CanAbsorb R agents goods r o)) with
    | some o => .done o
    | none =>
      match agents.find? (fun i => decide (r i ≠ 4)) with
      | some _ =>
        .next (rotate R r (improveCycle R agents goods r) (cnext (improveCycle R agents goods r))
          (improveLabel R agents goods r (improveCycle R agents goods r)))
      | none =>
        match agents with
        | o :: _ => .done o
        | [] => .next r

/-- **The loop**: repeat `step` until it stops, with at most `fuel` steps. -/
def loop (R : Ranking A G) (agents : List A) (goods : List G) : Nat → (A → Nat) → Option (A × (A → Nat))
  | 0, _ => none
  | fuel + 1, r =>
    match step R agents goods r with
    | .done o => some (o, r)
    | .next r' => loop R agents goods fuel r'

/-- The number of exchanges the loop makes. -/
def loopExchanges (R : Ranking A G) (agents : List A) (goods : List G) : Nat → (A → Nat) → Nat
  | 0, _ => 0
  | fuel + 1, r =>
    match step R agents goods r with
    | .done _ => 0
    | .next r' => loopExchanges R agents goods fuel r' + 1

/-- The core of the algorithm: the draft, the loop, and the completion. `d` is a default agent, never used in the
core case. -/
def core (R : Ranking A G) (agents : List A) (goods : List G) (d : A) : G → A :=
  match loop R agents goods (4 * agents.length + 1) (draft R agents) with
  | some (o, r) => completion R agents goods r o
  | none => fun _ => d

/-- The number of exchanges of the core. -/
def coreExchanges (R : Ranking A G) (agents : List A) (goods : List G) : Nat :=
  loopExchanges R agents goods (4 * agents.length + 1) (draft R agents)

/-- The potential is at most `4n`: every rank is at most `4`. -/
theorem potential_le {agents : List A} {r : A → Nat} (h : ∀ i ∈ agents, r i ≤ 4) :
    potential agents r ≤ 4 * agents.length := by
  induction agents with
  | nil => simp [potential]
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [potential, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega

/-- If the ranks of a nonempty list `S` of listed agents go up and every other rank stays the same, the potential
goes up. -/
theorem potential_lt {agents S : List A} {r r' : A → Nat} (hS : S ≠ []) (hSa : ∀ j ∈ S, j ∈ agents)
    (hup : ∀ j ∈ S, r j < r' j) (hsame : ∀ i, i ∉ S → r' i = r i) :
    potential agents r < potential agents r' := by
  unfold potential
  apply sum_map_lt
  · intro i _
    by_cases hi : i ∈ S
    · exact Nat.le_of_lt (hup i hi)
    · rw [hsame i hi]; exact Nat.le_refl _
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil S hS
    exact ⟨j, hSa j hj, hup j hj⟩

/-- **One step of the loop** (Section 6). From a valid partial allocation, `step` either stops at an agent `o`, and
then (NC) holds and `o` can absorb the pool or every agent holds its pair, or moves to a valid partial allocation
of higher potential (Lemmas 4 and 5, Theorem 3). -/
theorem step_spec {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat}
    (hWF : R.WF agents goods) (hag : agents.Nodup) (hne : agents ≠ [])
    (hP : IsPartial R agents r) (hV : Valid R agents r) :
    match step R agents goods r with
    | .done o => NC R agents goods r ∧
        (CanAbsorb R agents goods r o ∨ (o ∈ agents ∧ ∀ i ∈ agents, r i = 4))
    | .next r' => IsPartial R agents r' ∧ Valid R agents r' ∧ potential agents r < potential agents r' := by
  unfold step
  cases h1 : agents.find?
      (fun x => decide (r x = 3 ∧ R.b x ∈ pool R agents goods r ∧ R.c x ∈ pool R agents goods r)) with
  | some x =>
    have hx := List.find?_some h1
    have hxa := List.mem_of_find?_eq_some h1
    simp only [decide_eq_true_eq] at hx
    have hA := augmentingPath hP hV hxa hx.1 hx.2.1 hx.2.2
    dsimp only
    cases hw : walk (firstEnvier R agents r) (agents.length + 1) [x] with
    | path js =>
      rw [hw] at hA
      obtain ⟨hjs, hjsa, hP', hV', hup, hsame⟩ := hA
      exact ⟨hP', hV', potential_lt hjs hjsa hup hsame⟩
    | cycle C =>
      rw [hw] at hA
      obtain ⟨hC, hCyc⟩ := hA
      obtain ⟨hP', hV', hup, hsame⟩ := rotation hP hV hCyc
      exact ⟨hP', hV', potential_lt hC hCyc.2.1 hup hsame⟩
  | none =>
    have hNC : NC R agents goods r := by
      intro x hx hx3 hbc
      have := List.find?_eq_none.mp h1 x hx
      simp only [decide_eq_true_eq] at this
      exact this ⟨hx3, hbc⟩
    dsimp only
    cases h2 : agents.find? (fun o => decide (CanAbsorb R agents goods r o)) with
    | some o =>
      have ho := List.find?_some h2
      simp only [decide_eq_true_eq] at ho
      exact ⟨hNC, Or.inl ho⟩
    | none =>
      have hno : ∀ o ∈ agents, ¬ CanAbsorb R agents goods r o := by
        intro o ho hab
        have := List.find?_eq_none.mp h2 o ho
        simp only [decide_eq_true_eq] at this
        exact this hab
      dsimp only
      cases h3 : agents.find? (fun i => decide (r i ≠ 4)) with
      | some s =>
        have hs := List.find?_some h3
        have hsa := List.mem_of_find?_eq_some h3
        simp only [decide_eq_true_eq] at hs
        obtain ⟨hne', hCyc⟩ := improvement ⟨s, hsa, hs⟩ hno
        obtain ⟨hP', hV', hup, hsame⟩ := rotation hP hV hCyc
        exact ⟨hP', hV', potential_lt hne' hCyc.2.1 hup hsame⟩
      | none =>
        have hall : ∀ i ∈ agents, r i = 4 := by
          intro i hi
          have := List.find?_eq_none.mp h3 i hi
          simp only [decide_eq_true_eq, Classical.not_not] at this
          exact this
        dsimp only
        cases agents with
        | nil => exact absurd rfl hne
        | cons o _ => exact ⟨hNC, Or.inr ⟨List.mem_cons_self .., hall⟩⟩

/-- The loop with any fuel larger than `4n - Φ` stops as `loop_spec` says. -/
theorem loop_spec_aux {R : Ranking A G} {agents : List A} {goods : List G}
    (hWF : R.WF agents goods) (hag : agents.Nodup) (hgd : goods.Nodup) (hne : agents ≠ []) :
    ∀ (fuel : Nat) (r : A → Nat), IsPartial R agents r → Valid R agents r →
      4 * agents.length < potential agents r + fuel →
      ∃ o r', loop R agents goods fuel r = some (o, r') ∧
        IsPartial R agents r' ∧ Valid R agents r' ∧ NC R agents goods r' ∧
        (CanAbsorb R agents goods r' o ∨ (o ∈ agents ∧ ∀ i ∈ agents, r' i = 4))
  | 0, r, hP, _, hlt => by
    have := potential_le hP.1
    omega
  | fuel + 1, r, hP, hV, hlt => by
    have hs := step_spec hWF hag hne hP hV
    cases h : step R agents goods r with
    | done o =>
      rw [h] at hs
      exact ⟨o, r, by simp [loop, h], hP, hV, hs⟩
    | next r' =>
      rw [h] at hs
      obtain ⟨hP', hV', hlt'⟩ := hs
      obtain ⟨o, r'', hl, hrest⟩ := loop_spec_aux hWF hag hgd hne fuel r' hP' hV' (by omega)
      exact ⟨o, r'', by simp [loop, h, hl], hrest⟩

/-- **The loop ends.** From a valid partial allocation, within `4n + 1` steps the loop stops at an agent `o` and a
valid partial allocation that satisfies (NC), at which `o` can absorb the pool or every agent holds its pair. -/
theorem loop_spec {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat}
    (hWF : R.WF agents goods) (hag : agents.Nodup) (hgd : goods.Nodup) (hne : agents ≠ [])
    (hP : IsPartial R agents r) (hV : Valid R agents r) :
    ∃ o r', loop R agents goods (4 * agents.length + 1 - potential agents r) r = some (o, r') ∧
      IsPartial R agents r' ∧ Valid R agents r' ∧ NC R agents goods r' ∧
      (CanAbsorb R agents goods r' o ∨ (o ∈ agents ∧ ∀ i ∈ agents, r' i = 4)) := by
  have := potential_le hP.1
  exact loop_spec_aux hWF hag hgd hne _ r hP hV (by omega)

/-- Every exchange raises the potential, which stays at most `4n`: the exchanges plus the potential are at most
`4n`. -/
theorem loopExchanges_le {R : Ranking A G} {agents : List A} {goods : List G}
    (hWF : R.WF agents goods) (hag : agents.Nodup) (hgd : goods.Nodup) (hne : agents ≠ []) :
    ∀ (fuel : Nat) (r : A → Nat), IsPartial R agents r → Valid R agents r →
      loopExchanges R agents goods fuel r + potential agents r ≤ 4 * agents.length
  | 0, r, hP, _ => by
    have := potential_le hP.1
    simp only [loopExchanges]
    omega
  | fuel + 1, r, hP, hV => by
    have hs := step_spec hWF hag hne hP hV
    cases h : step R agents goods r with
    | done o =>
      have := potential_le hP.1
      simp only [loopExchanges, h]
      omega
    | next r' =>
      rw [h] at hs
      obtain ⟨hP', hV', hlt'⟩ := hs
      have := loopExchanges_le hWF hag hgd hne fuel r' hP' hV'
      simp only [loopExchanges, h]
      omega

/-- **At most `4n` exchanges.** -/
theorem coreExchanges_le {R : Ranking A G} {agents : List A} {goods : List G}
    (hWF : R.WF agents goods) (hag : agents.Nodup) (hgd : goods.Nodup) (hne : agents ≠ []) :
    coreExchanges R agents goods ≤ 4 * agents.length := by
  obtain ⟨hP, hV, _⟩ := draft_valid (R := R) hag
  have := loopExchanges_le hWF hag hgd hne (4 * agents.length + 1) (draft R agents) hP hV
  unfold coreExchanges
  omega

/-- In the core case, the core returns a complete EFX₀ allocation. -/
theorem core_correct {R : Ranking A G} {agents : List A} {goods : List G} {v : A → G → Nat} (d : A)
    (hWF : R.WF agents goods) (hag : agents.Nodup) (hgd : goods.Nodup) (hne : agents ≠ [])
    (hv : R.Core agents goods v) :
    IsAllocation agents goods (core R agents goods d) ∧ EFX0L v agents goods (core R agents goods d) := by
  obtain ⟨hP, hV, _⟩ := draft_valid (R := R) hag
  obtain ⟨o, r', hl, hP', hV', hNC, ho⟩ :=
    loop_spec_aux hWF hag hgd hne (4 * agents.length + 1) (draft R agents) hP hV (by omega)
  unfold core
  rw [hl]
  exact completion_efx0 hWF hag hgd hv hP' hV' hNC ho

/-- **The algorithm** over lists (Section 6): peel while at least two agents remain, then run the core. `d` is a
default agent, used only when no agent is listed. -/
def run (v : A → G → Nat) (d : A) : Nat → List A → List G → G → A
  | 0, _, _ => fun _ => d
  | fuel + 1, agents, goods =>
    match agents with
    | [] => fun _ => d
    | [i] => fun _ => i
    | i :: j :: rest =>
      match findPeel v goods (i :: j :: rest) with
      | some (k, P) => addBundle k P (run v d fuel ((i :: j :: rest).erase k) (without goods P))
      | none =>
        match goods with
        | [] => fun _ => d
        | g₀ :: _ => core (rankingOf v goods g₀) (i :: j :: rest) goods d

/-- The goods outside `P` are duplicate-free if the goods are. -/
theorem without_nodup {goods : List G} (hgd : goods.Nodup) : ∀ P : Option G, (without goods P).Nodup
  | none => hgd
  | some p => hgd.erase p

/-- The goods outside `P` form a sublist of the goods. -/
theorem without_sublist (goods : List G) : ∀ P : Option G, (without goods P).Sublist goods
  | none => List.Sublist.refl _
  | some _ => List.erase_sublist

/-- **Theorem 1** (lists). If every listed agent positively values at most three of the listed goods, `run` returns
a complete EFX₀ allocation. -/
theorem run_correct (v : A → G → Nat) (d : A) {agents : List A} {goods : List G} {fuel : Nat}
    (hag : agents.Nodup) (hgd : goods.Nodup) (hne : agents ≠ []) (hf : agents.length ≤ fuel)
    (hk : ∀ i ∈ agents, (relevant v i goods).length ≤ 3) :
    IsAllocation agents goods (run v d fuel agents goods) ∧ EFX0L v agents goods (run v d fuel agents goods) := by
  induction fuel generalizing agents goods with
  | zero => exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf)) hne
  | succ fuel ih =>
    match agents, hag, hne, hf, hk with
    | [], _, hne, _, _ => exact absurd rfl hne
    | [i], _, _, _, _ =>
      refine ⟨fun g _ => by simp [run], ?_⟩
      intro i' hi' j hj hij
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi' hj
      subst hi' hj
      exact absurd rfl hij
    | i :: j :: rest, hag, _, hf, hk =>
      simp only [run]
      cases hfp : findPeel v goods (i :: j :: rest) with
      | some kP =>
        obtain ⟨k, P⟩ := kP
        obtain ⟨hk1, hk2⟩ := findPeel_some hfp
        have hlen := List.length_erase_of_mem hk1
        simp only [List.length_cons] at hlen hf
        have hIH := ih (agents := (i :: j :: rest).erase k) (goods := without goods P) (hag.erase k)
          (without_nodup hgd P) (fun h0 => by rw [h0] at hlen; simp at hlen) (by omega)
          (fun i' hi' => Nat.le_trans (relevant_sublist v (without_sublist goods P))
            (hk i' (List.mem_of_mem_erase hi')))
        have H := peeling v (P := P) (hag.not_mem_erase) hgd
          (by have := peelTest_spec hk2; cases P <;> exact this) hIH.1 hIH.2
        have hmem := mem_cons_erase hk1
        exact ⟨fun g hg => (hmem _).mp (H.1 g hg), efx0L_congr v hmem H.2⟩
      | none =>
        cases goods with
        | nil =>
          refine ⟨fun g hg => absurd hg List.not_mem_nil, ?_⟩
          intro i' _ j' _ _ g hg
          simp [bundle] at hg
        | cons g₀ tl =>
          obtain ⟨hWF, hCore⟩ := core_case g₀ hgd hk (findPeel_none hfp)
          exact core_correct d hWF hag hgd (List.cons_ne_nil _ _) hCore

/-- **The algorithm** on an instance of the model with `n ≥ 1` agents. -/
def algorithm (I : Inst) (hn : 0 < I.n) : I.Alloc :=
  run I.v ⟨0, hn⟩ I.n (List.finRange I.n) (List.finRange I.m)

/-- **Theorem 1.** If every agent positively values at most three goods, the algorithm returns an EFX₀ allocation
(complete: every good goes to an agent). -/
theorem main (I : Inst) (hn : 0 < I.n) (h : ∀ i, numRelevant I i ≤ 3) : I.EFX0 (algorithm I hn) := by
  rw [Inst.efx0_iff]
  have hne : List.finRange I.n ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [List.length_finRange, List.length_nil] at this
    omega
  exact (run_correct I.v ⟨0, hn⟩ (List.nodup_finRange _) (List.nodup_finRange _) hne
    (Nat.le_of_eq List.length_finRange) (fun i _ => numRelevant_eq I i ▸ h i)).2

/-- **Theorem 1** (existence). -/
theorem efx0_exists (I : Inst) (hn : 0 < I.n) (h : ∀ i, numRelevant I i ≤ 3) : ∃ X : I.Alloc, I.EFX0 X :=
  ⟨algorithm I hn, main I hn h⟩

/-! ### The example of Appendix A -/

/-- The example of Appendix A: agents `z, x, o = 0, 1, 2`, goods `g₀, …, g₄`; `z` ranks `g₄ ≻ g₀ ≻ g₁`, `x` ranks
`g₀ ≻ g₁ ≻ g₂`, `o` ranks `g₀ ≻ g₄ ≻ g₁`, with values `4, 3, 2`; nobody values `g₃`. -/
def exampleInstance : Inst where
  n := 3
  m := 5
  v := fun i g =>
    match i.val, g.val with
    | 0, 4 => 4 | 0, 0 => 3 | 0, 1 => 2
    | 1, 0 => 4 | 1, 1 => 3 | 1, 2 => 2
    | 2, 0 => 4 | 2, 4 => 3 | 2, 1 => 2
    | _, _ => 0

/-- **The example of Appendix A**, computed by the kernel: the output is `A_z = {g₄, g₃}`, `A_x = {g₁, g₂}`,
`A_o = {g₀}`, i.e. goods `g₀, …, g₄` go to agents `o, x, x, z, z`. -/
theorem example_output :
    (List.finRange 5).map (fun g => (algorithm exampleInstance (by decide) g).val) = [2, 1, 1, 0, 0] := by
  decide

end EFX

#print axioms EFX.loop_spec
#print axioms EFX.coreExchanges_le
#print axioms EFX.core_correct
#print axioms EFX.run_correct
#print axioms EFX.main
#print axioms EFX.efx0_exists
#print axioms EFX.example_output
