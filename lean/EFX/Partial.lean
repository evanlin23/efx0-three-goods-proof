import EFX.Lists

/-!
# Section 3: partial allocations and the envy graph

This file follows Section 3 of `paper/k3-short/main.tex`. Agents and goods are arbitrary types with decidable
equality; `agents` and `goods` list the agents and goods that remain after peeling (Section 2), in index order.

**The core case.** A `Ranking` gives every agent `i` its three goods `a i ≻ b i ≻ c i`. `Ranking.WF` says that
they are distinct goods of the instance, and `Ranking.Core` that a valuation `v` is a core-case valuation for
the ranking: `v i (a i) ≥ v i (b i) ≥ v i (c i) > 0`, `v i (a i) < v i (b i) + v i (c i)`, and `v i g = 0` for
every other good. Ties of value are allowed; the ranking breaks them.

**Definition 1 (partial allocations).** A holding is one of `∅, {c i}, {b i}, {a i}, {b i, c i}`, of rank
`0, 1, 2, 3, 4`, so a partial allocation is given by its ranks `r : A → Nat`: agent `i` holds
`R.holding i (r i)`. `IsPartial R agents r` says that every rank is at most `4` and the holdings are disjoint.
The pool `pool R agents goods r` is the list of goods that nobody holds; `U` is the set of agents with rank `4`
(they hold their pair), and the potential `potential agents r` is the sum of the ranks.

**Definition 2 (envy graph).** `Prefers R r i g`: `i ∉ U` and `{g}` has a higher rank for `i` than `i`'s holding
(`R.rankOf i g > r i`). `EnvyEdge R r i j`: `j` holds a single good that `i` prefers. `IsSource R agents r o`: `o`
is a listed agent outside `U` with no incoming edge from a listed agent. `Valid R agents r`: every good that some
listed agent prefers is the whole holding of some listed agent.

**Results.**
- `draft_valid` (**Lemma 2, draft**): if the agents, in order, each take the highest-ranked of their three
  goods not yet taken (or nothing), the result is a valid partial allocation with `U = ∅`.
- `monotonicity` (**Lemma 3, monotonicity**): a partial allocation whose ranks are at least those of a valid
  one, and in which every good preferred in the valid one is held alone, is valid. (The proof does not use that
  the first allocation is valid, so the Lean statement omits that hypothesis.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EFX

variable {A G : Type} [DecidableEq A] [DecidableEq G]

/-- The core case (Section 2): agent `i` values exactly the three goods `a i ≻ b i ≻ c i`. -/
structure Ranking (A G : Type) where
  a : A → G
  b : A → G
  c : A → G

namespace Ranking

variable (R : Ranking A G)

/-- Every listed agent's three goods are distinct goods of the instance. -/
def WF (agents : List A) (goods : List G) : Prop :=
  ∀ i ∈ agents, R.a i ∈ goods ∧ R.b i ∈ goods ∧ R.c i ∈ goods ∧
    R.a i ≠ R.b i ∧ R.a i ≠ R.c i ∧ R.b i ≠ R.c i

/-- `v` is a core-case valuation for the ranking (Section 2): every listed agent values exactly its three goods
among `goods`, with `v (a i) ≥ v (b i) ≥ v (c i) > 0` and `v (a i) < v (b i) + v (c i)`. -/
def Core (agents : List A) (goods : List G) (v : A → G → Nat) : Prop :=
  ∀ i ∈ agents, v i (R.b i) ≤ v i (R.a i) ∧ v i (R.c i) ≤ v i (R.b i) ∧ 0 < v i (R.c i) ∧
    v i (R.a i) < v i (R.b i) + v i (R.c i) ∧
    ∀ g ∈ goods, g ≠ R.a i → g ≠ R.b i → g ≠ R.c i → v i g = 0

/-- The rank of the single good `{g}` for agent `i`: `3, 2, 1` for `a i, b i, c i`, and `0` otherwise. -/
def rankOf (i : A) (g : G) : Nat :=
  if g = R.a i then 3 else if g = R.b i then 2 else if g = R.c i then 1 else 0

/-- The holding of rank `k`: `∅, {c i}, {b i}, {a i}, {b i, c i}` for `k = 0, 1, 2, 3, 4`. -/
def holding (i : A) : Nat → List G
  | 1 => [R.c i]
  | 2 => [R.b i]
  | 3 => [R.a i]
  | 4 => [R.b i, R.c i]
  | _ => []

/-- The single good of the holding of rank `k`, if the holding is a single good (ranks `1, 2, 3`). -/
def single (i : A) : Nat → Option G
  | 1 => some (R.c i)
  | 2 => some (R.b i)
  | 3 => some (R.a i)
  | _ => none

end Ranking

/-- **Definition 1 (partial allocations).** The ranks `r` give a partial allocation: every rank is at most `4`, and
the holdings of different listed agents are disjoint. -/
def IsPartial (R : Ranking A G) (agents : List A) (r : A → Nat) : Prop :=
  (∀ i ∈ agents, r i ≤ 4) ∧
    ∀ i ∈ agents, ∀ j ∈ agents, i ≠ j → ∀ g ∈ R.holding i (r i), g ∉ R.holding j (r j)

/-- The pool `P`: the goods that no listed agent holds. -/
def pool (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) : List G :=
  goods.filter (fun g => decide (∀ i ∈ agents, g ∉ R.holding i (r i)))

/-- The potential `Φ`: the sum of the ranks. -/
def potential (agents : List A) (r : A → Nat) : Nat := (agents.map r).sum

/-- **Definition 2.** Agent `i ∉ U` prefers `g` if the single good `{g}` has a higher rank for `i` than `i`'s holding. -/
def Prefers (R : Ranking A G) (r : A → Nat) (i : A) (g : G) : Prop :=
  r i ≠ 4 ∧ r i < R.rankOf i g

instance (R : Ranking A G) (r : A → Nat) (i : A) (g : G) : Decidable (Prefers R r i g) := by
  unfold Prefers; infer_instance

/-- **Definition 2.** The envy graph has an edge `i → j` if `j` holds a single good that `i` prefers. -/
def EnvyEdge (R : Ranking A G) (r : A → Nat) (i j : A) : Prop :=
  ∃ g, R.single j (r j) = some g ∧ Prefers R r i g

instance (R : Ranking A G) (r : A → Nat) (i j : A) : Decidable (EnvyEdge R r i j) :=
  match h : R.single j (r j) with
  | some g =>
    if hp : Prefers R r i g then isTrue ⟨g, h, hp⟩
    else isFalse (fun ⟨g', h', hp'⟩ => by rw [h] at h'; cases h'; exact hp hp')
  | none => isFalse (fun ⟨_, h', _⟩ => by rw [h] at h'; cases h')

/-- **Definition 2.** A source: a listed agent outside `U` with no incoming edge. -/
def IsSource (R : Ranking A G) (agents : List A) (r : A → Nat) (o : A) : Prop :=
  o ∈ agents ∧ r o ≠ 4 ∧ ∀ i ∈ agents, ¬ EnvyEdge R r i o

instance (R : Ranking A G) (agents : List A) (r : A → Nat) (o : A) : Decidable (IsSource R agents r o) := by
  unfold IsSource; infer_instance

/-- The set `S` of sources, in the order of `agents`. -/
def sources (R : Ranking A G) (agents : List A) (r : A → Nat) : List A :=
  agents.filter (fun o => decide (IsSource R agents r o))

/-- **Definition 2.** The partial allocation is valid if every good that some listed agent prefers is the whole
holding of some listed agent. -/
def Valid (R : Ranking A G) (agents : List A) (r : A → Nat) : Prop :=
  ∀ i ∈ agents, ∀ g, Prefers R r i g → ∃ j ∈ agents, R.single j (r j) = some g

/-! ### Basic facts -/

section Basic

variable {R : Ranking A G}

theorem mem_pool {agents : List A} {goods : List G} {r : A → Nat} {g : G} :
    g ∈ pool R agents goods r ↔ g ∈ goods ∧ ∀ i ∈ agents, g ∉ R.holding i (r i) := by
  simp [pool]

theorem mem_sources {agents : List A} {r : A → Nat} {o : A} :
    o ∈ sources R agents r ↔ IsSource R agents r o := by
  simp only [sources, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_holding_of_single {i : A} {k : Nat} {g : G} (h : R.single i k = some g) :
    R.holding i k = [g] := by
  match k, h with
  | 1, h => simp [Ranking.single] at h; simp [Ranking.holding, h]
  | 2, h => simp [Ranking.single] at h; simp [Ranking.holding, h]
  | 3, h => simp [Ranking.single] at h; simp [Ranking.holding, h]

theorem rankOf_single {i : A} {k : Nat} {g : G} (hWF : R.a i ≠ R.b i ∧ R.a i ≠ R.c i ∧ R.b i ≠ R.c i)
    (h : R.single i k = some g) : R.rankOf i g = k := by
  obtain ⟨hab, hac, hbc⟩ := hWF
  match k, h with
  | 1, h => simp [Ranking.single] at h; subst h; simp [Ranking.rankOf, Ne.symm hac, Ne.symm hbc]
  | 2, h => simp [Ranking.single] at h; subst h; simp [Ranking.rankOf, Ne.symm hab]
  | 3, h => simp [Ranking.single] at h; subst h; simp [Ranking.rankOf]

end Basic

/-! ### Lemma 2 (draft) -/

/-- The rank that agent `i` drafts when the goods `taken` are gone: its highest-ranked good not yet taken. -/
def Ranking.draftRank (R : Ranking A G) (i : A) (taken : List G) : Nat :=
  if R.a i ∉ taken then 3 else if R.b i ∉ taken then 2 else if R.c i ∉ taken then 1 else 0

/-- The draft over a list of agents, given the goods already taken. -/
def draftAux (R : Ranking A G) : List A → List G → A → Nat
  | [], _, _ => 0
  | i :: rest, taken, j =>
    if j = i then R.draftRank i taken else draftAux R rest (R.holding i (R.draftRank i taken) ++ taken) j

/-- **The draft** (Lemma 2): the agents, in the order of the list, each take the highest-ranked of their three
goods not yet taken, or nothing. -/
def draft (R : Ranking A G) (agents : List A) : A → Nat := draftAux R agents []

/-- The drafted rank is at most `3`. -/
theorem Ranking.draftRank_le (R : Ranking A G) (i : A) (taken : List G) : R.draftRank i taken ≤ 3 := by
  simp only [Ranking.draftRank]
  repeat' split
  all_goals omega

/-- Every rank of the draft is at most `3`. -/
theorem draftAux_le (R : Ranking A G) : ∀ (l : List A) (taken : List G) (j : A), draftAux R l taken j ≤ 3
  | [], _, _ => by simp [draftAux]
  | i :: rest, taken, j => by
    simp only [draftAux]
    split
    · exact R.draftRank_le i taken
    · exact draftAux_le R rest _ j

/-- The agent at the head of the list drafts `draftRank`. -/
theorem draftAux_cons_self (R : Ranking A G) (i : A) (rest : List A) (taken : List G) :
    draftAux R (i :: rest) taken i = R.draftRank i taken := by
  simp [draftAux]

/-- The other agents draft after the head of the list has taken its holding. -/
theorem draftAux_cons_of_ne (R : Ranking A G) {i j : A} (rest : List A) (taken : List G) (h : j ≠ i) :
    draftAux R (i :: rest) taken j = draftAux R rest (R.holding i (R.draftRank i taken) ++ taken) j := by
  simp [draftAux, h]

/-- An agent drafts only goods not yet taken. -/
theorem not_mem_of_mem_holding_draftRank (R : Ranking A G) (i : A) (taken : List G) :
    ∀ g ∈ R.holding i (R.draftRank i taken), g ∉ taken := by
  intro g hg
  simp only [Ranking.draftRank] at hg
  repeat' split at hg
  all_goals simp_all [Ranking.holding]

/-- A good ranked above the drafted rank was already taken. -/
theorem mem_of_draftRank_lt (R : Ranking A G) (i : A) (taken : List G) (g : G)
    (h : R.draftRank i taken < R.rankOf i g) : g ∈ taken := by
  simp only [Ranking.draftRank, Ranking.rankOf] at h
  repeat' split at h
  all_goals first | omega | simp_all

/-- A holding of rank at most `3` is the single good of that rank. -/
theorem single_of_mem_holding {R : Ranking A G} {i : A} {k : Nat} {g : G} (hk : k ≤ 3)
    (hg : g ∈ R.holding i k) : R.single i k = some g := by
  match k, hk, hg with
  | 0, _, hg => simp [Ranking.holding] at hg
  | 1, _, hg => simp [Ranking.holding] at hg; simp [Ranking.single, hg]
  | 2, _, hg => simp [Ranking.holding] at hg; simp [Ranking.single, hg]
  | 3, _, hg => simp [Ranking.holding] at hg; simp [Ranking.single, hg]

/-- The invariant of the draft, starting from the goods `taken`: holdings avoid `taken` and each other, and a good
that an agent ranks above its holding was taken before, or is the whole holding of some agent of the list. -/
theorem draftAux_spec (R : Ranking A G) : ∀ (l : List A) (taken : List G), l.Nodup →
    (∀ j ∈ l, ∀ g ∈ R.holding j (draftAux R l taken j), g ∉ taken) ∧
    (∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ g ∈ R.holding i (draftAux R l taken i),
      g ∉ R.holding j (draftAux R l taken j)) ∧
    (∀ i ∈ l, ∀ g, draftAux R l taken i < R.rankOf i g →
      g ∈ taken ∨ ∃ j ∈ l, R.single j (draftAux R l taken j) = some g)
  | [], _, _ => by simp
  | i :: rest, taken, hnd => by
    obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2, ih3⟩ := draftAux_spec R rest (R.holding i (R.draftRank i taken) ++ taken) hnd'
    have hne : ∀ j ∈ rest, j ≠ i := fun j hj h => hi (h ▸ hj)
    refine ⟨?_, ?_, ?_⟩
    · intro j hj g hg
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [draftAux_cons_self] at hg
        exact not_mem_of_mem_holding_draftRank R j taken g hg
      · rw [draftAux_cons_of_ne R rest taken (hne j hj)] at hg
        have := ih1 j hj g hg
        simp only [List.mem_append, not_or] at this
        exact this.2
    · intro i' hi' j hj hij g hg
      rcases List.mem_cons.mp hi' with rfl | hi'r <;> rcases List.mem_cons.mp hj with rfl | hjr
      · exact absurd rfl hij
      · rw [draftAux_cons_self] at hg
        rw [draftAux_cons_of_ne R rest taken (hne j hjr)]
        intro hgj
        have := ih1 j hjr g hgj
        simp only [List.mem_append, not_or] at this
        exact this.1 hg
      · rw [draftAux_cons_of_ne R rest taken (hne i' hi'r)] at hg
        rw [draftAux_cons_self]
        intro hgj
        have := ih1 i' hi'r g hg
        simp only [List.mem_append, not_or] at this
        exact this.1 hgj
      · rw [draftAux_cons_of_ne R rest taken (hne i' hi'r)] at hg
        rw [draftAux_cons_of_ne R rest taken (hne j hjr)]
        exact ih2 i' hi'r j hjr hij g hg
    · intro i' hi' g hlt
      rcases List.mem_cons.mp hi' with rfl | hi'
      · rw [draftAux_cons_self] at hlt
        exact Or.inl (mem_of_draftRank_lt R i' taken g hlt)
      · rw [draftAux_cons_of_ne R rest taken (hne i' hi')] at hlt
        rcases ih3 i' hi' g hlt with hg | ⟨j, hj, hjg⟩
        · rcases List.mem_append.mp hg with hg | hg
          · refine Or.inr ⟨i, List.mem_cons_self .., ?_⟩
            rw [draftAux_cons_self]
            exact single_of_mem_holding (R.draftRank_le i taken) hg
          · exact Or.inl hg
        · refine Or.inr ⟨j, List.mem_cons_of_mem _ hj, ?_⟩
          rw [draftAux_cons_of_ne R rest taken (hne j hj)]
          exact hjg

/-- **Lemma 2 (draft).** The draft is a valid partial allocation in which nobody holds its pair. (It does not need
the three goods of an agent to be distinct.) -/
theorem draft_valid {R : Ranking A G} {agents : List A} (hag : agents.Nodup) :
    IsPartial R agents (draft R agents) ∧ Valid R agents (draft R agents) ∧
      ∀ i ∈ agents, draft R agents i ≠ 4 := by
  obtain ⟨_, h2, h3⟩ := draftAux_spec R agents [] hag
  refine ⟨⟨fun i _ => by have := draftAux_le R agents [] i; unfold draft; omega, h2⟩, ?_, ?_⟩
  · intro i hi g ⟨_, hlt⟩
    rcases h3 i hi g hlt with hg | hj
    · simp at hg
    · exact hj
  · intro i _
    have := draftAux_le R agents [] i
    unfold draft
    omega

/-! ### Lemma 3 (monotonicity) -/

/-- **Lemma 3 (monotonicity).** Let `r'` be a partial allocation in which every rank is at least the rank in `r`
and every good preferred in `r` is held alone. Then `r'` is valid. (The paper assumes `r` valid; the proof does not
use it.) -/
theorem monotonicity {R : Ranking A G} {agents : List A} {r r' : A → Nat}
    (hP' : IsPartial R agents r') (hge : ∀ i ∈ agents, r i ≤ r' i)
    (halone : ∀ i ∈ agents, ∀ g, Prefers R r i g → ∃ j ∈ agents, R.single j (r' j) = some g) :
    Valid R agents r' := by
  intro i hi g ⟨hne, hlt⟩
  apply halone i hi g
  have h4 := hP'.1 i hi
  have hle := hge i hi
  refine ⟨?_, by omega⟩
  intro h
  omega

end EFX

#print axioms EFX.draft_valid
#print axioms EFX.monotonicity
