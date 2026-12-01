import EFX.Completion

/-!
# Section 5: exchanges

This file follows Section 5 of `paper/k3-short/main.tex`, over the partial allocations of `EFX/Partial.lean` and
the pair edges of `EFX/Completion.lean`.

**Definition 5 (exchange cycles).** `IsExchangeCycle R agents goods r C next label`: `C` is a duplicate-free list
of listed agents, `next` permutes `C`, and every `w ∈ C` has an edge `w → next w`: an envy edge if
`label w = none`, a pair edge with label `h` if `label w = some h`; the labels are distinct. The paper's cycle
`w₀ → w₁ → ⋯ → w_{k-1} → w₀` is the case `C = [w₀, …, w_{k-1}]` with `next = cnext C`, the cyclic successor in the
list; the definition allows any permutation, so Lemma 5 is proved for a union of disjoint cycles. `rotate` is the
rotation: `w` gets the good of `next w` (rank `R.rankOf w y`), or its pair (rank `4`) along a pair edge.

**Walks.** `walk pred fuel js` follows a predecessor function backwards from the head of `js` (the walk so far,
most recent agent first) until `pred` gives nothing (`Walk.path`) or an agent repeats (`Walk.cycle`, the agents from
the repeated one on). `walk_spec` is what such a walk returns. `firstEnvier R agents r j` is the first listed agent
with an envy edge into `j`.

**Results.**
- `augmentingPath` (**Lemma 4, augmenting path**): let `x` hold its top good while `b x`, `c x` are in the pool,
  and walk backwards from `x` along first envy edges. If an agent repeats, the agents from its first occurrence on
  form an exchange cycle of envy edges, whose rotation is covered by Lemma 5 (`rotation`; the paper
  proves this case directly, and Lean proves Lemma 5 first). Otherwise the walk `js = [j_k, …, j_1, x]` stops at a source; `shift`
  gives `x` its pair and each `j_t` the good of `j_{t-1}`, and the result is a valid partial allocation in which
  `x, j_1, …, j_k` have higher ranks and every other agent the same rank.
- `rotation` (**Lemma 5, rotation**): rotating an exchange cycle of a valid partial allocation gives a valid
  partial allocation in which every agent of the cycle has a higher rank and every other agent the same rank.
- `improvement` (**Theorem 3, improvement**): if the partial allocation is valid, satisfies (NC), not every agent
  holds its pair, and no source can absorb the pool, then `improveCycle` is a nonempty exchange cycle. It chooses,
  for each source in turn, the first pair edge into it whose label is new (`chosen`), and walks backwards from the
  first agent outside `U` along these pair edges and first envy edges (`improvePred`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EFX

variable {A G : Type} [DecidableEq A] [DecidableEq G]

/-! ### Definition 5 and Lemma 5 -/

/-- **Definition 5 (exchange cycles).** `C` lists distinct agents, `next` permutes them, and every `w ∈ C` has an
envy edge `w → next w` (if `label w = none`) or a pair edge `w → next w` with label `h` (if `label w = some h`);
the labels of the pair edges are distinct. -/
def IsExchangeCycle (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (C : List A)
    (next : A → A) (label : A → Option G) : Prop :=
  C.Nodup ∧ (∀ w ∈ C, w ∈ agents) ∧ (∀ w ∈ C, next w ∈ C) ∧
    (∀ w ∈ C, ∀ w' ∈ C, next w = next w' → w = w') ∧
    (∀ w ∈ C, label w = none → EnvyEdge R r w (next w)) ∧
    (∀ w ∈ C, ∀ h, label w = some h → PairEdge R agents goods r w (next w) h) ∧
    (∀ w ∈ C, ∀ w' ∈ C, ∀ h, label w = some h → label w' = some h → w = w')

/-- **Rotating** an exchange cycle: every `w ∈ C` gets the good of `next w`, together with the label if
`w → next w` is a pair edge, so its new rank is `4` along a pair edge and the rank of `next w`'s good otherwise. -/
def rotate (R : Ranking A G) (r : A → Nat) (C : List A) (next : A → A) (label : A → Option G) : A → Nat :=
  fun w =>
    if w ∈ C then
      match label w with
      | some _ => 4
      | none =>
        match R.single (next w) (r (next w)) with
        | some y => R.rankOf w y
        | none => r w
    else r w

/-! #### Helper lemmas for Lemma 5 -/

/-- The rank of a single good is at most `3`. -/
theorem rankOf_le (R : Ranking A G) (i : A) (g : G) : R.rankOf i g ≤ 3 := by
  unfold Ranking.rankOf
  repeat' split
  all_goals omega

/-- A good of positive rank for `i` is the single good of the holding of that rank. -/
theorem single_rankOf {R : Ranking A G} {i : A} {g : G} (h : 0 < R.rankOf i g) :
    R.single i (R.rankOf i g) = some g := by
  unfold Ranking.rankOf at h ⊢
  by_cases ha : g = R.a i
  · subst ha; simp [Ranking.single]
  · by_cases hb : g = R.b i
    · subst hb; simp [ha, Ranking.single]
    · by_cases hc : g = R.c i
      · subst hc; simp [ha, hb, Ranking.single]
      · simp [ha, hb, hc] at h

/-- Along an envy edge `i → j`, the rank for `i` of `j`'s good is above `i`'s rank. -/
theorem envy_lt {R : Ranking A G} {r : A → Nat} {i j : A} {y : G} (he : EnvyEdge R r i j)
    (hy : R.single j (r j) = some y) : r i < R.rankOf i y := by
  obtain ⟨g, hg, -, hlt⟩ := he
  rw [hy] at hg
  cases hg
  exact hlt

/-- A map that is injective on a duplicate-free list maps it to a duplicate-free list. -/
theorem nodup_map_of_inj {f : A → A} : ∀ {l : List A}, l.Nodup →
    (∀ w ∈ l, ∀ w' ∈ l, f w = f w' → w = w') → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hnd, hinj => by
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hnd' (fun w hw w' hw' h =>
      hinj w (List.mem_cons_of_mem _ hw) w' (List.mem_cons_of_mem _ hw') h)⟩
    intro hm
    obtain ⟨w, hw, hfw⟩ := List.mem_map.mp hm
    have := hinj w (List.mem_cons_of_mem _ hw) a (List.mem_cons_self ..) hfw
    subst this
    exact ha hw

/-- A map of a duplicate-free list into itself that is injective on it is onto it. -/
theorem exists_pre {C : List A} {next : A → A} (hC : C.Nodup) (hmem : ∀ w ∈ C, next w ∈ C)
    (hinj : ∀ w ∈ C, ∀ w' ∈ C, next w = next w' → w = w') {j : A} (hj : j ∈ C) : ∃ w ∈ C, next w = j := by
  by_cases h : ∃ w ∈ C, next w = j
  · exact h
  · exfalso
    have hsub : ∀ y ∈ C.map next, y ∈ C.erase j := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact (List.mem_erase_of_ne (fun he => h ⟨w, hw, he⟩)).mpr (hmem w hw)
    have hle := length_le_of_nodup_of_subset (nodup_map_of_inj hC hinj) hsub
    rw [List.length_map, List.length_erase_of_mem hj] at hle
    have := List.length_pos_of_mem hj
    omega

section rotate

variable {R : Ranking A G} {r : A → Nat} {C : List A} {next : A → A} {label : A → Option G}

/-- An agent off the cycle keeps its rank. -/
theorem rotate_of_not_mem {i : A} (hi : i ∉ C) : rotate R r C next label i = r i := by
  simp [rotate, hi]

/-- Along a pair edge, the new rank is `4`. -/
theorem rotate_of_some {i : A} {h : G} (hi : i ∈ C) (hl : label i = some h) : rotate R r C next label i = 4 := by
  simp [rotate, hi, hl]

/-- Along an envy edge, the new rank is that of the good of `next i`. -/
theorem rotate_of_none {i : A} {y : G} (hi : i ∈ C) (hl : label i = none)
    (hy : R.single (next i) (r (next i)) = some y) : rotate R r C next label i = R.rankOf i y := by
  simp [rotate, hi, hl, hy]

end rotate

/-- **Lemma 5 (rotation).** Rotating an exchange cycle of a valid partial allocation gives a valid partial
allocation in which every agent of the cycle has a higher rank and every other agent has the same rank. -/
theorem rotation {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {C : List A} {next : A → A}
    {label : A → Option G} (hP : IsPartial R agents r)
    (hV : Valid R agents r) (hC : IsExchangeCycle R agents goods r C next label) :
    IsPartial R agents (rotate R r C next label) ∧ Valid R agents (rotate R r C next label) ∧
      (∀ w ∈ C, r w < rotate R r C next label w) ∧ ∀ i, i ∉ C → rotate R r C next label i = r i := by
  obtain ⟨hnd, hin, hmem, hinj, henvy, hpair, hlab⟩ := hC
  -- a new holding consists of the agent's old holding, the old good of `next i`, or the label (a pool good)
  have hhold : ∀ i ∈ agents, ∀ g ∈ R.holding i (rotate R r C next label i),
      (i ∉ C ∧ g ∈ R.holding i (r i)) ∨ (i ∈ C ∧ g ∈ R.holding (next i) (r (next i))) ∨
        (i ∈ C ∧ label i = some g ∧ g ∈ pool R agents goods r) := by
    intro i _ g hg
    by_cases hiC : i ∈ C
    · cases hl : label i with
      | none =>
        obtain ⟨y, hy, hpref⟩ := henvy i hiC hl
        have hpos : 0 < R.rankOf i y := Nat.lt_of_le_of_lt (Nat.zero_le _) hpref.2
        rw [rotate_of_none hiC hl hy, mem_holding_of_single (single_rankOf hpos)] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg
        exact Or.inr (Or.inl ⟨hiC, by rw [mem_holding_of_single hy]; simp⟩)
      | some h =>
        obtain ⟨_, _, _, hpool, y, hy, hbc⟩ := hpair i hiC h hl
        rw [rotate_of_some hiC hl] at hg
        simp only [Ranking.holding, List.mem_cons, List.not_mem_nil, or_false] at hg
        have hyh : g = y ∨ g = h := by
          rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hg with rfl | rfl <;> simp_all
        rcases hyh with rfl | rfl
        · exact Or.inr (Or.inl ⟨hiC, by rw [mem_holding_of_single hy]; simp⟩)
        · exact Or.inr (Or.inr ⟨hiC, rfl, hpool⟩)
    · rw [rotate_of_not_mem hiC] at hg
      exact Or.inl ⟨hiC, hg⟩
  have hlt : ∀ w ∈ C, r w < rotate R r C next label w := by
    intro w hw
    cases hl : label w with
    | none =>
      obtain ⟨y, hy, hpref⟩ := henvy w hw hl
      rw [rotate_of_none hw hl hy]
      exact hpref.2
    | some h =>
      obtain ⟨_, _, h3, _⟩ := hpair w hw h hl
      rw [rotate_of_some hw hl]
      omega
  have hpart : IsPartial R agents (rotate R r C next label) := by
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases hiC : i ∈ C
      · cases hl : label i with
        | none =>
          obtain ⟨y, hy, _⟩ := henvy i hiC hl
          rw [rotate_of_none hiC hl hy]
          exact Nat.le_trans (rankOf_le R i y) (by omega)
        | some h => rw [rotate_of_some hiC hl]; omega
      · rw [rotate_of_not_mem hiC]; exact hP.1 i hi
    · intro i hi j hj hij g hgi hgj
      have hpn : ∀ k ∈ agents, g ∈ pool R agents goods r → g ∉ R.holding k (r k) :=
        fun k hk hp => (mem_pool.mp hp).2 k hk
      rcases hhold i hi g hgi with ⟨hiC, hgi'⟩ | ⟨hiC, hgi'⟩ | ⟨hiC, hli, hpi⟩ <;>
        rcases hhold j hj g hgj with ⟨hjC, hgj'⟩ | ⟨hjC, hgj'⟩ | ⟨hjC, hlj, hpj⟩
      · exact hP.2 i hi j hj hij g hgi' hgj'
      · exact hP.2 i hi (next j) (hin _ (hmem j hjC)) (fun h => hiC (h ▸ hmem j hjC)) g hgi' hgj'
      · exact hpn i hi hpj hgi'
      · exact hP.2 (next i) (hin _ (hmem i hiC)) j hj (fun h => hjC (h ▸ hmem i hiC)) g hgi' hgj'
      · exact hP.2 (next i) (hin _ (hmem i hiC)) (next j) (hin _ (hmem j hjC))
          (fun h => hij (hinj i hiC j hjC h)) g hgi' hgj'
      · exact hpn _ (hin _ (hmem i hiC)) hpj hgi'
      · exact hpn j hj hpi hgj'
      · exact hpn _ (hin _ (hmem j hjC)) hpi hgj'
      · exact hij (hlab i hiC j hjC g hli hlj)
  have hge : ∀ i ∈ agents, r i ≤ rotate R r C next label i := by
    intro i _
    by_cases hiC : i ∈ C
    · exact Nat.le_of_lt (hlt i hiC)
    · rw [rotate_of_not_mem hiC]; exact Nat.le_refl _
  refine ⟨hpart, monotonicity hpart hge ?_, hlt, fun i hi => rotate_of_not_mem hi⟩
  intro i hi g hpref
  obtain ⟨j, hj, hjg⟩ := hV i hi g hpref
  by_cases hjC : j ∈ C
  · obtain ⟨w, hw, rfl⟩ := exists_pre hnd hmem hinj hjC
    cases hl : label w with
    | none =>
      obtain ⟨y, hy, hpref'⟩ := henvy w hw hl
      rw [hjg] at hy
      cases hy
      refine ⟨w, hin w hw, ?_⟩
      rw [rotate_of_none hw hl hjg]
      exact single_rankOf (Nat.lt_of_le_of_lt (Nat.zero_le _) hpref'.2)
    | some h =>
      obtain ⟨_, ⟨_, _, hsrc⟩, _⟩ := hpair w hw h hl
      exact absurd ⟨g, hjg, hpref⟩ (hsrc i hi)
  · exact ⟨j, hj, by rw [rotate_of_not_mem hjC]; exact hjg⟩

/-! ### Walks -/

/-- The result of a backward walk: it stopped at an agent with no predecessor, or an agent repeated. -/
inductive Walk (A : Type) where
  /-- The walk so far, most recent agent first; the most recent agent has no predecessor. -/
  | path (js : List A)
  /-- The agents from the most recent one back to the repeated one. -/
  | cycle (C : List A)

/-- Walk backwards along `pred` from the head of `js` (the walk so far, most recent agent first). -/
def walk (pred : A → Option A) : Nat → List A → Walk A
  | 0, js => .path js
  | _ + 1, [] => .path []
  | fuel + 1, j :: js =>
    match pred j with
    | none => .path (j :: js)
    | some i =>
      if i ∈ j :: js then .cycle ((j :: js).take ((j :: js).idxOf i + 1))
      else walk pred fuel (i :: j :: js)

/-- The cyclic successor of `w` in the list `C`: the next element, and the first one after the last. -/
def cnext (C : List A) (w : A) : A :=
  match (C.zip (C.tail ++ C.take 1)).find? (fun p => decide (p.1 = w)) with
  | some p => p.2
  | none => w

/-! #### Helper lemmas on walks and cyclic successors -/

/-- In a zip whose left list is duplicate-free, a pair is determined by its first component. -/
theorem zip_fst_inj {B : Type} : ∀ {l : List A} {m : List B} {p q : A × B}, l.Nodup → p ∈ l.zip m →
    q ∈ l.zip m → p.1 = q.1 → p = q
  | [], _, _, _, _, hp, _, _ => by simp at hp
  | _ :: _, [], _, _, _, hp, _, _ => by simp at hp
  | a :: l, b :: m, p, q, hnd, hp, hq, he => by
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · have hq1 := (List.of_mem_zip (a := q.1) (b := q.2) hq).1
      simp only at he
      exact absurd (he ▸ hq1) ha
    · have hp1 := (List.of_mem_zip (a := p.1) (b := p.2) hp).1
      simp only at he
      exact absurd (he ▸ hp1) ha
    · exact zip_fst_inj hnd' hp hq he


/-- In a zip whose right list is duplicate-free, a pair is determined by its second component. -/
theorem zip_snd_inj {B : Type} : ∀ {l : List B} {m : List A} {p q : B × A}, m.Nodup → p ∈ l.zip m →
    q ∈ l.zip m → p.2 = q.2 → p = q
  | [], _, _, _, _, hp, _, _ => by simp at hp
  | _ :: _, [], _, _, _, hp, _, _ => by simp at hp
  | a :: l, b :: m, p, q, hnd, hp, hq, he => by
    obtain ⟨hb, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · have hq2 := (List.of_mem_zip (a := q.1) (b := q.2) hq).2
      simp only at he
      exact absurd (he ▸ hq2) hb
    · have hp2 := (List.of_mem_zip (a := p.1) (b := p.2) hp).2
      simp only at he
      exact absurd (he ▸ hp2) hb
    · exact zip_snd_inj hnd' hp hq he

/-- `cnext C w` is the partner of `w ∈ C` in the zip of `C` with its rotation `C.tail ++ C.take 1`. -/
theorem cnext_mem_zip {C : List A} {w : A} (hw : w ∈ C) : (w, cnext C w) ∈ C.zip (C.tail ++ C.take 1) := by
  have hlen : C.length ≤ (C.tail ++ C.take 1).length := by
    cases C with
    | nil => simp at hw
    | cons c C => simp
  have hw' : w ∈ (C.zip (C.tail ++ C.take 1)).map Prod.fst := by rw [List.map_fst_zip hlen]; exact hw
  obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hw'
  unfold cnext
  split
  · rename_i q hq
    have h1 := List.find?_some hq
    have h2 := List.mem_of_find?_eq_some hq
    simp only [decide_eq_true_eq] at h1
    subst h1
    exact h2
  · rename_i hq
    exact absurd hpw (by simpa using List.find?_eq_none.mp hq p hp)

/-- A pair of the zip of `c :: C` with `C ++ [d]` is a consecutive pair of `c :: C`, or the last element of `c :: C`
with `d`. -/
theorem mem_zip_append_singleton : ∀ {c d : A} {C : List A} {p : A × A}, p ∈ (c :: C).zip (C ++ [d]) →
    p ∈ (c :: C).zip C ∨ (p.2 = d ∧ (c :: C).getLast? = some p.1)
  | c, d, [], p, hp => by
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp
  | c, d, e :: C, p, hp => by
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · rcases mem_zip_append_singleton hp with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨h.1, by rw [List.getLast?_cons_cons]; exact h.2⟩

/-- A consecutive pair of a prefix `L.take n` is a consecutive pair of `L`. -/
theorem mem_zip_tail_of_take : ∀ {L : List A} {n : Nat} {p : A × A}, p ∈ (L.take n).zip (L.take n).tail →
    p ∈ L.zip L.tail
  | [], n, p, hp => by simp at hp
  | [a], n, p, hp => by cases n <;> simp at hp
  | a :: b :: L, 0, p, hp => by simp at hp
  | a :: b :: L, 1, p, hp => by simp at hp
  | a :: b :: L, n + 2, p, hp => by
    simp only [List.take_succ_cons, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · have := mem_zip_tail_of_take (L := b :: L) (n := n + 1) (by simpa using hp)
      simp only [List.tail_cons] at this
      simp [this]


/-- The cycle closed by a backward walk: if `pred j = some i` for an agent `i` of the walk `j :: js` so far, the
walk from `j` back to `i` is a cycle along `pred`. -/
theorem cycle_spec {pred : A → Option A} {j i : A} {js : List A}
    (hcons : ∀ p ∈ (j :: js).zip (j :: js).tail, pred p.2 = some p.1) (hj : pred j = some i)
    (hi : i ∈ j :: js) :
    ∀ w ∈ (j :: js).take ((j :: js).idxOf i + 1),
      pred (cnext ((j :: js).take ((j :: js).idxOf i + 1)) w) = some w := by
  intro w hw
  have hm := cnext_mem_zip hw
  generalize hk : (j :: js).idxOf i = k at hm
  have hlt : k < (j :: js).length := hk ▸ List.idxOf_lt_length_iff.mpr hi
  have hik : (j :: js)[k] = i := by
    simp only [← hk]
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hi)
  simp only [List.take_succ_cons, List.tail_cons] at hm ⊢
  rcases mem_zip_append_singleton hm with h | ⟨h1, h2⟩
  · have h' : (w, cnext (j :: js.take k) w) ∈ ((j :: js).take (k + 1)).zip ((j :: js).take (k + 1)).tail := by
      simpa using h
    exact hcons _ (mem_zip_tail_of_take h')
  · simp only at h1 h2
    rw [h1]
    have h3 : ((j :: js).take (k + 1)).getLast? = some i := by
      rw [List.getLast?_take]
      simp [List.getElem?_eq_getElem hlt, hik]
    simp only [List.take_succ_cons] at h3
    rw [h3] at h2
    cases h2
    exact hj


/-- The invariant of a backward walk: started from a nonempty duplicate-free walk of listed agents, each the
predecessor of the one after it, with enough fuel, `walk` returns a path or a cycle as in `walk_spec`. -/
theorem walk_inv {agents : List A} {pred : A → Option A} (hpred : ∀ j i, pred j = some i → i ∈ agents) :
    ∀ (fuel : Nat) (js : List A), js ≠ [] → js.Nodup → (∀ j ∈ js, j ∈ agents) →
      (∀ p ∈ js.zip js.tail, pred p.2 = some p.1) → agents.length + 1 ≤ fuel + js.length →
      (∀ js', walk pred fuel js = .path js' → js'.Nodup ∧ (∀ j ∈ js', j ∈ agents) ∧
          js'.getLast? = js.getLast? ∧ (∀ j, js'.head? = some j → pred j = none) ∧
          ∀ p ∈ js'.zip js'.tail, pred p.2 = some p.1) ∧
      (∀ C, walk pred fuel js = .cycle C → C ≠ [] ∧ C.Nodup ∧ (∀ j ∈ C, j ∈ agents) ∧
          ∀ w ∈ C, pred (cnext C w) = some w)
  | 0, js, _, hnd, hin, _, hlen => by
    have := length_le_of_nodup_of_subset hnd hin
    omega
  | _ + 1, [], hne, _, _, _, _ => absurd rfl hne
  | fuel + 1, j :: js, _, hnd, hin, hcons, hlen => by
    cases hj : pred j with
    | none =>
      simp only [walk, hj]
      refine ⟨?_, ?_⟩
      · intro js' h
        cases h
        exact ⟨hnd, hin, rfl, fun j' hj' => by simp at hj'; subst hj'; exact hj, hcons⟩
      · intro C h
        cases h
    | some i =>
      have hia : i ∈ agents := hpred j i hj
      by_cases hi : i ∈ j :: js
      · simp only [walk, hj, hi, ↓reduceIte]
        refine ⟨(fun js' h => nomatch h), ?_⟩
        intro C h
        cases h
        refine ⟨by simp, (List.take_sublist _ _).nodup hnd, fun w hw => hin w (List.mem_of_mem_take hw),
          cycle_spec hcons hj hi⟩
      · simp only [walk, hj, hi, ↓reduceIte]
        have hnd' : (i :: j :: js).Nodup := List.nodup_cons.mpr ⟨hi, hnd⟩
        have hin' : ∀ w ∈ i :: j :: js, w ∈ agents := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hia
          · exact hin w hw
        have hcons' : ∀ p ∈ (i :: j :: js).zip (i :: j :: js).tail, pred p.2 = some p.1 := by
          intro p hp
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hj
          · exact hcons p (by simpa using hp)
        have ih := walk_inv hpred fuel (i :: j :: js) (by simp) hnd' hin' hcons' (by simp at hlen ⊢; omega)
        refine ⟨fun js' h => ?_, ih.2⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih.1 js' h
        exact ⟨h1, h2, by rw [h3, List.getLast?_cons_cons], h4, h5⟩

/-- What a backward walk returns. A path is duplicate-free, ends (in the list) at the start `s`, its most recent
agent has no predecessor, and each agent is the predecessor of the one before it in the walk. A cycle is nonempty
and duplicate-free, and each of its agents is the predecessor of its cyclic successor. -/
theorem walk_spec {agents : List A} {pred : A → Option A}
    (hpred : ∀ j i, pred j = some i → i ∈ agents) {s : A} (hs : s ∈ agents) :
    match walk pred (agents.length + 1) [s] with
    | .path js =>
      js.Nodup ∧ (∀ j ∈ js, j ∈ agents) ∧ js.getLast? = some s ∧ (∀ j, js.head? = some j → pred j = none) ∧
        ∀ p ∈ js.zip js.tail, pred p.2 = some p.1
    | .cycle C => C ≠ [] ∧ C.Nodup ∧ (∀ j ∈ C, j ∈ agents) ∧ ∀ w ∈ C, pred (cnext C w) = some w := by
  have h := walk_inv hpred (agents.length + 1) [s] (by simp) (by simp) (by simpa using hs) (by simp) (by simp)
  split
  · rename_i js hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.1 js hw
    exact ⟨h1, h2, by simpa using h3, h4, h5⟩
  · rename_i C hw
    exact h.2 C hw

/-- `cnext C` permutes a duplicate-free list `C`. -/
theorem cnext_perm {C : List A} (hC : C.Nodup) :
    (∀ w ∈ C, cnext C w ∈ C) ∧ ∀ w ∈ C, ∀ w' ∈ C, cnext C w = cnext C w' → w = w' := by
  have hrot : ∀ v ∈ C.tail ++ C.take 1, v ∈ C := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_of_mem_tail hv
    · exact List.mem_of_mem_take hv
  have hnd : (C.tail ++ C.take 1).Nodup := by
    cases C with
    | nil => simp
    | cons c C =>
      obtain ⟨hc, hC'⟩ := List.nodup_cons.mp hC
      simp only [List.tail_cons, List.take_succ_cons, List.take_zero]
      exact List.nodup_append.mpr ⟨hC', by simp, by simp; intro a ha h; subst h; exact hc ha⟩
  refine ⟨fun w hw => hrot _ (List.of_mem_zip (cnext_mem_zip hw)).2, ?_⟩
  intro w hw w' hw' he
  have := zip_snd_inj hnd (cnext_mem_zip hw) (cnext_mem_zip hw') he
  simpa using congrArg Prod.fst this

/-! ### Lemma 4 -/

/-- The first listed agent with an envy edge into `j`. -/
def firstEnvier (R : Ranking A G) (agents : List A) (r : A → Nat) (j : A) : Option A :=
  agents.find? (fun i => decide (EnvyEdge R r i j))

/-- **Shifting along an augmenting path** `js = [j_k, …, j_1, x]` (most recent agent first): `x` takes its pair,
and each `j_t`, `t ≥ 1`, takes the good of `j_{t-1}`; the old good of `j_k` returns to the pool. -/
def shift (R : Ranking A G) (r : A → Nat) (x : A) (js : List A) : A → Nat := fun i =>
  if i = x then 4
  else
    match (js.zip js.tail).find? (fun p => decide (p.1 = i)) with
    | some p =>
      match R.single p.2 (r p.2) with
      | some y => R.rankOf i y
      | none => r i
    | none => r i

/-! #### Helper lemmas for Lemma 4 -/

/-- Every element of a list other than its last one is the first component of a consecutive pair. -/
theorem exists_zip_fst : ∀ {l : List A} {j : A}, j ∈ l → l.getLast? ≠ some j → ∃ p ∈ l.zip l.tail, p.1 = j
  | [], _, h, _ => by simp at h
  | [a], j, h, hl => by simp at h; subst h; simp at hl
  | a :: b :: l, j, h, hl => by
    by_cases hja : j = a
    · exact ⟨(a, b), by simp, hja.symm⟩
    · have h' : j ∈ b :: l := by simpa [hja] using h
      rw [List.getLast?_cons_cons] at hl
      obtain ⟨p, hp, hpj⟩ := exists_zip_fst h' hl
      exact ⟨p, by simp only [List.tail_cons] at hp; simp [hp], hpj⟩

/-- Every element of a list other than its head is the second component of a consecutive pair. -/
theorem exists_zip_snd : ∀ {l : List A} {j : A}, j ∈ l → l.head? ≠ some j → ∃ p ∈ l.zip l.tail, p.2 = j
  | [], _, h, _ => by simp at h
  | [a], j, h, hl => by simp at h; subst h; simp at hl
  | a :: b :: l, j, h, hl => by
    by_cases hjb : j = b
    · exact ⟨(a, b), by simp, hjb.symm⟩
    · have hja : j ≠ a := fun h => hl (by simp [h])
      have h' : j ∈ b :: l := by simpa [hja] using h
      have hl' : (b :: l).head? ≠ some j := by simp [Ne.symm hjb]
      obtain ⟨p, hp, hpj⟩ := exists_zip_snd h' hl'
      exact ⟨p, by simp only [List.tail_cons] at hp; simp [hp], hpj⟩

/-- In a duplicate-free list, the last element is not the first component of a consecutive pair. -/
theorem zip_fst_ne_last : ∀ {l : List A} {x : A} {p : A × A}, l.Nodup → l.getLast? = some x →
    p ∈ l.zip l.tail → p.1 ≠ x
  | [], _, _, _, _, hp => by simp at hp
  | [_], _, _, _, _, hp => by simp at hp
  | a :: b :: l, x, p, hnd, hl, hp => by
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro h
      simp only at h
      subst h
      exact ha (List.mem_of_getLast? hl)
    · exact zip_fst_ne_last hnd' hl (by simpa using hp)

/-- `find?` on a zip with a duplicate-free left list finds the pair with a given first component. -/
theorem find_zip_eq {B : Type} {l : List A} {m : List B} {p : A × B} (hl : l.Nodup) (hp : p ∈ l.zip m) :
    (l.zip m).find? (fun q => decide (q.1 = p.1)) = some p := by
  cases hf : (l.zip m).find? (fun q => decide (q.1 = p.1)) with
  | none => exact absurd (by simp : decide (p.1 = p.1) = true) (List.find?_eq_none.mp hf p hp)
  | some q =>
    have h1 := List.find?_some hf
    simp only [decide_eq_true_eq] at h1
    rw [zip_fst_inj hl (List.mem_of_find?_eq_some hf) hp h1]

section shift

variable {R : Ranking A G} {r : A → Nat} {x : A} {js : List A}

/-- `x` takes its pair. -/
theorem shift_self : shift R r x js x = 4 := by simp [shift]

/-- An agent `p.1 ≠ x` of the walk takes the good of `p.2`, the agent after it. -/
theorem shift_of_mem (hnd : js.Nodup) {p : A × A} (hp : p ∈ js.zip js.tail) (hpx : p.1 ≠ x) {y : G}
    (hy : R.single p.2 (r p.2) = some y) : shift R r x js p.1 = R.rankOf p.1 y := by
  simp only [shift, hpx, ↓reduceIte, find_zip_eq hnd hp, hy]

/-- An agent off the walk keeps its rank. -/
theorem shift_of_not_mem {i : A} (hix : i ≠ x) (hi : i ∉ js) : shift R r x js i = r i := by
  have hf : (js.zip js.tail).find? (fun p => decide (p.1 = i)) = none := by
    rw [List.find?_eq_none]
    intro q hq hqi
    simp only [decide_eq_true_eq] at hqi
    exact hi (hqi ▸ (List.of_mem_zip (a := q.1) (b := q.2) hq).1)
  simp only [shift, hix, ↓reduceIte, hf]

end shift

/-- **Lemma 4 (augmenting path).** Let `x` hold its top good while `b x` and `c x` are in the pool, and walk
backwards from `x`, each time to the first agent with an edge into the current one. If an agent repeats, the agents
from its first occurrence on form an exchange cycle of envy edges. Otherwise the walk stops at a source, and
shifting along it gives a valid partial allocation in which the agents of the walk have higher ranks and every
other agent has the same rank. -/
theorem augmentingPath {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {x : A}
    (hP : IsPartial R agents r) (hV : Valid R agents r)
    (hx : x ∈ agents) (hx3 : r x = 3) (hb : R.b x ∈ pool R agents goods r) (hc : R.c x ∈ pool R agents goods r) :
    match walk (firstEnvier R agents r) (agents.length + 1) [x] with
    | .path js =>
      js ≠ [] ∧ (∀ j ∈ js, j ∈ agents) ∧ IsPartial R agents (shift R r x js) ∧
        Valid R agents (shift R r x js) ∧ (∀ j ∈ js, r j < shift R r x js j) ∧
        ∀ i, i ∉ js → shift R r x js i = r i
    | .cycle C => C ≠ [] ∧ IsExchangeCycle R agents goods r C (cnext C) (fun _ => none) := by
  have hpred : ∀ j i, firstEnvier R agents r j = some i → i ∈ agents :=
    fun _ _ h => List.mem_of_find?_eq_some h
  have henv : ∀ j i, firstEnvier R agents r j = some i → EnvyEdge R r i j := fun _ _ h => by
    simpa using List.find?_some h
  have hnone : ∀ j, firstEnvier R agents r j = none → ∀ i ∈ agents, ¬ EnvyEdge R r i j := by
    intro j h i hi he
    have := List.find?_eq_none.mp h i hi
    simp [he] at this
  have hspec := walk_spec (pred := firstEnvier R agents r) hpred hx
  split
  · rename_i js hw
    rw [hw] at hspec
    obtain ⟨hnd, hin, hlast, hhead, hcons⟩ := hspec
    have hxjs : x ∈ js := List.mem_of_getLast? hlast
    have hedge : ∀ p ∈ js.zip js.tail, EnvyEdge R r p.1 p.2 := fun p hp => henv _ _ (hcons p hp)
    have hp2 : ∀ p ∈ js.zip js.tail, p.2 ∈ js := fun p hp =>
      List.mem_of_mem_tail (List.of_mem_zip (a := p.1) (b := p.2) hp).2
    -- every agent of the walk other than `x` takes the good of the agent after it, which it prefers
    have hstep : ∀ i ∈ js, i ≠ x → ∃ p ∈ js.zip js.tail, p.1 = i ∧ ∃ y, R.single p.2 (r p.2) = some y ∧
        shift R r x js i = R.rankOf i y ∧ r i < R.rankOf i y := by
      intro i hi hix
      obtain ⟨p, hp, rfl⟩ := exists_zip_fst hi (by rw [hlast]; simpa using Ne.symm hix)
      obtain ⟨y, hy, hpref⟩ := hedge p hp
      exact ⟨p, hp, rfl, y, hy, shift_of_mem hnd hp hix hy, hpref.2⟩
    -- a new holding consists of pool goods (for `x`), the agent's old holding, or the old good of the agent after it
    have hhold : ∀ i ∈ agents, ∀ g ∈ R.holding i (shift R r x js i),
        (i = x ∧ g ∈ pool R agents goods r) ∨ (i ∉ js ∧ g ∈ R.holding i (r i)) ∨
          (∃ p ∈ js.zip js.tail, p.1 = i ∧ g ∈ R.holding p.2 (r p.2)) := by
      intro i _ g hg
      by_cases hix : i = x
      · subst hix
        rw [shift_self] at hg
        simp only [Ranking.holding, List.mem_cons, List.not_mem_nil, or_false] at hg
        exact Or.inl ⟨rfl, by rcases hg with rfl | rfl <;> assumption⟩
      · by_cases hijs : i ∈ js
        · obtain ⟨p, hp, hpi, y, hy, hsh, hlt⟩ := hstep i hijs hix
          rw [hsh, mem_holding_of_single (single_rankOf (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))] at hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          subst hg
          exact Or.inr (Or.inr ⟨p, hp, hpi, by rw [mem_holding_of_single hy]; simp⟩)
        · rw [shift_of_not_mem hix hijs] at hg
          exact Or.inr (Or.inl ⟨hijs, hg⟩)
    have hpart : IsPartial R agents (shift R r x js) := by
      refine ⟨fun i hi => ?_, ?_⟩
      · by_cases hix : i = x
        · subst hix; rw [shift_self]; omega
        · by_cases hijs : i ∈ js
          · obtain ⟨p, _, _, y, _, hsh, _⟩ := hstep i hijs hix
            rw [hsh]
            exact Nat.le_trans (rankOf_le R i y) (by omega)
          · rw [shift_of_not_mem hix hijs]; exact hP.1 i hi
      · intro i hi j hj hij g hgi hgj
        have hpn : ∀ k ∈ agents, g ∈ pool R agents goods r → g ∉ R.holding k (r k) :=
          fun k hk hp => (mem_pool.mp hp).2 k hk
        have htl : js.tail.Nodup := hnd.sublist (List.tail_sublist js)
        rcases hhold i hi g hgi with ⟨rfl, hpi⟩ | ⟨hijs, hgi'⟩ | ⟨p, hp, hpi, hgi'⟩ <;>
          rcases hhold j hj g hgj with ⟨rfl, hpj⟩ | ⟨hjjs, hgj'⟩ | ⟨q, hq, hqj, hgj'⟩
        · exact hij rfl
        · exact hpn j hj hpi hgj'
        · exact hpn _ (hin _ (hp2 q hq)) hpi hgj'
        · exact hpn i hi hpj hgi'
        · exact hP.2 i hi j hj hij g hgi' hgj'
        · exact hP.2 i hi _ (hin _ (hp2 q hq)) (fun h => hijs (h ▸ hp2 q hq)) g hgi' hgj'
        · exact hpn _ (hin _ (hp2 p hp)) hpj hgi'
        · exact hP.2 _ (hin _ (hp2 p hp)) j hj (fun h => hjjs (h ▸ hp2 p hp)) g hgi' hgj'
        · refine hP.2 _ (hin _ (hp2 p hp)) _ (hin _ (hp2 q hq)) (fun h => ?_) g hgi' hgj'
          have := zip_snd_inj htl hp hq h
          subst this
          exact hij (hpi.symm.trans hqj)
    have hge : ∀ i ∈ agents, r i ≤ shift R r x js i := by
      intro i _
      by_cases hix : i = x
      · subst hix; rw [shift_self]; omega
      · by_cases hijs : i ∈ js
        · obtain ⟨p, _, _, y, _, hsh, hlt⟩ := hstep i hijs hix
          omega
        · rw [shift_of_not_mem hix hijs]; exact Nat.le_refl _
    have hvalid : Valid R agents (shift R r x js) := by
      refine monotonicity hpart hge ?_
      intro i hi g hpref
      obtain ⟨j, hj, hjg⟩ := hV i hi g hpref
      by_cases hjjs : j ∈ js
      · have hhd : js.head? ≠ some j := fun h => hnone j (hhead j h) i hi ⟨g, hjg, hpref⟩
        obtain ⟨p, hp, rfl⟩ := exists_zip_snd hjjs hhd
        have hpx := zip_fst_ne_last hnd hlast hp
        have hlt := envy_lt (hedge p hp) hjg
        refine ⟨p.1, hin _ (List.of_mem_zip (a := p.1) (b := p.2) hp).1, ?_⟩
        rw [shift_of_mem hnd hp hpx hjg]
        exact single_rankOf (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
      · have hjx : j ≠ x := fun h => hjjs (h ▸ hxjs)
        exact ⟨j, hj, by rw [shift_of_not_mem hjx hjjs]; exact hjg⟩
    refine ⟨fun h => by simp [h] at hlast, hin, hpart, hvalid, ?_, fun i hi => ?_⟩
    · intro j hj
      by_cases hjx : j = x
      · subst hjx; rw [shift_self]; omega
      · obtain ⟨p, _, _, y, _, hsh, hlt⟩ := hstep j hj hjx
        omega
    · exact shift_of_not_mem (fun h => hi (h ▸ hxjs)) hi
  · rename_i C hw
    rw [hw] at hspec
    obtain ⟨hne, hnd, hin, hcyc⟩ := hspec
    obtain ⟨hmem, hinj⟩ := cnext_perm hnd
    exact ⟨hne, hnd, hin, hmem, hinj, fun w hw _ => henv _ _ (hcyc w hw), fun _ _ _ hl => by simp at hl,
      fun _ _ _ _ _ hl => by simp at hl⟩

/-! ### Theorem 3 -/

/-- For each source in turn, the first pair edge into it (in the order of `agents`) whose label is not among the
labels chosen so far: a list of `(source, (tail, label))`. -/
def chosen (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) : List A → List G → List (A × (A × G))
  | [], _ => []
  | o :: os, used =>
    match agents.findSome? (fun x => (pairLabel R agents goods r x o).bind
        (fun h => if h ∈ used then none else some (x, h))) with
    | some (x, h) => (o, (x, h)) :: chosen R agents goods r os (h :: used)
    | none => chosen R agents goods r os used

/-- The pair edges chosen into the sources, with distinct labels. -/
def chosenEdges (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) : List (A × (A × G)) :=
  chosen R agents goods r (sources R agents r) []

/-- The incoming edge used by the walk of Theorem 3: the chosen pair edge into a source, the first envy edge into
any other agent. -/
def improvePred (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (j : A) : Option A :=
  match (chosenEdges R agents goods r).lookup j with
  | some (x, _) => some x
  | none => firstEnvier R agents r j

/-- The labels of the cycle of Theorem 3: `w → cnext C w` is the chosen pair edge into the source `cnext C w`,
with its label, or an envy edge. -/
def improveLabel (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (C : List A) (w : A) :
    Option G :=
  match (chosenEdges R agents goods r).lookup (cnext C w) with
  | some (_, h) => some h
  | none => none

/-- The exchange cycle of Theorem 3: walk backwards from the first agent outside `U` along `improvePred`. -/
def improveCycle (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) : List A :=
  match agents.find? (fun i => decide (r i ≠ 4)) with
  | some s =>
    match walk (improvePred R agents goods r) (agents.length + 1) [s] with
    | .cycle C => C
    | .path _ => []
  | none => []

/-! ### Proof of Theorem 3 -/

/-- An entry found by `List.lookup` is in the list. -/
theorem mem_of_lookup_eq_some {B : Type} {a : A} {b : B} :
    ∀ {l : List (A × B)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (k, v) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases hak : a = k
    · subst hak
      simp at h
      simp [h]
    · have hb : (a == k) = false := by simp [hak]
      rw [hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

/-- `List.lookup` finds every key of the list. -/
theorem lookup_ne_none_of_mem {B : Type} {a : A} {b : B} {l : List (A × B)} (h : (a, b) ∈ l) :
    l.lookup a ≠ none := by
  intro hn
  have := List.lookup_eq_none_iff.mp hn _ h
  simp at this

/-- One step of `chosen`: the first pair edge into `o` with a label outside `used` has its label computed by
`pairLabel`, and the label is not in `used`. -/
theorem chosen_step {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {o x : A}
    {used : List G} {h : G}
    (hfs : agents.findSome? (fun x => (pairLabel R agents goods r x o).bind
        (fun h => if h ∈ used then none else some (x, h))) = some (x, h)) :
    pairLabel R agents goods r x o = some h ∧ h ∉ used := by
  obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some hfs
  cases hpl : pairLabel R agents goods r y o with
  | none => rw [hpl] at hy; simp at hy
  | some h' =>
    rw [hpl] at hy
    by_cases hu : h' ∈ used
    · simp [hu] at hy
    · simp only [Option.bind_some, hu, ite_false, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact ⟨hpl, hu⟩

/-- Every entry `(o, (x, h))` of `chosen` has `o` among the sources processed, `x → o` a pair edge with label `h`,
and `h` a new label. -/
theorem mem_chosen {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} :
    ∀ {os : List A} {used : List G} {o x : A} {h : G}, (o, (x, h)) ∈ chosen R agents goods r os used →
      o ∈ os ∧ pairLabel R agents goods r x o = some h ∧ h ∉ used
  | [], _, _, _, _, hm => by simp [chosen] at hm
  | o' :: os, used, o, x, h, hm => by
    simp only [chosen] at hm
    split at hm
    · rename_i x' h' hfs
      obtain ⟨hpl', hu'⟩ := chosen_step hfs
      rcases List.mem_cons.mp hm with he | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨List.mem_cons_self, hpl', hu'⟩
      · obtain ⟨ho, hpl, hu⟩ := mem_chosen hm
        exact ⟨List.mem_cons_of_mem _ ho, hpl, fun hh => hu (List.mem_cons_of_mem _ hh)⟩
    · obtain ⟨ho, hpl, hu⟩ := mem_chosen hm
      exact ⟨List.mem_cons_of_mem _ ho, hpl, hu⟩

/-- The labels chosen by `chosen` are distinct: two entries with the same label have the same source. -/
theorem chosen_label_inj {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} :
    ∀ {os : List A} {used : List G} {o o' x x' : A} {h : G}, (o, (x, h)) ∈ chosen R agents goods r os used →
      (o', (x', h)) ∈ chosen R agents goods r os used → o = o'
  | [], _, _, _, _, _, _, hm, _ => by simp [chosen] at hm
  | o₀ :: os, used, o, o', x, x', h, hm, hm' => by
    simp only [chosen] at hm hm'
    cases hfs : agents.findSome? (fun x => (pairLabel R agents goods r x o₀).bind
        (fun h => if h ∈ used then none else some (x, h))) with
    | none =>
      simp only [hfs] at hm hm'
      exact chosen_label_inj hm hm'
    | some p =>
      obtain ⟨x₀, h₀⟩ := p
      simp only [hfs] at hm hm'
      rcases List.mem_cons.mp hm with he | hm <;> rcases List.mem_cons.mp hm' with he' | hm'
      · simp only [Prod.mk.injEq] at he he'
        rw [he.1, he'.1]
      · simp only [Prod.mk.injEq] at he
        obtain ⟨_, _, rfl⟩ := he
        exact absurd List.mem_cons_self (mem_chosen hm').2.2
      · simp only [Prod.mk.injEq] at he'
        obtain ⟨_, _, rfl⟩ := he'
        exact absurd List.mem_cons_self (mem_chosen hm).2.2
      · exact chosen_label_inj hm hm'

/-- Pigeonhole for `chosen`: if every source to be processed has more labels than the labels used so far plus the
sources still to process, then `chosen` picks a pair edge into every one of them. -/
theorem chosen_complete {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} :
    ∀ {os : List A} {used : List G},
      (∀ o ∈ os, used.length + os.length ≤ (labelsInto R agents goods r o).length) →
      ∀ o ∈ os, ∃ p, (o, p) ∈ chosen R agents goods r os used
  | [], _, _, o, ho => by simp at ho
  | o₀ :: os, used, hlen, o, ho => by
    have h₀ := hlen o₀ List.mem_cons_self
    simp only [List.length_cons] at h₀
    have hnew : ∃ h ∈ labelsInto R agents goods r o₀, h ∉ used := by
      by_cases hall : ∀ h ∈ labelsInto R agents goods r o₀, h ∈ used
      · have := length_le_of_nodup_of_subset (l := labelsInto R agents goods r o₀) (nodup_nub _) hall
        omega
      · simpa using hall
    obtain ⟨h, hh, hhu⟩ := hnew
    obtain ⟨x, hx, hpl⟩ := List.mem_filterMap.mp (mem_nub.mp hh)
    obtain ⟨⟨x', h'⟩, hfs⟩ : ∃ p, agents.findSome? (fun x => (pairLabel R agents goods r x o₀).bind
        (fun h => if h ∈ used then none else some (x, h))) = some p := by
      cases hfs : agents.findSome? (fun x => (pairLabel R agents goods r x o₀).bind
          (fun h => if h ∈ used then none else some (x, h))) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        have := List.findSome?_eq_none_iff.mp hfs x hx
        simp [hpl, hhu] at this
    simp only [chosen, hfs]
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, List.mem_cons_self⟩
    · have ih := chosen_complete (R := R) (agents := agents) (goods := goods) (r := r) (os := os) (used := h' :: used) (fun o' ho' => by
        have := hlen o' (List.mem_cons_of_mem _ ho')
        simp only [List.length_cons] at this ⊢
        omega) o ho
      obtain ⟨p, hp⟩ := ih
      exact ⟨p, List.mem_cons_of_mem _ hp⟩

/-- An entry of `chosenEdges` is a pair edge into a source. -/
theorem pairEdge_of_lookup_chosenEdges {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat}
    {j x : A} {h : G} (hl : (chosenEdges R agents goods r).lookup j = some (x, h)) :
    PairEdge R agents goods r x j h :=
  pairLabel_eq_some.mp (mem_chosen (mem_of_lookup_eq_some hl)).2.1

/-- The predecessor given by `improvePred` is a listed agent outside `U`. -/
theorem improvePred_mem {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {j i : A}
    (h : improvePred R agents goods r j = some i) : i ∈ agents ∧ r i ≠ 4 := by
  unfold improvePred at h
  split at h
  · rename_i x h' hl
    cases h
    obtain ⟨hx, _, hx3, _⟩ := pairEdge_of_lookup_chosenEdges hl
    exact ⟨hx, by omega⟩
  · unfold firstEnvier at h
    have he : EnvyEdge R r i j := by simpa using List.find?_some h
    obtain ⟨_, _, hpref⟩ := he
    exact ⟨List.mem_of_find?_eq_some h, hpref.1⟩

/-- If no source can absorb the pool, `improvePred` is defined on every listed agent outside `U`. -/
theorem improvePred_ne_none {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat}
    (hno : ∀ o ∈ agents, ¬ CanAbsorb R agents goods r o) {j : A} (hj : j ∈ agents) (hj4 : r j ≠ 4) :
    improvePred R agents goods r j ≠ none := by
  unfold improvePred
  split
  · simp
  · rename_i hl
    by_cases hs : IsSource R agents r j
    · exfalso
      have hall : ∀ o ∈ sources R agents r,
          ([] : List G).length + (sources R agents r).length ≤ (labelsInto R agents goods r o).length := by
        intro o ho
        have hso := mem_sources.mp ho
        have := hno o hso.1
        simp only [CanAbsorb, hso, true_and, Nat.not_le] at this
        simp only [List.length_nil]
        omega
      obtain ⟨p, hp⟩ := chosen_complete hall j (mem_sources.mpr hs)
      exact lookup_ne_none_of_mem hp hl
    · have : ∃ i ∈ agents, EnvyEdge R r i j := by
        simp only [IsSource, hj, hj4, true_and, ne_eq, not_false_eq_true] at hs
        simpa using hs
      obtain ⟨i, hi, he⟩ := this
      unfold firstEnvier
      intro hn
      have := List.find?_eq_none.mp hn i hi
      simp [he] at this

/-- A label of the cycle of Theorem 3 is the label of the chosen pair edge into the successor. -/
theorem lookup_of_improveLabel {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {C : List A}
    {w : A} {h : G} (hl : improveLabel R agents goods r C w = some h) :
    ∃ x, (chosenEdges R agents goods r).lookup (cnext C w) = some (x, h) := by
  unfold improveLabel at hl
  split at hl
  · rename_i x h' hlk
    cases hl
    exact ⟨x, hlk⟩
  · cases hl

/-- **Theorem 3 (improvement).** If not every listed agent holds its pair and no source can absorb the pool, then
`improveCycle` is a nonempty exchange cycle. (The paper also assumes that the partial allocation is valid and satisfies
(NC); the proof does not use it: a listed agent outside `U` that is not a source has an incoming envy edge by the
definition of a source.) -/
theorem improvement {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat}
    (hU : ∃ i ∈ agents, r i ≠ 4)
    (hno : ∀ o ∈ agents, ¬ CanAbsorb R agents goods r o) :
    improveCycle R agents goods r ≠ [] ∧
      IsExchangeCycle R agents goods r (improveCycle R agents goods r) (cnext (improveCycle R agents goods r))
        (improveLabel R agents goods r (improveCycle R agents goods r)) := by
  obtain ⟨s, hsfind⟩ : ∃ s, agents.find? (fun i => decide (r i ≠ 4)) = some s := by
    cases hf : agents.find? (fun i => decide (r i ≠ 4)) with
    | some s => exact ⟨s, rfl⟩
    | none =>
      obtain ⟨i, hi, hi4⟩ := hU
      have := List.find?_eq_none.mp hf i hi
      simp [hi4] at this
  have hs := List.mem_of_find?_eq_some hsfind
  have hs4 : r s ≠ 4 := by simpa using List.find?_some hsfind
  have hpred : ∀ j i, improvePred R agents goods r j = some i → i ∈ agents :=
    fun _ _ h => (improvePred_mem h).1
  have hw := walk_spec (pred := improvePred R agents goods r) hpred hs
  obtain ⟨C, hWC⟩ : ∃ C, walk (improvePred R agents goods r) (agents.length + 1) [s] = .cycle C := by
    cases hW : walk (improvePred R agents goods r) (agents.length + 1) [s] with
    | cycle C => exact ⟨C, rfl⟩
    | path js =>
      exfalso
      rw [hW] at hw
      obtain ⟨_, _, hlast, hhead, hlink⟩ := hw
      match js, hlast, hhead, hlink with
      | [], hlast, _, _ => simp at hlast
      | [j], hlast, hhead, _ =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact improvePred_ne_none hno hs hs4 (hhead _ rfl)
      | j :: k :: t, _, hhead, hlink =>
        have hk := improvePred_mem (hlink (j, k) (by simp))
        exact improvePred_ne_none hno hk.1 hk.2 (hhead j rfl)
  rw [hWC] at hw
  obtain ⟨hCne, hCnd, hCag, hCpred⟩ := hw
  have hIC : improveCycle R agents goods r = C := by
    unfold improveCycle
    rw [hsfind]
    simp only [hWC]
  rw [hIC]
  obtain ⟨hperm1, hperm2⟩ := cnext_perm hCnd
  refine ⟨hCne, hCnd, hCag, hperm1, hperm2, ?_, ?_, ?_⟩
  · intro w hw hl
    unfold improveLabel at hl
    split at hl
    · cases hl
    · rename_i hlk
      have hp := hCpred w hw
      unfold improvePred at hp
      rw [hlk] at hp
      unfold firstEnvier at hp
      simpa using List.find?_some hp
  · intro w hw h hl
    obtain ⟨x, hlk⟩ := lookup_of_improveLabel hl
    have hp := hCpred w hw
    unfold improvePred at hp
    rw [hlk] at hp
    cases hp
    exact pairEdge_of_lookup_chosenEdges hlk
  · intro w hw w' hw' h hl hl'
    obtain ⟨x, hlk⟩ := lookup_of_improveLabel hl
    obtain ⟨x', hlk'⟩ := lookup_of_improveLabel hl'
    exact hperm2 w hw w' hw' (chosen_label_inj (mem_of_lookup_eq_some hlk) (mem_of_lookup_eq_some hlk'))

end EFX

#print axioms EFX.rotation
#print axioms EFX.walk_spec
#print axioms EFX.cnext_perm
#print axioms EFX.augmentingPath
#print axioms EFX.improvement
