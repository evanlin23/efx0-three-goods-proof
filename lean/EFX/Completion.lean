import EFX.Partial

/-!
# Section 4: giving out the pool

This file follows Section 4 of `paper/k3-short/main.tex`, over the partial allocations of `EFX/Partial.lean`.

**Definitions.**
- `NC R agents goods r` (**condition (NC)**): no listed agent `x` that holds its top good `a x` has both `b x`
  and `c x` in the pool.
- `PairEdge R agents goods r x o h` (**Definition 3, pair edges**): `o` is a source holding a single good `y`, the
  listed agent `x` holds its top good, and `{b x, c x} = {y, h}` for the pool good `h`, the label. `pairLabel`
  computes the label of the pair edge `x → o`, if there is one (`pairLabel_eq_some`).
- `labelsInto R agents goods r o` (**Definition 4**): the set `H_o` of labels of pair edges into `o`, as a duplicate-free list.
- `CanAbsorb R agents goods r o` (**Definition 4**): `o` is a source and `|H_o| ≤ |S| - 1`.
- `completion R agents goods r o` (**Definition 4**): the completion of `o`. Every listed agent keeps its holding, the goods of `H_o`
  go to distinct sources other than `o` (the `k`-th label, in the order of `labelsInto`, to the `k`-th source other
  than `o`, in the order of `agents`), and the rest of the pool goes to `o`.

**Results.**
- `completion_efx0` (**Theorem 2, completion**): if the partial allocation is valid and satisfies (NC), and `o` is
  a source that can absorb the pool, then the completion of `o` is a complete allocation that is EFX₀ for every
  core-case valuation. The same holds when every agent holds its pair (`U = N`) and `o` is any listed agent: then
  `H_o = ∅` and `o` takes the whole pool.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EFX

variable {A G : Type} [DecidableEq A] [DecidableEq G]

/-- A list without repetitions, keeping the last occurrence of every element. -/
def nub : List G → List G
  | [] => []
  | g :: l => if g ∈ nub l then nub l else g :: nub l

theorem mem_nub {g : G} : ∀ {l : List G}, g ∈ nub l ↔ g ∈ l
  | [] => by simp [nub]
  | h :: l => by
    have ih := @mem_nub g l
    by_cases hh : h ∈ nub l
    · simp only [nub, hh, ite_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact ih.mp hh
        · exact h'
    · simp [nub, hh, ih]

theorem nodup_nub : ∀ l : List G, (nub l).Nodup
  | [] => by simp [nub]
  | g :: l => by
    by_cases hg : g ∈ nub l
    · simp only [nub, hg, ite_true]; exact nodup_nub l
    · simp only [nub, hg, ite_false]; exact List.nodup_cons.mpr ⟨hg, nodup_nub l⟩

/-- **Condition (NC).** No listed agent `x` with holding `{a x}` has both `b x` and `c x` in the pool. -/
def NC (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) : Prop :=
  ∀ x ∈ agents, r x = 3 → ¬ (R.b x ∈ pool R agents goods r ∧ R.c x ∈ pool R agents goods r)

instance (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) : Decidable (NC R agents goods r) := by
  unfold NC; infer_instance

/-- **Definition 3 (pair edges).** Let `o` be a source holding a single good `y`. A listed agent `x` with holding
`{a x}` and `{b x, c x} = {y, h}` for a pool good `h` gives a pair edge `x → o` with label `h`. Pair edges end at
sources by definition. -/
def PairEdge (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (x o : A) (h : G) : Prop :=
  x ∈ agents ∧ IsSource R agents r o ∧ r x = 3 ∧ h ∈ pool R agents goods r ∧
    ∃ y, R.single o (r o) = some y ∧ ((R.b x = y ∧ R.c x = h) ∨ (R.b x = h ∧ R.c x = y))

/-- The label of the pair edge `x → o`, if there is one. -/
def pairLabel (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (x o : A) : Option G :=
  if x ∈ agents ∧ IsSource R agents r o ∧ r x = 3 then
    match R.single o (r o) with
    | some y =>
      if R.b x = y ∧ R.c x ∈ pool R agents goods r then some (R.c x)
      else if R.c x = y ∧ R.b x ∈ pool R agents goods r then some (R.b x)
      else none
    | none => none
  else none

/-- `H_o`: the labels of the pair edges into `o`, without repetitions. -/
def labelsInto (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (o : A) : List G :=
  nub (agents.filterMap (fun x => pairLabel R agents goods r x o))

/-- **Definition 4 (absorbing the pool).** Source `o` can absorb the pool if `|H_o| ≤ |S| - 1`. -/
def CanAbsorb (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (o : A) : Prop :=
  IsSource R agents r o ∧ (labelsInto R agents goods r o).length + 1 ≤ (sources R agents r).length

instance (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (o : A) :
    Decidable (CanAbsorb R agents goods r o) := by
  unfold CanAbsorb; infer_instance

/-- **Definition 4 (completion).** Every listed agent keeps its holding; the goods of `H_o` go to distinct sources
other than `o`, one each, and the rest of the pool goes to `o`. -/
def completion (R : Ranking A G) (agents : List A) (goods : List G) (r : A → Nat) (o : A) : G → A := fun g =>
  match agents.find? (fun i => decide (g ∈ R.holding i (r i))) with
  | some i => i
  | none =>
    match ((labelsInto R agents goods r o).zip ((sources R agents r).erase o)).find?
        (fun p => decide (p.1 = g)) with
    | some p => p.2
    | none => o

/-- A good of a listed agent's holding is not in the pool. -/
theorem not_mem_pool_of_mem_holding {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat}
    {i : A} {g : G} (hi : i ∈ agents) (hg : g ∈ R.holding i (r i)) : g ∉ pool R agents goods r :=
  fun hp => (mem_pool.mp hp).2 i hi hg

/-- The label of a pair edge is the one `pairLabel` computes. -/
theorem pairLabel_eq_some {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {x o : A} {h : G} :
    pairLabel R agents goods r x o = some h ↔ PairEdge R agents goods r x o h := by
  unfold pairLabel PairEdge
  constructor
  · intro hpl
    split at hpl
    · rename_i hc
      split at hpl
      · rename_i y hy
        split at hpl
        · rename_i h1
          cases hpl
          exact ⟨hc.1, hc.2.1, hc.2.2, h1.2, y, hy, Or.inl ⟨h1.1, rfl⟩⟩
        · split at hpl
          · rename_i _ h2
            cases hpl
            exact ⟨hc.1, hc.2.1, hc.2.2, h2.2, y, hy, Or.inr ⟨rfl, h2.1⟩⟩
          · cases hpl
      · cases hpl
    · cases hpl
  · rintro ⟨hx, ho, hr, hh, y, hy, hxy⟩
    -- `y` is held by `o`, so it is not the pool good `h`
    have hyo : y ∈ R.holding o (r o) := by simp [mem_holding_of_single hy]
    have hyh : y ≠ h := fun e => not_mem_pool_of_mem_holding ho.1 hyo (e ▸ hh)
    rw [ite_eq_left ⟨hx, ho, hr⟩]
    split
    · rename_i y' hy'
      rw [hy] at hy'
      cases hy'
      rcases hxy with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · rw [ite_eq_left ⟨hb, hc ▸ hh⟩, hc]
      · rw [ite_eq_right (fun e => hyh (hb ▸ e.1).symm), ite_eq_left ⟨hc, hb ▸ hh⟩, hb]
    · rename_i hn
      rw [hy] at hn
      cases hn

/-- A holding of rank other than `4` is the single good `g` it contains. -/
theorem single_of_mem_holding_ne {R : Ranking A G} {i : A} {k : Nat} {g : G} (hk : k ≠ 4)
    (hg : g ∈ R.holding i k) : R.single i k = some g := by
  match k, hk, hg with
  | 0, _, hg => simp [Ranking.holding] at hg
  | 1, _, hg => simp [Ranking.holding] at hg; simp [Ranking.single, hg]
  | 2, _, hg => simp [Ranking.holding] at hg; simp [Ranking.single, hg]
  | 3, _, hg => simp [Ranking.holding] at hg; simp [Ranking.single, hg]
  | k + 5, _, hg => simp [Ranking.holding] at hg

/-- **Core-case values.** For a duplicate-free list `B` of goods, a listed agent's value of `B` is the sum of the
values of those of its three goods `a i, b i, c i` that lie in `B`. -/
theorem value_core {R : Ranking A G} {agents : List A} {goods : List G} {v : A → G → Nat}
    (hWF : R.WF agents goods) (hv : R.Core agents goods v) {i : A} (hi : i ∈ agents) :
    ∀ {B : List G}, B.Nodup → (∀ g ∈ B, g ∈ goods) →
      value v i B = (if R.a i ∈ B then v i (R.a i) else 0) + (if R.b i ∈ B then v i (R.b i) else 0) +
        (if R.c i ∈ B then v i (R.c i) else 0)
  | [], _, _ => by simp
  | g :: B, hnd, hsub => by
    obtain ⟨_, _, _, hab, hac, hbc⟩ := hWF i hi
    have hz := (hv i hi).2.2.2.2 g (hsub g (by simp))
    have hgB := (List.nodup_cons.mp hnd).1
    rw [value_cons, value_core hWF hv hi (List.nodup_cons.mp hnd).2 (fun x hx => hsub x (by simp [hx]))]
    simp only [List.mem_cons]
    by_cases ha : g = R.a i
    · subst ha
      simp [hgB, Ne.symm hab, Ne.symm hac]
      omega
    · by_cases hb : g = R.b i
      · subst hb
        simp [hgB, hab, Ne.symm hbc]
        omega
      · by_cases hc : g = R.c i
        · subst hc
          simp [hgB, hac, hbc]
          omega
        · rw [hz ha hb hc]
          simp [Ne.symm ha, Ne.symm hb, Ne.symm hc]

/-- Every element of a list `L` is paired by `L.zip S`, if `S` is at least as long. -/
theorem exists_mem_zip {α β : Type} {x : α} :
    ∀ {L : List α} {S : List β}, x ∈ L → L.length ≤ S.length → ∃ s, (x, s) ∈ L.zip S
  | [], _, hx, _ => by simp at hx
  | _ :: _, [], _, hlen => by simp at hlen
  | y :: L, s :: S, hx, hlen => by
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, by simp⟩
    · obtain ⟨t, ht⟩ := exists_mem_zip (S := S) hx (by simp at hlen; omega)
      exact ⟨t, List.mem_cons_of_mem _ ht⟩

/-- In `L.zip S` with `S` duplicate-free, an element of `S` is paired with only one element of `L`. -/
theorem eq_of_mem_zip {α β : Type} {x x' : α} {s : β} :
    ∀ {L : List α} {S : List β}, S.Nodup → (x, s) ∈ L.zip S → (x', s) ∈ L.zip S → x = x'
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | y :: L, t :: S, hnd, h, h' => by
    rw [List.zip_cons_cons] at h h'
    obtain ⟨htS, hnd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp h' with h' | h'
    · simp at h h'; rw [h.1, h'.1]
    · simp at h; exact absurd (h.2 ▸ (List.of_mem_zip h').2) htS
    · simp at h'; exact absurd (h'.2 ▸ (List.of_mem_zip h).2) htS
    · exact eq_of_mem_zip hnd h h'


/-- The sources are duplicate-free. -/
theorem nodup_sources {R : Ranking A G} {agents : List A} {r : A → Nat} (hag : agents.Nodup) :
    (sources R agents r).Nodup :=
  List.Nodup.sublist List.filter_sublist hag

/-- A good that a listed agent holds goes to that agent in the completion. -/
theorem completion_of_mem_holding {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {o j : A}
    {g : G} (hP : IsPartial R agents r) (hj : j ∈ agents) (hg : g ∈ R.holding j (r j)) :
    completion R agents goods r o g = j := by
  unfold completion
  split
  · rename_i k hk
    have hkm := List.mem_of_find?_eq_some hk
    have hkg : g ∈ R.holding k (r k) := by simpa using List.find?_some hk
    apply Classical.byContradiction
    intro hne
    exact hP.2 k hkm j hj hne g hkg hg
  · rename_i hn
    exact absurd hg (by simpa using List.find?_eq_none.mp hn j hj)

/-- In the completion, a good that nobody holds goes to the source that `zip` pairs it with, or else to `o`. -/
theorem completion_of_not_held {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {o : A}
    {g : G} (hg : ∀ i ∈ agents, g ∉ R.holding i (r i)) :
    (g, completion R agents goods r o g) ∈ (labelsInto R agents goods r o).zip ((sources R agents r).erase o) ∨
      (completion R agents goods r o g = o ∧
        ∀ s, (g, s) ∉ (labelsInto R agents goods r o).zip ((sources R agents r).erase o)) := by
  have hn : agents.find? (fun i => decide (g ∈ R.holding i (r i))) = none :=
    List.find?_eq_none.mpr (fun i hi => by simpa using hg i hi)
  unfold completion
  simp only [hn]
  split
  · rename_i p hp
    left
    have h1 : p.1 = g := by simpa using List.find?_some hp
    have := List.mem_of_find?_eq_some hp
    rw [← h1]
    exact this
  · rename_i hp
    right
    refine ⟨rfl, fun s hs => ?_⟩
    have := List.find?_eq_none.mp hp _ hs
    simp at this

/-- A good of agent `j`'s bundle in the completion: either `j` holds it, or it is a pool good that `zip` pairs
with `j`, or a pool good paired with nobody and `j = o`. -/
theorem mem_bundle_completion {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {o j : A}
    {g : G} (hP : IsPartial R agents r) (hg : g ∈ bundle goods (completion R agents goods r o) j) :
    g ∈ R.holding j (r j) ∨ (g ∈ pool R agents goods r ∧
      ((g, j) ∈ (labelsInto R agents goods r o).zip ((sources R agents r).erase o) ∨
        (j = o ∧ ∀ s, (g, s) ∉ (labelsInto R agents goods r o).zip ((sources R agents r).erase o)))) := by
  simp only [bundle, List.mem_filter, decide_eq_true_eq] at hg
  obtain ⟨hgG, hX⟩ := hg
  by_cases hh : ∃ k ∈ agents, g ∈ R.holding k (r k)
  · obtain ⟨k, hk, hgk⟩ := hh
    left
    rw [completion_of_mem_holding hP hk hgk] at hX
    subst hX
    exact hgk
  · have hn : ∀ i ∈ agents, g ∉ R.holding i (r i) := fun i hi hgi => hh ⟨i, hi, hgi⟩
    right
    refine ⟨mem_pool.mpr ⟨hgG, hn⟩, ?_⟩
    rcases completion_of_not_held (goods := goods) (o := o) hn with h | ⟨h1, h2⟩
    · left; rw [hX] at h; exact h
    · right; exact ⟨hX.symm.trans h1, h2⟩

/-- In the completion, only `o`'s bundle can have three or more goods. -/
theorem completion_three {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {o j : A}
    {g₁ g₂ g₃ : G} (hP : IsPartial R agents r) (hag : agents.Nodup) (hjo : j ≠ o)
    (h₁ : g₁ ∈ bundle goods (completion R agents goods r o) j)
    (h₂ : g₂ ∈ bundle goods (completion R agents goods r o) j)
    (h₃ : g₃ ∈ bundle goods (completion R agents goods r o) j) (h12 : g₁ ≠ g₂) (h13 : g₁ ≠ g₃) (h23 : g₂ ≠ g₃) :
    False := by
  have hS : ((sources R agents r).erase o).Nodup := (nodup_sources hag).erase o
  have key : ∀ g ∈ bundle goods (completion R agents goods r o) j, g ∈ R.holding j (r j) ∨
      (g, j) ∈ (labelsInto R agents goods r o).zip ((sources R agents r).erase o) := by
    intro g hg
    rcases mem_bundle_completion hP hg with h | ⟨_, h | ⟨h, _⟩⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hjo
  by_cases h4 : r j = 4
  · have hb : ∀ g ∈ bundle goods (completion R agents goods r o) j, g = R.b j ∨ g = R.c j := by
      intro g hg
      rcases key g hg with h | h
      · rw [h4] at h; simpa [Ranking.holding] using h
      · exact absurd h4 (mem_sources.mp (List.mem_of_mem_erase (List.of_mem_zip h).2)).2.1
    rcases hb _ h₁ with e1 | e1 <;> rcases hb _ h₂ with e2 | e2 <;> rcases hb _ h₃ with e3 | e3 <;>
      first | exact h12 (e1.trans e2.symm) | exact h13 (e1.trans e3.symm) | exact h23 (e2.trans e3.symm)
  · have hcat : ∀ g ∈ bundle goods (completion R agents goods r o) j,
        ∀ g' ∈ bundle goods (completion R agents goods r o) j,
        (g ∈ R.holding j (r j) ↔ g' ∈ R.holding j (r j)) → g = g' := by
      intro g hg g' hg' hiff
      by_cases hgH : g ∈ R.holding j (r j)
      · have e := (single_of_mem_holding_ne h4 hgH).symm.trans (single_of_mem_holding_ne h4 (hiff.mp hgH))
        exact Option.some.inj e
      · exact eq_of_mem_zip hS ((key g hg).resolve_left hgH)
          ((key g' hg').resolve_left (fun h => hgH (hiff.mpr h)))
    by_cases a1 : g₁ ∈ R.holding j (r j) <;> by_cases a2 : g₂ ∈ R.holding j (r j) <;>
      by_cases a3 : g₃ ∈ R.holding j (r j) <;>
      first
      | exact h12 (hcat _ h₁ _ h₂ (iff_of_true a1 a2))
      | exact h12 (hcat _ h₁ _ h₂ (iff_of_false a1 a2))
      | exact h13 (hcat _ h₁ _ h₃ (iff_of_true a1 a3))
      | exact h13 (hcat _ h₁ _ h₃ (iff_of_false a1 a3))
      | exact h23 (hcat _ h₂ _ h₃ (iff_of_true a2 a3))
      | exact h23 (hcat _ h₂ _ h₃ (iff_of_false a2 a3))

/-- A good that a listed agent prefers is, in the completion, the whole bundle of the agent that holds it. -/
theorem completion_pref {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {o i j : A}
    {g h : G} (hP : IsPartial R agents r) (hV : Valid R agents r)
    (hsrc : IsSource R agents r o ∨ ∀ x ∈ agents, r x = 4) (hi : i ∈ agents) (hpg : Prefers R r i g)
    (hg : g ∈ bundle goods (completion R agents goods r o) j)
    (hh : h ∈ bundle goods (completion R agents goods r o) j) : h = g := by
  obtain ⟨k, hk, hsk⟩ := hV i hi g hpg
  have hhk : R.holding k (r k) = [g] := mem_holding_of_single hsk
  have hXg : completion R agents goods r o g = k := completion_of_mem_holding hP hk (by simp [hhk])
  have hgj : completion R agents goods r o g = j := by
    simpa [bundle] using (List.mem_filter.mp hg).2
  have hkj : k = j := hXg.symm.trans hgj
  subst hkj
  have hns : ¬ IsSource R agents r k := fun hs => hs.2.2 i hi ⟨g, hsk, hpg⟩
  have hko : k ≠ o := by
    intro e
    subst e
    rcases hsrc with hs | hall
    · exact hns hs
    · exact hpg.1 (hall i hi)
  rcases mem_bundle_completion hP hh with h1 | ⟨_, h1 | ⟨h1, _⟩⟩
  · simpa [hhk] using h1
  · exact absurd (mem_sources.mp (List.mem_of_mem_erase (List.of_mem_zip h1).2)) hns
  · exact absurd h1 hko

/-- The label of a pair edge into `o` is in `H_o`. -/
theorem mem_labelsInto_of_pairEdge {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat}
    {x o : A} {h : G} (he : PairEdge R agents goods r x o h) : h ∈ labelsInto R agents goods r o :=
  mem_nub.mpr (List.mem_filterMap.mpr ⟨x, he.1, pairLabel_eq_some.mpr he⟩)

/-- **Theorem 2 (completion).** Let the partial allocation `r` be valid and satisfy (NC), and let `o` be a source
that can absorb the pool, or any listed agent if every listed agent holds its pair. Then the completion of `o` is a
complete allocation, EFX₀ for every core-case valuation `v`. -/
theorem completion_efx0 {R : Ranking A G} {agents : List A} {goods : List G} {r : A → Nat} {o : A}
    {v : A → G → Nat} (hWF : R.WF agents goods) (hag : agents.Nodup) (hgd : goods.Nodup)
    (hv : R.Core agents goods v) (hP : IsPartial R agents r) (hV : Valid R agents r)
    (hNC : NC R agents goods r)
    (ho : CanAbsorb R agents goods r o ∨ (o ∈ agents ∧ ∀ i ∈ agents, r i = 4)) :
    IsAllocation agents goods (completion R agents goods r o) ∧
      EFX0L v agents goods (completion R agents goods r o) := by
  have hoa : o ∈ agents := ho.elim (fun h => h.1.1) (fun h => h.1)
  refine ⟨?_, ?_⟩
  · intro g _
    by_cases hh : ∃ k ∈ agents, g ∈ R.holding k (r k)
    · obtain ⟨k, hk, hgk⟩ := hh
      rw [completion_of_mem_holding hP hk hgk]
      exact hk
    · rcases completion_of_not_held (goods := goods) (o := o) (fun i hi hgi => hh ⟨i, hi, hgi⟩) with
        h | ⟨h, _⟩
      · exact (mem_sources.mp (List.mem_of_mem_erase (List.of_mem_zip h).2)).1
      · rw [h]
        exact hoa
  · intro i hi j _ hij h hh
    obtain ⟨hai, hbi, hci, hab, hac, hbc⟩ := hWF i hi
    obtain ⟨hvba, hvcb, hvc, hvabc, _⟩ := hv i hi
    have hsubG : ∀ k, ∀ g ∈ bundle goods (completion R agents goods r o) k, g ∈ goods :=
      fun k g hg => (List.mem_filter.mp hg).1
    have hnd : ∀ k, (bundle goods (completion R agents goods r o) k).Nodup :=
      fun _ => List.Nodup.sublist List.filter_sublist hgd
    rw [value_core hWF hv hi ((hnd j).erase h) (fun g hg => hsubG j g (List.mem_of_mem_erase hg)),
      value_core hWF hv hi (hnd i) (hsubG i)]
    have hE : ∀ g, g ∈ (bundle goods (completion R agents goods r o) j).erase h ↔
        g ≠ h ∧ g ∈ bundle goods (completion R agents goods r o) j :=
      fun g => (hnd j).mem_erase_iff
    -- `i`'s own goods stay with `i`
    have hown : ∀ g ∈ goods, g ∈ R.holding i (r i) → g ∈ bundle goods (completion R agents goods r o) i ∧
        g ∉ (bundle goods (completion R agents goods r o) j).erase h := by
      intro g hgG hg
      have hX := completion_of_mem_holding (goods := goods) (o := o) hP hi hg
      refine ⟨List.mem_filter.mpr ⟨hgG, by simp [hX]⟩, fun hgE => ?_⟩
      have := (List.mem_filter.mp (List.mem_of_mem_erase hgE)).2
      simp [hX] at this
      exact hij this
    -- a good that `i` prefers is not in `A_j ∖ {h}`
    have hpref : ∀ g, Prefers R r i g → g ∉ (bundle goods (completion R agents goods r o) j).erase h := by
      intro g hpg hgE
      obtain ⟨hgh, hgj⟩ := (hE g).mp hgE
      exact hgh (completion_pref hP hV (ho.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)) hi hpg hgj hh).symm
    have h4 := hP.1 i hi
    have hra : R.rankOf i (R.a i) = 3 := by simp [Ranking.rankOf]
    have hrb : R.rankOf i (R.b i) = 2 := by simp [Ranking.rankOf, Ne.symm hab]
    have hrc : R.rankOf i (R.c i) = 1 := by simp [Ranking.rankOf, Ne.symm hac, Ne.symm hbc]
    have hpa : r i < 3 → R.a i ∉ (bundle goods (completion R agents goods r o) j).erase h :=
      fun hlt => hpref _ ⟨by omega, by omega⟩
    have hpb : r i < 2 → R.b i ∉ (bundle goods (completion R agents goods r o) j).erase h :=
      fun hlt => hpref _ ⟨by omega, by omega⟩
    have hpc : r i < 1 → R.c i ∉ (bundle goods (completion R agents goods r o) j).erase h :=
      fun hlt => hpref _ ⟨by omega, by omega⟩
    have hcases : r i = 0 ∨ r i = 1 ∨ r i = 2 ∨ r i = 3 ∨ r i = 4 := by omega
    rcases hcases with hr | hr | hr | hr | hr
    · simp [hpa (by omega), hpb (by omega), hpc (by omega)]
    · have hc := hown _ hci (by simp [hr, Ranking.holding])
      simp [hpa (by omega), hpb (by omega), hc.2]
    · have hb := hown _ hbi (by simp [hr, Ranking.holding])
      simp only [hpa (by omega), hb.1, hb.2, ↓reduceIte]
      repeat' split
      all_goals omega
    · have ha := hown _ hai (by simp [hr, Ranking.holding])
      by_cases hboth : R.b i ∈ (bundle goods (completion R agents goods r o) j).erase h ∧
          R.c i ∈ (bundle goods (completion R agents goods r o) j).erase h
      · -- `b i, c i, h` are three goods of `A_j`, so `j = o`
        exfalso
        obtain ⟨hbE, hcE⟩ := hboth
        obtain ⟨hbh, hbj⟩ := (hE _).mp hbE
        obtain ⟨hch, hcj⟩ := (hE _).mp hcE
        have hjo : j = o := Classical.byContradiction fun hjo =>
          completion_three hP hag hjo hbj hcj hh hbc hbh hch
        subst hjo
        rcases ho with hca | ⟨_, hall⟩
        · have hos := hca.1
          have hlen : (labelsInto R agents goods r j).length ≤ ((sources R agents r).erase j).length := by
            rw [List.length_erase_of_mem (mem_sources.mpr hos)]
            have := hca.2
            omega
          -- each of `b i, c i` is `o`'s good or a pool good outside `H_o`
          have cls : ∀ g ∈ bundle goods (completion R agents goods r j) j,
              g ∈ R.holding j (r j) ∨ (g ∈ pool R agents goods r ∧ g ∉ labelsInto R agents goods r j) := by
            intro g hg
            rcases mem_bundle_completion hP hg with h1 | ⟨hp, h1 | ⟨_, h1⟩⟩
            · exact Or.inl h1
            · exact absurd (List.of_mem_zip h1).2 (nodup_sources hag).not_mem_erase
            · refine Or.inr ⟨hp, fun hl => ?_⟩
              obtain ⟨s, hs⟩ := exists_mem_zip hl hlen
              exact h1 s hs
          rcases cls _ hbj with hbo | ⟨hbP, hbL⟩ <;> rcases cls _ hcj with hco | ⟨hcP, hcL⟩
          · exact hbc (Option.some.inj
              ((single_of_mem_holding_ne hos.2.1 hbo).symm.trans (single_of_mem_holding_ne hos.2.1 hco)))
          · exact hcL (mem_labelsInto_of_pairEdge
              ⟨hi, hos, hr, hcP, R.b i, single_of_mem_holding_ne hos.2.1 hbo, Or.inl ⟨rfl, rfl⟩⟩)
          · exact hbL (mem_labelsInto_of_pairEdge
              ⟨hi, hos, hr, hbP, R.c i, single_of_mem_holding_ne hos.2.1 hco, Or.inr ⟨rfl, rfl⟩⟩)
          · exact hNC i hi hr ⟨hbP, hcP⟩
        · have := hall i hi
          omega
      · simp only [ha.1, ha.2, ↓reduceIte]
        repeat' split
        all_goals first | omega | exact absurd ⟨‹_›, ‹_›⟩ hboth
    · have hb := hown _ hbi (by simp [hr, Ranking.holding])
      have hc := hown _ hci (by simp [hr, Ranking.holding])
      simp only [hb.1, hb.2, hc.1, hc.2, ↓reduceIte]
      repeat' split
      all_goals omega

end EFX

#print axioms EFX.pairLabel_eq_some
#print axioms EFX.completion_efx0
