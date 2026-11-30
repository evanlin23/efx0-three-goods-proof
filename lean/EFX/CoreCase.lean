import EFX.Peeling
import EFX.Partial

/-!
# Section 2: peeling and the core case

This file follows Section 2 of `paper/k3-short/main.tex`, over the list layer of `EFX/Lists.lean`.

- `peeling` (**Lemma 1, peeling**): let `P` be empty or a single good `p`, with `v_i(P) ≥ v_i(M ∖ P)`. If the other
  agents have an EFX₀ allocation of the goods outside `P`, then adding `A_i = P` keeps it EFX₀. The proofs of the
  two cases are `EFX.peelEmpty` and `EFX.peel` (`EFX/Peeling.lean`).
- `peelTest v goods i`: the peeling rule. Agent `i` leaves with nothing (`some none`) if it values no remaining good,
  and with its favorite remaining good `p` (`some (some p)`) if `v_i(G ∖ {p}) ≤ v_i(p)`; otherwise `none`.
  `findPeel` returns the first agent of a list that can be peeled. `peelTest_spec`: the rule's choice satisfies the
  hypotheses of Lemma 1.
- `rankingOf v goods g₀`: each agent's three favorite goods `a ≻ b ≻ c`, by value with ties broken by the order of
  `goods` (`g₀` is a default good, never used in the core case).
- `core_case` (**the core case**): if nobody can be peeled and every agent values at most three remaining goods, then
  every agent values exactly three, `rankingOf` is well formed, and `v` is a core-case valuation for it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EFX

variable {A G : Type} [DecidableEq A] [DecidableEq G]

/-- The goods outside `P`. -/
def without (goods : List G) : Option G → List G
  | none => goods
  | some p => goods.erase p

/-- Agent `i` takes `P` on top of the allocation `Z` of the other goods. -/
def addBundle (i : A) (P : Option G) (Z : G → A) : G → A :=
  match P with
  | none => Z
  | some p => extend i p Z

/-- **Lemma 1 (peeling).** Let `P` be empty or a single good with `v_i(P) ≥ v_i(M ∖ P)`. If the agents other than
`i` have an EFX₀ allocation `Z` of the goods outside `P`, then `Z` together with `A_i = P` is EFX₀. -/
theorem peeling (v : A → G → Nat) {i : A} {rest : List A} {goods : List G} {P : Option G} {Z : G → A}
    (hi : i ∉ rest) (hgd : goods.Nodup)
    (hP : match P with
      | none => ∀ g ∈ goods, v i g = 0
      | some p => p ∈ goods ∧ value v i (goods.erase p) ≤ v i p)
    (hZ : IsAllocation rest (without goods P) Z) (hE : EFX0L v rest (without goods P) Z) :
    IsAllocation (i :: rest) goods (addBundle i P Z) ∧ EFX0L v (i :: rest) goods (addBundle i P Z) := by
  match P, hP with
  | none, hP => exact peelEmpty v hi hZ hE hP
  | some p, ⟨hp, htop⟩ => exact peel v hi hp hgd hZ hE htop

/-- **The peeling rule** (Section 2): `some none` if `i` values no good of `goods`, `some (some p)` if its favorite
good `p` is worth at least all other goods together, and `none` otherwise. -/
def peelTest (v : A → G → Nat) (goods : List G) (i : A) : Option (Option G) :=
  match favorite (v i) goods with
  | none => some none
  | some p =>
    if v i p = 0 then some none
    else if value v i (goods.erase p) ≤ v i p then some (some p) else none

/-- The first agent of the list that can be peeled, with what it takes. -/
def findPeel (v : A → G → Nat) (goods : List G) : List A → Option (A × Option G)
  | [] => none
  | i :: rest =>
    match peelTest v goods i with
    | some P => some (i, P)
    | none => findPeel v goods rest

/-- What the peeling rule chooses satisfies the hypotheses of Lemma 1. -/
theorem peelTest_spec {v : A → G → Nat} {goods : List G} {i : A} {P : Option G}
    (h : peelTest v goods i = some P) :
    match P with
    | none => ∀ g ∈ goods, v i g = 0
    | some p => p ∈ goods ∧ value v i (goods.erase p) ≤ v i p := by
  unfold peelTest at h
  split at h
  · rename_i hf
    cases h
    intro g hg
    rw [(favorite_eq_none_iff _).mp hf] at hg
    simp at hg
  · rename_i p hf
    obtain ⟨hp, hmax⟩ := favorite_spec _ hf
    split at h
    · cases h
      intro g hg
      have := hmax g hg
      omega
    · split at h
      · cases h
        exact ⟨hp, by assumption⟩
      · cases h

theorem findPeel_some {v : A → G → Nat} {goods : List G} :
    ∀ {agents : List A} {i : A} {P : Option G}, findPeel v goods agents = some (i, P) →
      i ∈ agents ∧ peelTest v goods i = some P
  | [], _, _, h => by simp [findPeel] at h
  | j :: rest, i, P, h => by
    simp only [findPeel] at h
    split at h
    · rename_i Q hQ
      cases h
      exact ⟨List.mem_cons_self .., hQ⟩
    · have := findPeel_some h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem findPeel_none {v : A → G → Nat} {goods : List G} :
    ∀ {agents : List A}, findPeel v goods agents = none → ∀ i ∈ agents, peelTest v goods i = none
  | [], _, i, hi => by simp at hi
  | j :: rest, h, i, hi => by
    simp only [findPeel] at h
    split at h
    · cases h
    · rename_i hj
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hj
      · exact findPeel_none h i hi

/-- Each agent's three favorite goods `a ≻ b ≻ c`, by value, ties broken by the order of `goods`. -/
def rankingOf (v : A → G → Nat) (goods : List G) (g₀ : G) : Ranking A G where
  a i := (favorite (v i) goods).getD g₀
  b i := (favorite (v i) (goods.erase ((favorite (v i) goods).getD g₀))).getD g₀
  c i := (favorite (v i) ((goods.erase ((favorite (v i) goods).getD g₀)).erase
    ((favorite (v i) (goods.erase ((favorite (v i) goods).getD g₀))).getD g₀))).getD g₀

/-- **The core case for one agent.** If agent `i` cannot be peeled and values at most three goods, then its three
favorite goods `a ≻ b ≻ c` (as computed by `rankingOf`) are distinct goods of `goods`, with
`v (a) ≥ v (b) ≥ v (c) > 0`, `v (a) < v (b) + v (c)`, and value `0` for every other good. -/
theorem core_agent {v : A → G → Nat} {goods : List G} {i : A} (g₀ : G) (hgd : goods.Nodup)
    (hk : (relevant v i goods).length ≤ 3) (hnone : peelTest v goods i = none) :
    ((rankingOf v goods g₀).a i ∈ goods ∧ (rankingOf v goods g₀).b i ∈ goods ∧
      (rankingOf v goods g₀).c i ∈ goods ∧ (rankingOf v goods g₀).a i ≠ (rankingOf v goods g₀).b i ∧
      (rankingOf v goods g₀).a i ≠ (rankingOf v goods g₀).c i ∧
      (rankingOf v goods g₀).b i ≠ (rankingOf v goods g₀).c i) ∧
    (v i ((rankingOf v goods g₀).b i) ≤ v i ((rankingOf v goods g₀).a i) ∧
      v i ((rankingOf v goods g₀).c i) ≤ v i ((rankingOf v goods g₀).b i) ∧
      0 < v i ((rankingOf v goods g₀).c i) ∧
      v i ((rankingOf v goods g₀).a i) < v i ((rankingOf v goods g₀).b i) + v i ((rankingOf v goods g₀).c i) ∧
      ∀ g ∈ goods, g ≠ (rankingOf v goods g₀).a i → g ≠ (rankingOf v goods g₀).b i →
        g ≠ (rankingOf v goods g₀).c i → v i g = 0) := by
  unfold peelTest at hnone
  cases hfa : favorite (v i) goods with
  | none => rw [hfa] at hnone; cases hnone
  | some a =>
  rw [hfa] at hnone
  have ha0 : v i a ≠ 0 := by intro h; simp [h] at hnone
  have hlt : v i a < value v i (goods.erase a) := by
    apply Nat.lt_of_not_le
    intro h
    simp [ha0, h] at hnone
  obtain ⟨haG, hamax⟩ := favorite_spec _ hfa
  cases hfb : favorite (v i) (goods.erase a) with
  | none => rw [(favorite_eq_none_iff _).mp hfb] at hlt; simp at hlt
  | some b =>
  obtain ⟨hbE, hbmax⟩ := favorite_spec _ hfb
  have hba : b ≠ a := (hgd.mem_erase_iff.mp hbE).1
  have hbG : b ∈ goods := List.mem_of_mem_erase hbE
  have hval1 := value_erase v (i := i) hbE
  have hnd1 : (goods.erase a).Nodup := hgd.erase a
  cases hfc : favorite (v i) ((goods.erase a).erase b) with
  | none =>
    rw [(favorite_eq_none_iff _).mp hfc] at hval1
    have := hamax b hbG
    simp at hval1
    omega
  | some c =>
  obtain ⟨hcE, hcmax⟩ := favorite_spec _ hfc
  have hcb : c ≠ b := (hnd1.mem_erase_iff.mp hcE).1
  have hcE1 : c ∈ goods.erase a := (hnd1.mem_erase_iff.mp hcE).2
  have hca : c ≠ a := (hgd.mem_erase_iff.mp hcE1).1
  have hcG : c ∈ goods := List.mem_of_mem_erase hcE1
  have eR : (rankingOf v goods g₀).a i = a ∧ (rankingOf v goods g₀).b i = b ∧
      (rankingOf v goods g₀).c i = c := by
    simp [rankingOf, hfa, hfb, hfc]
  rw [eR.1, eR.2.1, eR.2.2]
  have hvb : v i b ≤ v i a := hamax b hbG
  have hvc : v i c ≤ v i b := hbmax c hcE1
  -- `v (c) > 0`: otherwise every good other than `a` and `b` is worthless and `v (a) ≥ v (b) = v (G ∖ {a})`
  have hc0 : 0 < v i c := by
    apply Nat.pos_of_ne_zero
    intro hc
    have : value v i ((goods.erase a).erase b) = 0 :=
      value_eq_zero_of_forall v i (fun g hg => by have := hcmax g hg; omega)
    omega
  -- every other good is worthless: otherwise `a, b, c, g` are four relevant goods
  have hzero : ∀ g ∈ goods, g ≠ a → g ≠ b → g ≠ c → v i g = 0 := by
    intro g hg hga hgb hgc
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hgE : g ∈ (goods.erase a).erase b :=
      (List.mem_erase_of_ne hgb).mpr ((List.mem_erase_of_ne hga).mpr hg)
    have hsub : ∀ x ∈ [a, b, c, g], x ∈ relevant v i goods := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [relevant, List.mem_filter, decide_eq_true_eq]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨haG, by omega⟩
      · exact ⟨hbG, by omega⟩
      · exact ⟨hcG, hc0⟩
      · exact ⟨hg, hpos⟩
    have hnd : [a, b, c, g].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨Ne.symm hba, Ne.symm hca, Ne.symm hga⟩, ⟨Ne.symm hcb, Ne.symm hgb⟩, Ne.symm hgc, not_false,
        List.nodup_nil⟩
    have := length_le_of_nodup_of_subset hnd hsub
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hval2 := value_erase v (i := i) hcE
  have hrest : value v i (((goods.erase a).erase b).erase c) = 0 := by
    apply value_eq_zero_of_forall v i
    intro g hg
    have hnd2 : ((goods.erase a).erase b).Nodup := hnd1.erase b
    have hgc : g ≠ c := (hnd2.mem_erase_iff.mp hg).1
    have hg2 : g ∈ (goods.erase a).erase b := (hnd2.mem_erase_iff.mp hg).2
    have hgb : g ≠ b := (hnd1.mem_erase_iff.mp hg2).1
    have hg1 : g ∈ goods.erase a := (hnd1.mem_erase_iff.mp hg2).2
    have hga : g ≠ a := (hgd.mem_erase_iff.mp hg1).1
    exact hzero g (List.mem_of_mem_erase hg1) hga hgb hgc
  refine ⟨⟨haG, hbG, hcG, Ne.symm hba, Ne.symm hca, Ne.symm hcb⟩, hvb, hvc, hc0, by omega, hzero⟩

/-- **The core case** (Section 2). If nobody can be peeled and every agent values at most three goods, then every
agent values exactly three goods `a ≻ b ≻ c` with `v (a) < v (b) + v (c)`: the ranking `rankingOf` is well formed
and `v` is a core-case valuation for it. -/
theorem core_case {v : A → G → Nat} {agents : List A} {goods : List G} (g₀ : G) (hgd : goods.Nodup)
    (hk : ∀ i ∈ agents, (relevant v i goods).length ≤ 3) (hnone : ∀ i ∈ agents, peelTest v goods i = none) :
    (rankingOf v goods g₀).WF agents goods ∧ (rankingOf v goods g₀).Core agents goods v :=
  ⟨fun i hi => (core_agent g₀ hgd (hk i hi) (hnone i hi)).1,
    fun i hi => (core_agent g₀ hgd (hk i hi) (hnone i hi)).2⟩

end EFX

#print axioms EFX.peeling
#print axioms EFX.core_case
