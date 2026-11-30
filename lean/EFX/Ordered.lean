import EFX.Algorithm
import EFX.RealValues

/-!
# The algorithm on ordered values, with a comparison oracle

The algorithm of Section 6 of `paper/k3-short/main.tex` (`EFX.run`, `EFX.algorithm`) runs on natural-number values.
This file runs it directly on values in any type `V` of `EFX/RealValues.lean` (`OrderedValue`: `0`, `+`, `≤`;
for instance nonnegative reals), where `≤` need not be decidable: every decision asks a comparison oracle
`le : V → V → Bool`, which is *correct* if `le x y = true ↔ x ≤ y`.

Only the value-dependent parts of the algorithm change; the core (`EFX.core`) uses only the ranking.
- `Ordered.valueO v i S`: agent `i`'s value for a list of goods, computed with `+` and `0`.
- `Ordered.favoriteO le f S`: the first good of `S` of largest value (as `EFX.favorite`; ties to the first good).
- `Ordered.peelTestO` (the peeling rule of Section 2): agent `i` values no remaining good iff its favorite remaining
  good `p` has `le (v i p) 0`, and then leaves with nothing; it leaves with `p` iff
  `le (v_i(G ∖ {p})) (v i p)`. `Ordered.findPeelO`: the first agent that can be peeled.
- `Ordered.rankingOfO`: each agent's three favorite goods (as `EFX.rankingOf`), with `favoriteO`.
- `Ordered.relevantO le v i goods`: the relevant goods, those with `¬ le (v i g) 0` (used by the counted
  program of `EFX/CostRun.lean`).
- `Ordered.runO`, `algorithmO`: the algorithm (as `EFX.run`, `EFX.algorithm`): peel, then `core` with the ranking.

**The algorithm makes the same decisions on the values as on natural-number values with the same comparisons**
(`algorithmO_eq`). Each decision compares the values for one agent of two duplicate-free lists of goods: two goods
(the favorite), a good and nothing (relevance), the other remaining goods and the favorite (the peeling test).
With a duplicate-free list, a list sum is a `finSumO`/`finSum` over the goods with a membership predicate
(`finSumO_support`), so `Agree` (`EFX/RealValues.lean`) preserves it (`listAgree_of_agree`). Hence, if `w` agrees
with `v` and the oracle is correct, `algorithmO le I hn = algorithm ⟨I.n, I.m, w⟩ hn`. At `V = Nat`, `v` agrees
with itself (`listAgree_nat`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EFX
namespace Ordered

open OrderedValue

/-! ## The value-dependent parts, with an oracle -/

section favorite
variable {V G : Type}

/-- The first good of `S` of largest value under `f`, comparing with the oracle `le` (as `EFX.favorite`);
`none` iff `S = []`. -/
def favoriteO (le : V → V → Bool) (f : G → V) : List G → Option G
  | [] => none
  | g :: S =>
    match favoriteO le f S with
    | none => some g
    | some h => if le (f h) (f g) then some g else some h

/-- `favoriteO` makes the same choices as `favorite` on values with the same comparisons. -/
theorem favoriteO_eq {le : V → V → Bool} {f : G → V} {w : G → Nat}
    (h : ∀ g g', le (f g') (f g) = true ↔ w g' ≤ w g) : ∀ S : List G, favoriteO le f S = favorite w S
  | [] => rfl
  | g :: S => by
    simp only [favoriteO, favorite, favoriteO_eq h S]
    cases favorite w S with
    | none => rfl
    | some x =>
      by_cases hx : w x ≤ w g
      · simp [hx, (h g x).mpr hx]
      · have : le (f x) (f g) = false := by
          cases e : le (f x) (f g)
          · rfl
          · exact absurd ((h g x).mp e) hx
        simp [hx, this]

end favorite

section defs
variable {V : Type} [OrderedValue V] {A G : Type} [DecidableEq A] [DecidableEq G]

/-- Agent `i`'s value for a list of goods, `v i g₁ + (v i g₂ + ⋯ + 0)` (as `EFX.value`). -/
def valueO (v : A → G → V) (i : A) (S : List G) : V := listSum (S.map (v i))

/-- Agent `i`'s relevant goods among `goods`: those with `¬ le (v i g) 0` (as `EFX.relevant`). -/
def relevantO (le : V → V → Bool) (v : A → G → V) (i : A) (goods : List G) : List G :=
  goods.filter (fun g => !le (v i g) 0)

/-- **The peeling rule** with the oracle (as `EFX.peelTest`): `some none` if `i` values no good of `goods` (its
favorite `p` has `le (v i p) 0`), `some (some p)` if `le (v_i(goods ∖ {p})) (v_i(p))`, and `none` otherwise. -/
def peelTestO (le : V → V → Bool) (v : A → G → V) (goods : List G) (i : A) : Option (Option G) :=
  match favoriteO le (v i) goods with
  | none => some none
  | some p =>
    if le (v i p) 0 then some none
    else if le (valueO v i (goods.erase p)) (v i p) then some (some p) else none

/-- The first agent of the list that can be peeled, with what it takes (as `EFX.findPeel`). -/
def findPeelO (le : V → V → Bool) (v : A → G → V) (goods : List G) : List A → Option (A × Option G)
  | [] => none
  | i :: rest =>
    match peelTestO le v goods i with
    | some P => some (i, P)
    | none => findPeelO le v goods rest

/-- Each agent's three favorite goods `a ≻ b ≻ c`, with the oracle, ties broken by the order of `goods` (as
`EFX.rankingOf`). -/
def rankingOfO (le : V → V → Bool) (v : A → G → V) (goods : List G) (g₀ : G) : Ranking A G where
  a i := (favoriteO le (v i) goods).getD g₀
  b i := (favoriteO le (v i) (goods.erase ((favoriteO le (v i) goods).getD g₀))).getD g₀
  c i := (favoriteO le (v i) ((goods.erase ((favoriteO le (v i) goods).getD g₀)).erase
    ((favoriteO le (v i) (goods.erase ((favoriteO le (v i) goods).getD g₀))).getD g₀))).getD g₀

/-- **The algorithm over lists** with the oracle (as `EFX.run`): peel while at least two agents remain, then run the
core with the ranking `rankingOfO`. -/
def runO (le : V → V → Bool) (v : A → G → V) (d : A) : Nat → List A → List G → G → A
  | 0, _, _ => fun _ => d
  | fuel + 1, agents, goods =>
    match agents with
    | [] => fun _ => d
    | [i] => fun _ => i
    | i :: j :: rest =>
      match findPeelO le v goods (i :: j :: rest) with
      | some (k, P) => addBundle k P (runO le v d fuel ((i :: j :: rest).erase k) (without goods P))
      | none =>
        match goods with
        | [] => fun _ => d
        | g₀ :: _ => core (rankingOfO le v goods g₀) (i :: j :: rest) goods d

end defs

/-! ## Agreement on lists of goods -/

section agree
variable {V : Type} [OrderedValue V] {A G : Type} [DecidableEq A] [DecidableEq G]

/-- `v` (values in `V`) and `w` (natural numbers) give the same answer to every comparison between the values of
two duplicate-free lists of goods, for every agent. -/
def ListAgree (v : A → G → V) (w : A → G → Nat) : Prop :=
  ∀ (i : A) (S T : List G), S.Nodup → T.Nodup → (valueO v i S ≤ valueO v i T ↔ value w i S ≤ value w i T)

theorem valueO_nil (v : A → G → V) (i : A) : valueO v i [] = 0 := rfl

theorem valueO_single (v : A → G → V) (i : A) (g : G) : valueO v i [g] = v i g :=
  OrderedValue.add_zero (v i g)

variable {v : A → G → V} {w : A → G → Nat}

/-- Two goods compare the same way. -/
theorem ListAgree.single (hA : ListAgree v w) (i : A) (g g' : G) : v i g ≤ v i g' ↔ w i g ≤ w i g' := by
  have := hA i [g] [g'] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
  rwa [valueO_single, valueO_single, value_cons, value_cons, value_nil] at this

/-- A good is worth nothing for `v` iff it is worth nothing for `w`. -/
theorem ListAgree.zero (hA : ListAgree v w) (i : A) (g : G) : v i g ≤ 0 ↔ w i g = 0 := by
  have := hA i [g] [] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) List.nodup_nil
  rw [valueO_single, valueO_nil, value_cons, value_nil] at this
  rw [this]; omega

/-- The value of a duplicate-free list compares with a good the same way. -/
theorem ListAgree.sum_le (hA : ListAgree v w) (i : A) {S : List G} (hS : S.Nodup) (p : G) :
    valueO v i S ≤ v i p ↔ value w i S ≤ w i p := by
  have := hA i S [p] hS (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
  rwa [valueO_single, value_cons, value_nil, Nat.add_zero] at this

variable {le : V → V → Bool}

/-- With a correct oracle, every agent's favorite good is the same for `v` and `w`. -/
theorem favoriteO_v_eq (hle : ∀ x y, le x y = true ↔ x ≤ y) (hA : ListAgree v w) (i : A) (S : List G) :
    favoriteO le (v i) S = favorite (w i) S :=
  favoriteO_eq (fun g g' => (hle _ _).trans (hA.single i g' g)) S

/-- With a correct oracle, the relevant goods are the same for `v` and `w`. -/
theorem relevantO_eq (hle : ∀ x y, le x y = true ↔ x ≤ y) (hA : ListAgree v w) (i : A) (goods : List G) :
    relevantO le v i goods = relevant w i goods := by
  unfold relevantO relevant
  refine List.filter_congr fun g _ => ?_
  have e := (hle (v i g) 0).trans (hA.zero i g)
  cases h : le (v i g) 0
  · have : w i g ≠ 0 := fun h0 => by rw [e.mpr h0] at h; cases h
    simp; omega
  · have := e.mp h
    simp [this]

/-- The peeling rule makes the same decision for `v` and `w`. -/
theorem peelTestO_eq (hle : ∀ x y, le x y = true ↔ x ≤ y) (hA : ListAgree v w) {goods : List G}
    (hgd : goods.Nodup) (i : A) : peelTestO le v goods i = peelTest w goods i := by
  unfold peelTestO peelTest
  rw [favoriteO_v_eq hle hA]
  cases favorite (w i) goods with
  | none => rfl
  | some p =>
    simp only
    by_cases h0 : w i p = 0
    · have : le (v i p) 0 = true := (hle _ _).mpr ((hA.zero i p).mpr h0)
      simp [h0, this]
    · have h0' : le (v i p) 0 = false := by
        cases e : le (v i p) 0
        · rfl
        · exact absurd ((hA.zero i p).mp ((hle _ _).mp e)) h0
      have e := (hle _ _).trans (hA.sum_le i (hgd.erase p) p)
      by_cases hs : value w i (goods.erase p) ≤ w i p
      · simp [h0, h0', hs, e.mpr hs]
      · have : le (valueO v i (goods.erase p)) (v i p) = false := by
          cases e' : le (valueO v i (goods.erase p)) (v i p)
          · rfl
          · exact absurd (e.mp e') hs
        simp [h0, h0', hs, this]

/-- The search for a peelable agent finds the same agent for `v` and `w`. -/
theorem findPeelO_eq (hle : ∀ x y, le x y = true ↔ x ≤ y) (hA : ListAgree v w) {goods : List G}
    (hgd : goods.Nodup) : ∀ agents : List A, findPeelO le v goods agents = findPeel w goods agents
  | [] => rfl
  | i :: rest => by
    simp only [findPeelO, findPeel, peelTestO_eq hle hA hgd i, findPeelO_eq hle hA hgd rest]
    cases peelTest w goods i <;> rfl

/-- The ranking is the same for `v` and `w`. -/
theorem rankingOfO_eq (hle : ∀ x y, le x y = true ↔ x ≤ y) (hA : ListAgree v w) (goods : List G) (g₀ : G) :
    rankingOfO le v goods g₀ = rankingOf w goods g₀ := by
  simp only [rankingOfO, rankingOf, favoriteO_v_eq hle hA]

/-- **The algorithm makes the same decisions for `v` and `w`** (lists). -/
theorem runO_eq (hle : ∀ x y, le x y = true ↔ x ≤ y) (hA : ListAgree v w) (d : A) :
    ∀ (fuel : Nat) (agents : List A) (goods : List G), goods.Nodup →
      runO le v d fuel agents goods = run w d fuel agents goods
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | _ + 1, [_], _, _ => rfl
  | fuel + 1, i :: j :: rest, goods, hgd => by
    simp only [runO, run, findPeelO_eq hle hA hgd]
    cases findPeel w goods (i :: j :: rest) with
    | some kP =>
      obtain ⟨k, P⟩ := kP
      simp only
      rw [runO_eq hle hA d fuel _ _ (without_nodup hgd P)]
    | none =>
      cases goods with
      | nil => rfl
      | cons g₀ gs => simp only [rankingOfO_eq hle hA]

end agree

/-! ## Agreement from `Agree`, and at `V = Nat` -/

/-- At `V = Nat`, `listSum` is `List.sum`. -/
theorem listSum_nat : ∀ l : List Nat, listSum l = l.sum
  | [] => rfl
  | a :: l => by rw [listSum, List.sum_cons, listSum_nat l]

section fin
variable {V : Type} [OrderedValue V] {A : Type} [DecidableEq A] {k : Nat}

/-- **Agreement on subset sums gives agreement on lists**: over a duplicate-free list, a list sum is the sum over
the goods with the membership predicate (`finSumO_support`), which `Agree` preserves. -/
theorem listAgree_of_agree {v : A → Fin k → V} {w : A → Fin k → Nat} (hw : ∀ i, Agree (v i) (w i)) :
    ListAgree v w := by
  intro i S T hS hT
  have e1 : ∀ L : List (Fin k), L.Nodup →
      finSumO k (fun g => if g ∈ L then v i g else 0) = valueO v i L := fun L hL => by
    rw [finSumO_support k L _ hL (fun g hg => by simp [hg])]
    unfold valueO
    congr 1
    exact List.map_congr_left fun g hg => by simp [hg]
  have e2 : ∀ L : List (Fin k), L.Nodup →
      finSum k (fun g => if g ∈ L then w i g else 0) = value w i L := fun L hL => by
    rw [← finSumO_nat, finSumO_support k L _ hL (fun g hg => by simp [hg]), listSum_nat]
    unfold value
    congr 1
    exact List.map_congr_left fun g hg => by simp [hg]
  have := hw i (· ∈ S) (· ∈ T)
  rwa [e1 S hS, e1 T hT, e2 S hS, e2 T hT] at this

end fin

/-- With a correct oracle, the number of relevant goods is `OInst.numRelevant`. -/
theorem relevantO_length {V : Type} [OrderedValue V] {le : V → V → Bool} (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (I : OInst V) (i : Fin I.n) : (relevantO le I.v i (List.finRange I.m)).length = I.numRelevant i := by
  classical
  unfold OInst.numRelevant relevantO
  rw [finSum_eq_sum, sum_map_ite (fun g => ¬ I.v i g ≤ 0) (fun _ => 1), sum_map_one]
  congr 1
  refine List.filter_congr fun g _ => ?_
  cases e : le (I.v i g) 0
  · have : ¬ I.v i g ≤ 0 := fun h => by rw [(hle _ _).mpr h] at e; cases e
    simp [this]
  · simp [(hle _ _).mp e]

/-- At `V = Nat`, values agree with themselves. -/
theorem listAgree_nat {A G : Type} (v : A → G → Nat) : ListAgree v v := fun i S T _ _ => by
  unfold valueO
  rw [listSum_nat, listSum_nat]
  exact Iff.rfl

/-- The oracle `Nat.ble` is correct. -/
theorem nat_ble_correct : ∀ x y : Nat, Nat.ble x y = true ↔ x ≤ y := fun x y => by
  rw [Nat.ble_eq]

end Ordered

/-! ## The algorithm on an instance with ordered values -/

/-- **The algorithm** on an instance with values in `V` and `n ≥ 1` agents, every decision made by the comparison
oracle `le` (as `EFX.algorithm`). -/
def algorithmO {V : Type} [OrderedValue V] (le : V → V → Bool) (I : OInst V) (hn : 0 < I.n) : I.Alloc :=
  Ordered.runO le I.v ⟨0, hn⟩ I.n (List.finRange I.n) (List.finRange I.m)

/-- **The algorithm makes the same decisions on the values as on natural-number values with the same
comparisons.** If `w` agrees with `v` on every comparison of two subset sums (`Agree`, as given by
`EFX.nat_values_exist`) and the oracle is correct, the algorithm on `v` returns the algorithm's allocation on `w`. -/
theorem algorithmO_eq {V : Type} [OrderedValue V] (le : V → V → Bool) (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (I : OInst V) (hn : 0 < I.n) (w : Fin I.n → Fin I.m → Nat) (hw : ∀ i, Agree (I.v i) (w i)) :
    algorithmO le I hn = algorithm ⟨I.n, I.m, w⟩ hn :=
  Ordered.runO_eq hle (Ordered.listAgree_of_agree hw) _ _ _ _ (List.nodup_finRange _)

end EFX

/-! ## Axiom certificates (audited by `check.sh`) -/

#print axioms EFX.Ordered.peelTestO_eq
#print axioms EFX.Ordered.runO_eq
#print axioms EFX.Ordered.listAgree_of_agree
#print axioms EFX.algorithmO_eq
