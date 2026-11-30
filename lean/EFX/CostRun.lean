import EFX.CostCore
import EFX.Ordered

/-!
# Running time, part 2: the whole algorithm in `O((n + 1)(n + m + 1))` counted operations, on ordered values

This file follows the running-time paragraph of Section 6 of `paper/k3-short/main.tex` (the proof of Theorem 1):
"the relevant goods and rankings are found in `O(nm)` time … once the goods that have left are marked, an agent's
favorite remaining good and its peeling test take constant time, and the at most `n` peeling rounds take `O(n²)` time
in total", and the core (`EFX.coreC`, `EFX/CostCore.lean`) takes `O(n(n + m))`; "every decision compares sums of at
most two values of one agent".

The counted program works on values in any type `V` of `EFX/RealValues.lean` (`OrderedValue`, for instance
nonnegative reals), and makes every decision with a comparison oracle `le : V → V → Bool`, as the algorithm
`EFX.algorithmO` of `EFX/Ordered.lean` does. The core uses only the ranking, so only the value-dependent parts take
`le` and `V`: the relevant goods, the peeling test, the search for a peelable agent and the ranking. The program is
`EFX.algorithmOC le I hn` (cost monad `EFX.Timed`); natural-number values are the instance `V = Nat`, `le = Nat.ble`
(`EFX.algorithmC`).

**Cost units** (those of `EFX/Timed.lean` and of the core): one unit per list cell visited, per comparison of two
goods or agents, per call of the oracle (a comparison of two values or sums of values), per addition of two values,
per read of a table or of an input value `v i g`, and per array write. An array is its read function `Fin k → β`:
`rd` (a read) and `wr` (a write) cost one unit each, `constT k b` (a new array with every entry `b`) costs `k`, and
`EFX.Timed.mkTable` costs its entries plus `k`. Pattern matching and building pairs, options and structures are
free. Every array is used single-threaded (once an entry is written, the old version is never read again), so a RAM
implementation writes it in place.

**What is counted** (`EFX.algorithmOC`):
1. *Reading the input*: the lists of agents and goods (`finRangeC`, `n` and `m` units), every agent's relevant goods
   among all goods (`relEntryC`: `¬ le (v i g) 0`, one value read and one oracle call per pair: `n (3m + 1)` units),
   and the array `inG` of the remaining goods (`m` units).
2. *Peeling* (`peelC`, as `EFX.Ordered.runO` and `EFX.run`, at most `n` rounds). A round tests the remaining agents
   in order (`findPeelC`); the test of agent `i` (`testC`) reads only its at most three relevant goods and `inG`: it
   keeps those still present, takes the favorite among them (`favoriteC`), and compares its value with the sum of the
   others (`valueC`, one addition per good; `27` units at most). The peeled agent leaves the list of agents
   (`eraseC`), its good leaves the list of goods (`eraseC`) and `inG` (`wr`), and is written into the allocation of
   the rest (`wr`, the value of `EFX.extend`). A round costs at most `29 n + m + 3`; the last agent takes everything
   (a new array).
3. *The core*: the ranking (`rankingC`, as `EFX.Ordered.rankingOfO`: three passes of `favoriteC` per agent, the goods
   found erased in between, at most `n (11 m + 1)` units), then the counted core `EFX.coreC`, at most
   `coreK (|agents| + 1)(n + m + 1)` (`EFX.coreC_cost`).

**Values.** The program's value is proved once, against the algorithm on natural-number values `w` with the same
comparisons (`EFX.Ordered.ListAgree`): `peelC_val`, `EFX.algorithmOC_val_of_agree`. The test of agent `i` from its
relevant goods (`peelRelO`) decides as `peelRel w i` (`peelRelO_eq`), and `peelTest_eq_rel` proves that this is
exactly `EFX.peelTest w goods i`: `favorite` returns the first good of largest value and filtering keeps the order, so
the favorite over all remaining goods and over the remaining relevant goods agree when its value is positive, and
`w_i(G ∖ {p})` is the value of the remaining relevant goods other than `p`. The parts: `testC_val`, `findPeelC_val`,
`rankingC_val`, `peelC_val`; `EFX.coreC_val` needs the ranking to be well formed, which `EFX.core_case` gives when
every agent has at most three relevant goods.

**Results.**
- `EFX.algorithmOC_cost_poly`: for every oracle under which every agent has at most three relevant goods, at most
  `coreK (n + 1)(n + m + 1) + 29 n² + 15 nm + 34 n + 3 m + 1` operations. The parts: `testC_cost`,
  `findPeelC_cost`, `rankingC_cost`, `peelC_cost`.
- Natural-number values (the instance `V = Nat`, `le = Nat.ble`; `v` agrees with itself): `EFX.algorithmC_val`
  (`(algorithmC I hn).val = algorithm I hn` when every agent positively values at most three goods),
  `EFX.algorithmC_cost_poly`, `EFX.algorithmC_cost` (at most `(coreK + 30)(n + 1)(n + m + 1)` operations, reading the
  input included), and `EFX.running_time` (**the running time of Theorem 1**, at most `1130 (n + 1)(n + m + 1)`).
- Ordered values: `EFX.algorithmOC_val` (`(algorithmOC le I hn).val = algorithmO le I hn` for a correct oracle,
  nonnegative values and at most three relevant goods per agent: both are the algorithm on the natural-number values
  of `EFX.nat_values_exist`, by `EFX.algorithmOC_val_of_agree` and `EFX.algorithmO_eq`), `EFX.algorithmOC_cost`, and
  `EFX.running_time_ordered` (**the running time of Theorem 1 on ordered values**, at most `1130 (n + 1)(n + m + 1)`
  oracle calls, additions, reads and other counted operations).

The constant `coreK` of the core is used only through `EFX.coreC_cost`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EFX
namespace CostRun

open Timed

/-! ## Arrays: reads, writes, new arrays -/

section arrays
variable {α β : Type}

/-- Read entry `a` of the array `f`: one unit. -/
def rd (f : α → β) (a : α) : Timed β := ⟨f a, 1⟩

/-- Write `b` into entry `a` of the array `f`: one unit. -/
def wr [DecidableEq α] (f : α → β) (a : α) (b : β) : Timed (α → β) :=
  ⟨fun x => if x = a then b else f x, 1⟩

@[simp] theorem rd_val (f : α → β) (a : α) : (rd f a).val = f a := rfl
@[simp] theorem rd_cost (f : α → β) (a : α) : (rd f a).cost = 1 := rfl
@[simp] theorem wr_val [DecidableEq α] (f : α → β) (a : α) (b : β) :
    (wr f a b).val = fun x => if x = a then b else f x := rfl
@[simp] theorem wr_cost [DecidableEq α] (f : α → β) (a : α) (b : β) : (wr f a b).cost = 1 := rfl

/-- A new array of `k` entries, all `b`: `k` units. -/
def constT (k : Nat) (b : β) : Timed (Fin k → β) := mkTable k (fun _ => pure b)

@[simp] theorem constT_val (k : Nat) (b : β) : (constT k b).val = fun _ => b := by
  simp [constT]

theorem constT_cost (k : Nat) (b : β) : (constT k b).cost ≤ k := by
  have := mkTable_cost k (fun _ => (pure b : Timed β)) 0 (fun _ => by simp)
  simpa [constT] using this

/-- `List.finRange k`: one unit per element. -/
def finRangeC (k : Nat) : Timed (List (Fin k)) := do
  tick k
  pure (List.finRange k)

@[simp] theorem finRangeC_val (k : Nat) : (finRangeC k).val = List.finRange k := rfl
@[simp] theorem finRangeC_cost (k : Nat) : (finRangeC k).cost = k := rfl

end arrays

/-! ## Favorites and values, counted -/

section favorite
variable {V G : Type}

/-- `favoriteO le f S` (`EFX.Ordered.favoriteO`), with `f` a counted function (a value read): one oracle call per
good. -/
def favoriteC (le : V → V → Bool) (f : G → Timed V) : List G → Timed (Option G)
  | [] => pure none
  | g :: S => do
    let r ← favoriteC le f S
    match r with
    | none => do tick 1; pure (some g)
    | some h => do
      let fh ← f h
      let fg ← f g
      tick 1
      pure (if le fh fg then some g else some h)

@[simp] theorem favoriteC_val (le : V → V → Bool) (f : G → Timed V) : ∀ S : List G,
    (favoriteC le f S).val = Ordered.favoriteO le (fun g => (f g).val) S
  | [] => rfl
  | g :: S => by
    unfold favoriteC Ordered.favoriteO
    simp only [bind_val, favoriteC_val le f S]
    cases Ordered.favoriteO le (fun g => (f g).val) S with
    | none => rfl
    | some h => simp only [bind_val, pure_val]

theorem favoriteC_rd_cost (le : V → V → Bool) (f : G → V) : ∀ S : List G,
    (favoriteC le (fun g => rd f g) S).cost ≤ 3 * S.length
  | [] => by simp [favoriteC]
  | g :: S => by
    have ih := favoriteC_rd_cost le f S
    simp only [favoriteC, bind_cost, List.length_cons]
    split
    · simp only [bind_cost, tick_cost, pure_cost]; omega
    · simp only [bind_cost, rd_cost, tick_cost, pure_cost]; omega

end favorite

section sums
variable {V : Type} [OrderedValue V] {α : Type}

/-- The sum in `V` of `f` over a list (`OrderedValue.listSum`): one unit per element (the addition), plus the
element's cost. -/
def sumC (f : α → Timed V) : List α → Timed V
  | [] => pure 0
  | x :: xs => do
    tick 1
    let y ← f x
    let s ← sumC f xs
    pure (y + s)

@[simp] theorem sumC_val (f : α → Timed V) : ∀ l : List α,
    (sumC f l).val = OrderedValue.listSum (l.map (fun x => (f x).val))
  | [] => rfl
  | x :: xs => by simp [sumC, sumC_val f xs, OrderedValue.listSum]

theorem sumC_cost (f : α → Timed V) (B : Nat) : ∀ l : List α, (∀ x ∈ l, (f x).cost ≤ B) →
    (sumC f l).cost ≤ l.length * (B + 1)
  | [], _ => by simp [sumC]
  | x :: xs, h => by
    have := sumC_cost f B xs (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [sumC, bind_cost, tick_cost, pure_cost, List.length_cons, Nat.succ_mul]
    omega

end sums

section generic
variable {V : Type} [OrderedValue V] {A G : Type} [DecidableEq A] [DecidableEq G]

/-- `valueO v i S` (`EFX.Ordered.valueO`): one value read per good (and one addition, counted by `sumC`). -/
def valueC (v : A → G → V) (i : A) (S : List G) : Timed V :=
  sumC (fun g => do tick 1; pure (v i g)) S

@[simp] theorem valueC_val (v : A → G → V) (i : A) (S : List G) :
    (valueC v i S).val = Ordered.valueO v i S := by
  simp [valueC, Ordered.valueO]

theorem valueC_cost (v : A → G → V) (i : A) (S : List G) : (valueC v i S).cost ≤ 2 * S.length := by
  have := sumC_cost (fun g => do tick 1; pure (v i g)) 1 S (fun _ _ => by simp)
  simp only [valueC]
  omega

end generic

/-! ## The peeling rule from the relevant goods -/

section peel
variable {A G : Type} [DecidableEq A] [DecidableEq G]

/-- The peeling rule for agent `i`, computed from `R`, its relevant goods among the remaining goods. -/
def peelRel (v : A → G → Nat) (i : A) (R : List G) : Option (Option G) :=
  match favorite (v i) R with
  | none => some none
  | some p => if value v i (R.erase p) ≤ v i p then some (some p) else none

omit [DecidableEq G] in
/-- The favorite among the goods of positive value is the favorite, if its value is positive. -/
theorem favorite_filter_pos (f : G → Nat) : ∀ l : List G,
    favorite f (l.filter (fun g => 0 < f g)) = (favorite f l).bind (fun p => if f p = 0 then none else some p)
  | [] => by simp [favorite]
  | g :: S => by
    have ih := favorite_filter_pos f S
    by_cases hg : 0 < f g
    · have hg' : f g ≠ 0 := by omega
      rw [List.filter_cons_of_pos (by simpa using hg)]
      simp only [favorite, ih]
      cases hS : favorite f S with
      | none => simp [hg']
      | some p =>
        by_cases hp : f p = 0
        · simp [hp, hg']
        · by_cases hpg : f p ≤ f g
          · simp [hp, hpg, hg']
          · simp [hp, hpg]
    · have hg0 : f g = 0 := by omega
      rw [List.filter_cons_of_neg (by simpa using hg)]
      simp only [favorite, ih]
      cases hS : favorite f S with
      | none => simp [hg0]
      | some p =>
        by_cases hp : f p = 0
        · simp [hp, hg0]
        · have : ¬ f p ≤ f g := by omega
          simp [hp, this]

omit [DecidableEq A] in
/-- **The peeling rule needs only the relevant goods**: `peelTest` is `peelRel` on the relevant remaining goods.
The favorite good over all remaining goods and over the relevant ones agree when its value is positive (`favorite`
returns the first good of largest value, and filtering keeps the order), and `v_i(G ∖ {p})` is the value of the
relevant goods other than `p`. -/
theorem peelTest_eq_rel (v : A → G → Nat) (goods : List G) (i : A) :
    peelTest v goods i = peelRel v i (relevant v i goods) := by
  unfold peelTest peelRel relevant
  rw [favorite_filter_pos]
  cases hf : favorite (v i) goods with
  | none => simp
  | some p =>
    by_cases h0 : v i p = 0
    · simp [h0]
    · simp only [Option.bind_some, h0, ↓reduceIte]
      have hp := (favorite_spec _ hf).1
      have hpf : p ∈ goods.filter (fun g => 0 < v i g) := List.mem_filter.mpr ⟨hp, by simp; omega⟩
      have e1 := value_erase v (i := i) hp
      have e2 := value_erase v (i := i) hpf
      have e3 := value_relevant v i goods
      unfold relevant at e3
      have : value v i (goods.erase p) = value v i ((goods.filter (fun g => 0 < v i g)).erase p) := by omega
      rw [this]

omit [DecidableEq A] in
/-- `findPeel` is a search: the first agent whose test succeeds. -/
theorem findPeel_eq_findSome (v : A → G → Nat) (goods : List G) : ∀ agents : List A,
    findPeel v goods agents = agents.findSome? (fun i => (peelTest v goods i).map (fun s => (i, s)))
  | [] => rfl
  | i :: rest => by
    simp only [findPeel, List.findSome?_cons]
    cases peelTest v goods i with
    | none => simp [findPeel_eq_findSome v goods rest]
    | some P => rfl

end peel

section peelO
variable {V : Type} [OrderedValue V] {A G : Type} [DecidableEq A] [DecidableEq G]

/-- The peeling rule for agent `i` with the oracle `le`, computed from `R`, its relevant goods among the remaining
goods (as `peelRel`). -/
def peelRelO (le : V → V → Bool) (v : A → G → V) (i : A) (R : List G) : Option (Option G) :=
  match Ordered.favoriteO le (v i) R with
  | none => some none
  | some p => if le (Ordered.valueO v i (R.erase p)) (v i p) then some (some p) else none

/-- With a correct oracle, `peelRelO` decides as `peelRel` on natural-number values with the same comparisons. -/
theorem peelRelO_eq {le : V → V → Bool} {v : A → G → V} {w : A → G → Nat} (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (hA : Ordered.ListAgree v w) (i : A) {R : List G} (hR : R.Nodup) : peelRelO le v i R = peelRel w i R := by
  unfold peelRelO peelRel
  rw [Ordered.favoriteO_v_eq hle hA]
  cases favorite (w i) R with
  | none => rfl
  | some p =>
    simp only
    have e := (hle _ _).trans (hA.sum_le i (hR.erase p) p)
    by_cases hs : value w i (R.erase p) ≤ w i p
    · simp [hs, e.mpr hs]
    · have : le (Ordered.valueO v i (R.erase p)) (v i p) = false := by
        cases e' : le (Ordered.valueO v i (R.erase p)) (v i p)
        · rfl
        · exact absurd (e.mp e') hs
      simp [hs, this]

end peelO

/-! ## Over `Fin n`, `Fin m` -/

section fin
variable {n m : Nat}

/-- Filtering a duplicate-free list by membership in one of its sublists gives the sublist. -/
theorem filter_mem_of_sublist {α : Type} [DecidableEq α] {L l : List α} (hL : L.Nodup) (h : l.Sublist L) :
    L.filter (fun x => decide (x ∈ l)) = l := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
    have ha : a ∉ _ := (List.nodup_cons.mp hL).1
    rw [List.filter_cons_of_neg (by simpa using fun h' => ha (h.subset h')), ih (List.nodup_cons.mp hL).2]
  | cons_cons a h ih =>
    have ha := (List.nodup_cons.mp hL).1
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    refine (List.filter_congr fun x hx => ?_).trans (ih (List.nodup_cons.mp hL).2)
    have : x ≠ a := fun e => ha (e ▸ hx)
    simp [this]

/-- The relevant goods among the remaining goods, from the relevant goods among all goods. -/
theorem relevant_filter (v : Fin n → Fin m → Nat) (i : Fin n) {goods : List (Fin m)}
    (hsub : goods.Sublist (List.finRange m)) :
    (relevant v i (List.finRange m)).filter (fun g => decide (g ∈ goods)) = relevant v i goods := by
  unfold relevant
  rw [List.filter_filter]
  conv => rhs; rw [← filter_mem_of_sublist (List.nodup_finRange m) hsub]
  rw [List.filter_filter]
  exact List.filter_congr fun x _ => Bool.and_comm _ _

/-! ## Reading the input: the relevant goods -/

variable {V : Type} [OrderedValue V]

/-- Relevance, `¬ le (v i g) 0`: one value read and one oracle call. -/
def posC (le : V → V → Bool) (v : Fin n → Fin m → V) (i : Fin n) (g : Fin m) : Timed Bool := do
  tick 2
  pure (!le (v i g) 0)

/-- Agent `i`'s relevant goods among `goods`: one pass over the goods. -/
def relEntryC (le : V → V → Bool) (v : Fin n → Fin m → V) (goods : List (Fin m)) (i : Fin n) :
    Timed (List (Fin m)) :=
  filterC (posC le v i) goods

/-- The table of every agent's relevant goods among all goods. -/
theorem relTable_val (le : V → V → Bool) (v : Fin n → Fin m → V) (i : Fin n) :
    (mkTable n (relEntryC le v (List.finRange m))).val i = Ordered.relevantO le v i (List.finRange m) := by
  simp [relEntryC, posC, Ordered.relevantO]

/-- The table of relevant goods costs `n (3m + 1)`: one value read and one oracle call per pair. -/
theorem relTable_cost (le : V → V → Bool) (v : Fin n → Fin m → V) :
    (mkTable n (relEntryC le v (List.finRange m))).cost ≤ n * (m * 3 + 1) :=
  mkTable_cost n (relEntryC le v (List.finRange m)) (m * 3) (fun i => by
    have := filterC_cost (posC le v i) 2 (List.finRange m) (fun _ _ => by simp [posC])
    simp only [relEntryC, List.length_finRange] at this ⊢
    omega)

/-! ## The peeling test and the search, from the relevant goods -/

/-- **The peeling test of agent `i`** from its relevant goods `rel i` (at most three) and the array `inG` of the
remaining goods: the relevant goods still present (one read each), the favorite (two value reads and one oracle
call each), and the value of the others (one read and one addition each), compared with the favorite's value (one
read and one oracle call). -/
def testC (le : V → V → Bool) (v : Fin n → Fin m → V) (rel : Fin n → List (Fin m)) (inG : Fin m → Bool)
    (i : Fin n) : Timed (Option (Option (Fin m))) := do
  let R ← rd rel i
  let R' ← filterC (fun g => rd inG g) R
  let fp ← favoriteC le (fun g => rd (v i) g) R'
  match fp with
  | none => pure (some none)
  | some p => do
    let rest ← eraseC p R'
    let s ← valueC v i rest
    let vp ← rd (v i) p
    tick 1
    pure (if le s vp then some (some p) else none)

theorem testC_val (le : V → V → Bool) (v : Fin n → Fin m → V) (rel : Fin n → List (Fin m)) (inG : Fin m → Bool)
    (i : Fin n) : (testC le v rel inG i).val = peelRelO le v i ((rel i).filter inG) := by
  simp only [testC, bind_val, rd_val, filterC_val, favoriteC_val]
  unfold peelRelO
  cases Ordered.favoriteO le (v i) ((rel i).filter inG) with
  | none => rfl
  | some p => simp <;> rfl

theorem testC_cost (le : V → V → Bool) (v : Fin n → Fin m → V) (rel : Fin n → List (Fin m)) (inG : Fin m → Bool)
    (i : Fin n) : (testC le v rel inG i).cost ≤ 3 + 8 * (rel i).length := by
  have hf := filterC_cost (fun g => rd inG g) 1 (rel i) (fun _ _ => by simp)
  have hl : ((filterC (fun g => rd inG g) (rel i)).val).length ≤ (rel i).length := by
    simp only [filterC_val, rd_val]; exact List.length_filter_le _ _
  have hfav := favoriteC_rd_cost le (v i) (filterC (fun g => rd inG g) (rel i)).val
  simp only [testC, bind_cost, rd_cost, rd_val]
  split
  · simp only [pure_cost]; omega
  · rename_i p _
    have he := eraseC_cost p (filterC (fun g => rd inG g) (rel i)).val
    have hel := List.length_erase_le (a := p) (l := (filterC (fun g => rd inG g) (rel i)).val)
    have hv := valueC_cost v i ((eraseC p (filterC (fun g => rd inG g) (rel i)).val).val)
    simp only [eraseC_val] at hv
    simp only [bind_cost, rd_cost, tick_cost, pure_cost, eraseC_val]
    omega

/-- **`findPeel` from the relevant goods**: the first agent whose test succeeds, with what it takes. -/
def findPeelC (le : V → V → Bool) (v : Fin n → Fin m → V) (rel : Fin n → List (Fin m)) (inG : Fin m → Bool)
    (agents : List (Fin n)) : Timed (Option (Fin n × Option (Fin m))) :=
  findSomeC (fun i => do
    let s ← testC le v rel inG i
    pure (s.map (fun s => (i, s)))) agents

/-- With a correct oracle, the search finds what `findPeel` finds on natural-number values `w` with the same
comparisons: the test of agent `i` is `peelRel w i` on its relevant remaining goods, which is `peelTest w goods i`
(`peelTest_eq_rel`). -/
theorem findPeelC_val (le : V → V → Bool) (v : Fin n → Fin m → V) {w : Fin n → Fin m → Nat}
    {rel : Fin n → List (Fin m)} {inG : Fin m → Bool} (agents : List (Fin n)) {goods : List (Fin m)}
    (hle : ∀ x y, le x y = true ↔ x ≤ y) (hA : Ordered.ListAgree v w)
    (hrel : ∀ i, rel i = Ordered.relevantO le v i (List.finRange m))
    (hinG : ∀ g, inG g = decide (g ∈ goods)) (hsub : goods.Sublist (List.finRange m)) :
    (findPeelC le v rel inG agents).val = findPeel w goods agents := by
  have hgd : goods.Nodup := (List.nodup_finRange m).sublist hsub
  have hR : ∀ i, peelRelO le v i ((rel i).filter inG) = peelTest w goods i := fun i => by
    have e : (rel i).filter inG = relevant w i goods := by
      rw [hrel i, Ordered.relevantO_eq hle hA, ← relevant_filter w i hsub]
      exact List.filter_congr fun g _ => hinG g
    rw [e, peelRelO_eq hle hA i (R := relevant w i goods) (hgd.sublist List.filter_sublist), ← peelTest_eq_rel]
  simp only [findPeelC, findSomeC_val, bind_val, testC_val, pure_val, hR, findPeel_eq_findSome]

theorem findPeelC_cost (le : V → V → Bool) (v : Fin n → Fin m → V) {rel : Fin n → List (Fin m)}
    (inG : Fin m → Bool) (agents : List (Fin n)) (h3 : ∀ i, (rel i).length ≤ 3) :
    (findPeelC le v rel inG agents).cost ≤ 28 * agents.length := by
  have := findSomeC_cost (fun i => do
    let s ← testC le v rel inG i
    pure (s.map (fun s => (i, s)))) 27 agents (fun i _ => by
      have := testC_cost le v rel inG i
      have := h3 i
      simp only [bind_cost, pure_cost]
      omega)
  simp only [findPeelC]
  omega

/-! ## The ranking -/

/-- Agent `i`'s three favorite goods `a ≻ b ≻ c` among `goods`, as `rankingOfO` computes them: three passes of
`favoriteO`, the good found erased after each of the first two. -/
def rankEntryC (le : V → V → Bool) (v : Fin n → Fin m → V) (goods : List (Fin m)) (g₀ : Fin m) (i : Fin n) :
    Timed (Fin m × Fin m × Fin m) := do
  let fa ← favoriteC le (fun g => rd (v i) g) goods
  let G1 ← eraseC (fa.getD g₀) goods
  let fb ← favoriteC le (fun g => rd (v i) g) G1
  let G2 ← eraseC (fb.getD g₀) G1
  let fc ← favoriteC le (fun g => rd (v i) g) G2
  pure (fa.getD g₀, fb.getD g₀, fc.getD g₀)

/-- **The ranking** (`EFX.Ordered.rankingOfO`): a table of every agent's three favorite goods. -/
def rankingC (le : V → V → Bool) (v : Fin n → Fin m → V) (goods : List (Fin m)) (g₀ : Fin m) :
    Timed (Ranking (Fin n) (Fin m)) := do
  let t ← mkTable n (rankEntryC le v goods g₀)
  pure ⟨fun i => (t i).1, fun i => (t i).2.1, fun i => (t i).2.2⟩

theorem rankingC_val (le : V → V → Bool) (v : Fin n → Fin m → V) (goods : List (Fin m)) (g₀ : Fin m) :
    (rankingC le v goods g₀).val = Ordered.rankingOfO le v goods g₀ := by
  simp [rankingC, rankEntryC, Ordered.rankingOfO]

theorem rankEntryC_cost (le : V → V → Bool) (v : Fin n → Fin m → V) (goods : List (Fin m)) (g₀ : Fin m)
    (i : Fin n) : (rankEntryC le v goods g₀ i).cost ≤ 11 * goods.length := by
  simp only [rankEntryC, bind_cost, pure_cost, eraseC_val]
  have h1 := favoriteC_rd_cost le (v i) goods
  generalize (favoriteC le (fun g => rd (v i) g) goods).val = fa
  have h2 := eraseC_cost (fa.getD g₀) goods
  have l1 := List.length_erase_le (a := fa.getD g₀) (l := goods)
  generalize goods.erase (fa.getD g₀) = G1 at l1
  have h3 := favoriteC_rd_cost le (v i) G1
  generalize (favoriteC le (fun g => rd (v i) g) G1).val = fb
  have h4 := eraseC_cost (fb.getD g₀) G1
  have l2 := List.length_erase_le (a := fb.getD g₀) (l := G1)
  have h5 := favoriteC_rd_cost le (v i) (G1.erase (fb.getD g₀))
  omega

theorem rankingC_cost (le : V → V → Bool) (v : Fin n → Fin m → V) (goods : List (Fin m)) (g₀ : Fin m)
    (hg : goods.length ≤ m) : (rankingC le v goods g₀).cost ≤ n * (11 * m + 1) := by
  have := mkTable_cost n (rankEntryC le v goods g₀) (11 * m) (fun i => by
    have := rankEntryC_cost le v goods g₀ i
    omega)
  simp only [rankingC, bind_cost, pure_cost]
  omega

/-! ## Peeling, then the core -/

/-- **The algorithm over lists, as a counted program** (`EFX.Ordered.runO`, `EFX.run`). While at least two agents
remain, find the first agent that can be peeled (`findPeelC`, from the relevant goods `rel` and the array `inG` of
the remaining goods); it leaves (`eraseC`) with nothing, or with its favorite remaining good `p`, which leaves the
goods (`eraseC`, and a write into `inG`) and is written into the allocation of the rest (`wr`, the value of
`EFX.extend`). One agent takes everything (a new array). If nobody can be peeled, the ranking (`rankingC`) and the
core (`EFX.coreC`). One unit per round for the test "at least two agents remain". -/
def peelC (le : V → V → Bool) (v : Fin n → Fin m → V) (rel : Fin n → List (Fin m)) (d : Fin n) :
    Nat → List (Fin n) → List (Fin m) → (Fin m → Bool) → Timed (Fin m → Fin n)
  | 0, _, _, _ => constT m d
  | fuel + 1, agents, goods, inG => do
    tick 1
    match agents with
    | [] => constT m d
    | [i] => constT m i
    | i :: j :: rest => do
      let f ← findPeelC le v rel inG (i :: j :: rest)
      match f with
      | some (k, none) => do
        let agents' ← eraseC k (i :: j :: rest)
        peelC le v rel d fuel agents' goods inG
      | some (k, some p) => do
        let agents' ← eraseC k (i :: j :: rest)
        let goods' ← eraseC p goods
        let inG' ← wr inG p false
        let X ← peelC le v rel d fuel agents' goods' inG'
        wr X p k
      | none =>
        match goods with
        | [] => constT m d
        | g₀ :: gs => do
          let R ← rankingC le v (g₀ :: gs) g₀
          coreC R (i :: j :: rest) (g₀ :: gs) d

/-- Erasing a good keeps the array of the remaining goods right. -/
theorem inG_erase {goods : List (Fin m)} {inG : Fin m → Bool} (hgd : goods.Nodup)
    (hinG : ∀ g, inG g = decide (g ∈ goods)) (p : Fin m) :
    ∀ g, (wr inG p false).val g = decide (g ∈ goods.erase p) := by
  intro g
  simp only [wr_val, hinG g]
  by_cases e : g = p
  · subst e; simp [List.Nodup.mem_erase_iff hgd]
  · simp [e, List.Nodup.mem_erase_iff hgd]

/-- **`peelC` computes `run` on natural-number values `w` with the same comparisons**, when the oracle is correct
and every agent values at most three goods (the core needs the ranking to be well formed, `EFX.core_case`). -/
theorem peelC_val (le : V → V → Bool) (v : Fin n → Fin m → V) {w : Fin n → Fin m → Nat}
    {rel : Fin n → List (Fin m)} (d : Fin n) (hle : ∀ x y, le x y = true ↔ x ≤ y) (hA : Ordered.ListAgree v w)
    (hrel : ∀ i, rel i = Ordered.relevantO le v i (List.finRange m))
    (h3 : ∀ i, (relevant w i (List.finRange m)).length ≤ 3) :
    ∀ (fuel : Nat) (agents : List (Fin n)) (goods : List (Fin m)) (inG : Fin m → Bool),
    (∀ g, inG g = decide (g ∈ goods)) → goods.Sublist (List.finRange m) → goods.Nodup → agents.Nodup →
    (peelC le v rel d fuel agents goods inG).val = run w d fuel agents goods
  | 0, _, _, _, _, _, _, _ => by simp [peelC, run]
  | fuel + 1, [], goods, inG, _, _, _, _ => by simp [peelC, run]
  | fuel + 1, [i], goods, inG, _, _, _, _ => by simp [peelC, run]
  | fuel + 1, i :: j :: rest, goods, inG, hinG, hsub, hgd, hag => by
    simp only [peelC, run, bind_val, findPeelC_val le v _ hle hA hrel hinG hsub]
    cases hfp : findPeel w goods (i :: j :: rest) with
    | some kP =>
      obtain ⟨k, P⟩ := kP
      cases P with
      | none =>
        simp only [bind_val, eraseC_val, addBundle, without]
        exact peelC_val le v d hle hA hrel h3 fuel _ goods inG hinG hsub hgd (hag.erase k)
      | some p =>
        simp only [bind_val, eraseC_val, addBundle, without]
        rw [peelC_val le v d hle hA hrel h3 fuel _ (goods.erase p) _ (inG_erase hgd hinG p)
          (List.erase_sublist.trans hsub) (hgd.erase p) (hag.erase k)]
        rfl
    | none =>
      cases goods with
      | nil => simp
      | cons g₀ gs =>
        simp only [bind_val, rankingC_val, Ordered.rankingOfO_eq hle hA]
        obtain ⟨hWF, -⟩ := core_case g₀ hgd (fun i' _ => Nat.le_trans (relevant_sublist w hsub) (h3 i'))
          (findPeel_none hfp)
        exact coreC_val d hWF hag hgd (List.cons_ne_nil _ _)

/-- A duplicate-free list of agents has at most `n` agents. -/
theorem length_le_of_nodup_fin {k : Nat} {l : List (Fin k)} (h : l.Nodup) : l.length ≤ k := by
  have := length_le_of_nodup_of_subset h (fun x _ => List.mem_finRange x)
  simpa using this

/-- The count of the core, with at most `n` agents. -/
theorem coreC_cost_le {R : Ranking (Fin n) (Fin m)} {agents : List (Fin n)} {goods : List (Fin m)}
    (d : Fin n) (hag : agents.Nodup) (hgd : goods.Nodup) :
    (coreC R agents goods d).cost ≤ coreK * (n + 1) * (n + m + 1) := by
  have h := coreC_cost (R := R) d hag hgd
  have hl := length_le_of_nodup_fin hag
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

/-- **Peeling costs `O(n + m)` per round**: each agent's test reads at most three relevant goods (`28` units with
the step of the search), plus the list updates; then the ranking and the core. The count holds for every oracle. -/
theorem peelC_cost (le : V → V → Bool) (v : Fin n → Fin m → V) {rel : Fin n → List (Fin m)} (d : Fin n)
    (h3 : ∀ i, (rel i).length ≤ 3) :
    ∀ (fuel : Nat) (agents : List (Fin n)) (goods : List (Fin m)) (inG : Fin m → Bool),
    goods.Sublist (List.finRange m) → goods.Nodup → agents.Nodup →
    (peelC le v rel d fuel agents goods inG).cost ≤
      fuel * (29 * n + m + 3) + (28 * n + m + 1 + n * (11 * m + 1) + coreK * (n + 1) * (n + m + 1))
  | 0, _, _, _, _, _, _ => by
    simp only [peelC]; have := constT_cost m d; omega
  | fuel + 1, agents, goods, inG, hsub, hgd, hag => by
    have ha := length_le_of_nodup_fin hag
    have hgl : goods.length ≤ m := by simpa using hsub.length_le
    rw [Nat.add_mul, Nat.one_mul]
    match agents, hag, ha with
    | [], _, _ => simp only [peelC, bind_cost, tick_cost]; have := constT_cost m d; omega
    | [i], _, _ => simp only [peelC, bind_cost, tick_cost]; have := constT_cost m i; omega
    | i :: j :: rest, hag, ha =>
      have hfc := findPeelC_cost le v inG (i :: j :: rest) h3
      simp only [peelC, bind_cost, tick_cost]
      cases hf : (findPeelC le v rel inG (i :: j :: rest)).val with
      | some kP =>
        obtain ⟨k, P⟩ := kP
        have he := eraseC_cost k (i :: j :: rest)
        cases P with
        | none =>
          have ih := peelC_cost le v d h3 fuel ((i :: j :: rest).erase k) goods inG hsub hgd (hag.erase k)
          simp only [bind_cost, eraseC_val]
          omega
        | some p =>
          have he2 := eraseC_cost p goods
          have ih := peelC_cost le v d h3 fuel ((i :: j :: rest).erase k) (goods.erase p) (wr inG p false).val
            (List.erase_sublist.trans hsub) (hgd.erase p) (hag.erase k)
          simp only [bind_cost, eraseC_val, wr_cost]
          omega
      | none =>
        cases goods with
        | nil => simp only; have := constT_cost m d; omega
        | cons g₀ gs =>
          have hr := rankingC_cost le v (g₀ :: gs) g₀ hgl
          have hc := coreC_cost_le (R := (rankingC le v (g₀ :: gs) g₀).val) d hag hgd
          simp only [bind_cost]
          omega

/-! ## Arithmetic of the final bound -/

/-- The terms of the count, added up. -/
theorem total_le (n m C a b c : Nat) (ha : a ≤ n * (m * 3 + 1)) (hb : b ≤ m)
    (hc : c ≤ n * (29 * n + m + 3) + (28 * n + m + 1 + n * (11 * m + 1) + C * (n + 1) * (n + m + 1))) :
    n + (m + (a + (b + c))) ≤ C * (n + 1) * (n + m + 1) + (29 * (n * n) + 15 * (n * m) + 34 * n + 3 * m + 1) := by
  grind

/-- `29 n² + 15 nm + 34 n + 3 m + 1 ≤ 30 (n + 1)(n + m + 1)`, with the core's term added on both sides. -/
theorem poly_le (n m C : Nat) :
    C * (n + 1) * (n + m + 1) + (29 * (n * n) + 15 * (n * m) + 34 * n + 3 * m + 1) ≤
      (C + 30) * (n + 1) * (n + m + 1) := by
  grind

end fin

end CostRun
end EFX

namespace EFX

/-! ## The algorithm, counted

Names of `EFX.CostRun` are written in full here, so that they cannot be confused with names of `namespace EFX`. -/

/-- **The algorithm on ordered values as a counted program**, on an instance with values in `V`, `n ≥ 1` agents and
the comparison oracle `le`: read the input (the lists of agents and goods, each agent's relevant goods among all
goods, an array marking every good as remaining), then peel and run the core (`EFX.CostRun.peelC`). -/
def algorithmOC {V : Type} [OrderedValue V] (le : V → V → Bool) (I : OInst V) (hn : 0 < I.n) : Timed I.Alloc := do
  let agents ← CostRun.finRangeC I.n
  let goods ← CostRun.finRangeC I.m
  let rel ← Timed.mkTable I.n (CostRun.relEntryC le I.v goods)
  let inG ← CostRun.constT I.m true
  CostRun.peelC le I.v rel ⟨0, hn⟩ I.n agents goods inG

/-- **The counted program computes the algorithm on natural-number values with the same comparisons**: if the oracle
is correct, `w` agrees with `v` on lists of goods and every agent positively values at most three goods for `w`,
then `(algorithmOC le I hn).val = algorithm ⟨I.n, I.m, w⟩ hn`. -/
theorem algorithmOC_val_of_agree {V : Type} [OrderedValue V] (le : V → V → Bool)
    (hle : ∀ x y, le x y = true ↔ x ≤ y) (I : OInst V) (hn : 0 < I.n) (w : Fin I.n → Fin I.m → Nat)
    (hA : Ordered.ListAgree I.v w) (h : ∀ i, numRelevant ⟨I.n, I.m, w⟩ i ≤ 3) :
    (algorithmOC le I hn).val = algorithm ⟨I.n, I.m, w⟩ hn := by
  simp only [algorithmOC, Timed.bind_val, CostRun.finRangeC_val, CostRun.constT_val, algorithm]
  exact CostRun.peelC_val le I.v ⟨0, hn⟩ hle hA (CostRun.relTable_val le I.v)
    (fun i => numRelevant_eq ⟨I.n, I.m, w⟩ i ▸ h i) I.n _ _ _ (fun g => by simp) (List.Sublist.refl _)
    (List.nodup_finRange _) (List.nodup_finRange _)

/-- **The count of the counted program**, term by term, for every oracle under which every agent has at most three
relevant goods: the core's `coreK (n + 1)(n + m + 1)`, and at most `29 n² + 15 nm + 34 n + 3 m + 1` for reading the
input, peeling and the ranking. -/
theorem algorithmOC_cost_poly {V : Type} [OrderedValue V] (le : V → V → Bool) (I : OInst V) (hn : 0 < I.n)
    (h : ∀ i, (Ordered.relevantO le I.v i (List.finRange I.m)).length ≤ 3) :
    (algorithmOC le I hn).cost ≤
      coreK * (I.n + 1) * (I.n + I.m + 1) + (29 * (I.n * I.n) + 15 * (I.n * I.m) + 34 * I.n + 3 * I.m + 1) := by
  have hp := CostRun.peelC_cost le I.v ⟨0, hn⟩ (rel := (Timed.mkTable I.n
      (CostRun.relEntryC le I.v (List.finRange I.m))).val) (fun i => CostRun.relTable_val le I.v i ▸ h i) I.n
    (List.finRange I.n) (List.finRange I.m) (CostRun.constT I.m true).val
    (List.Sublist.refl _) (List.nodup_finRange _) (List.nodup_finRange _)
  simp only [algorithmOC, Timed.bind_cost, CostRun.finRangeC_cost, CostRun.finRangeC_val]
  exact CostRun.total_le _ _ _ _ _ _ (CostRun.relTable_cost le I.v) (CostRun.constT_cost I.m true) hp

/-! ### Natural-number values: the instance `V = Nat`, `le = Nat.ble` -/

/-- **The algorithm as a counted program** on natural-number values: `algorithmOC` with the oracle `Nat.ble`. -/
def algorithmC (I : Inst) (hn : 0 < I.n) : Timed I.Alloc :=
  algorithmOC Nat.ble ⟨I.n, I.m, I.v⟩ hn

/-- **The counted program computes the algorithm**: `(algorithmC I hn).val = algorithm I hn` when every agent
positively values at most three goods (the hypothesis of Theorem 1, which the core needs). -/
theorem algorithmC_val (I : Inst) (hn : 0 < I.n) (h : ∀ i, numRelevant I i ≤ 3) :
    (algorithmC I hn).val = algorithm I hn :=
  algorithmOC_val_of_agree Nat.ble Ordered.nat_ble_correct ⟨I.n, I.m, I.v⟩ hn I.v (Ordered.listAgree_nat I.v) h

/-- **The count of the algorithm**, term by term: the core's `coreK (n + 1)(n + m + 1)`, and at most
`29 n² + 15 nm + 34 n + 3 m + 1` for reading the input, peeling and the ranking. -/
theorem algorithmC_cost_poly (I : Inst) (hn : 0 < I.n) (h : ∀ i, numRelevant I i ≤ 3) :
    (algorithmC I hn).cost ≤
      coreK * (I.n + 1) * (I.n + I.m + 1) + (29 * (I.n * I.n) + 15 * (I.n * I.m) + 34 * I.n + 3 * I.m + 1) :=
  algorithmOC_cost_poly Nat.ble ⟨I.n, I.m, I.v⟩ hn (fun i => Nat.le_trans (Nat.le_of_eq
    (by rw [Ordered.relevantO_eq Ordered.nat_ble_correct (Ordered.listAgree_nat I.v), ← numRelevant_eq])) (h i))

/-- **Running time** (Theorem 1's `O(n(n + m))`): on every instance with `n ≥ 1` agents and `m` goods in which every
agent positively values at most three goods, the counted algorithm performs at most `(coreK + 30)(n + 1)(n + m + 1)`
operations, reading the input included. -/
theorem algorithmC_cost (I : Inst) (hn : 0 < I.n) (h : ∀ i, numRelevant I i ≤ 3) :
    (algorithmC I hn).cost ≤ (coreK + 30) * (I.n + 1) * (I.n + I.m + 1) :=
  Nat.le_trans (algorithmC_cost_poly I hn h) (CostRun.poly_le _ _ _)

/-- **The running time of Theorem 1.** On every instance with `n ≥ 1` agents in which every agent positively values
at most three goods, the counted program `algorithmC` returns the algorithm's allocation (`algorithmC_val`) after
at most `1130 (n + 1)(n + m + 1)` counted operations, `O(n(n + m))`. -/
theorem running_time (I : Inst) (hn : 0 < I.n) (h : ∀ i, numRelevant I i ≤ 3) :
    (algorithmC I hn).val = algorithm I hn ∧ (algorithmC I hn).cost ≤ 1130 * (I.n + 1) * (I.n + I.m + 1) :=
  ⟨algorithmC_val I hn h, by have := algorithmC_cost I hn h; simp only [coreK] at this; omega⟩

/-! ### Ordered values -/

/-- **The counted program computes the algorithm on ordered values**: with a correct oracle, nonnegative values and
at most three relevant goods per agent, `(algorithmOC le I hn).val = algorithmO le I hn`. Both are the algorithm on
the natural-number values of `EFX.nat_values_exist` (`algorithmOC_val_of_agree`, `EFX.algorithmO_eq`). -/
theorem algorithmOC_val {V : Type} [OrderedValue V] (le : V → V → Bool) (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (I : OInst V) (hn : 0 < I.n) (hv : ∀ i g, 0 ≤ I.v i g) (h : ∀ i, I.numRelevant i ≤ 3) :
    (algorithmOC le I hn).val = algorithmO le I hn := by
  obtain ⟨w, -, hw⟩ := nat_values_exist I hv h
  rw [algorithmO_eq le hle I hn w hw]
  exact algorithmOC_val_of_agree le hle I hn w (Ordered.listAgree_of_agree hw)
    (fun i => by rw [numRelevant_eq_of_agree I w hw i]; exact h i)

/-- **Running time on ordered values**: with a correct oracle and at most three relevant goods per agent, the counted
program performs at most `(coreK + 30)(n + 1)(n + m + 1)` operations (each oracle call, addition of values and read of
a value one unit), reading the input included. -/
theorem algorithmOC_cost {V : Type} [OrderedValue V] (le : V → V → Bool) (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (I : OInst V) (hn : 0 < I.n) (h : ∀ i, I.numRelevant i ≤ 3) :
    (algorithmOC le I hn).cost ≤ (coreK + 30) * (I.n + 1) * (I.n + I.m + 1) :=
  Nat.le_trans (algorithmOC_cost_poly le I hn (fun i => Ordered.relevantO_length hle I i ▸ h i))
    (CostRun.poly_le _ _ _)

/-- **The running time of Theorem 1 on ordered values.** On every instance with values in `V`, `n ≥ 1` agents,
nonnegative values and at most three relevant goods per agent, with a correct comparison oracle `le`, the counted
program `algorithmOC` returns the allocation of the algorithm run on the values (`algorithmO`) after at most
`1130 (n + 1)(n + m + 1)` counted operations, `O(n(n + m))`: each oracle call, each addition of values and each read
of a value `v i g` is one unit, as the natural-number version charges comparisons, additions and reads. -/
theorem running_time_ordered {V : Type} [OrderedValue V] (le : V → V → Bool) (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (I : OInst V) (hn : 0 < I.n) (hv : ∀ i g, 0 ≤ I.v i g) (h : ∀ i, I.numRelevant i ≤ 3) :
    (algorithmOC le I hn).val = algorithmO le I hn ∧
      (algorithmOC le I hn).cost ≤ 1130 * (I.n + 1) * (I.n + I.m + 1) :=
  ⟨algorithmOC_val le hle I hn hv h, by have := algorithmOC_cost le hle I hn h; simp only [coreK] at this; omega⟩

end EFX

/-! ## Axiom certificates (audited by `check.sh`) -/

#print axioms EFX.CostRun.peelTest_eq_rel
#print axioms EFX.CostRun.peelRelO_eq
#print axioms EFX.CostRun.findPeelC_val
#print axioms EFX.CostRun.findPeelC_cost
#print axioms EFX.CostRun.peelC_val
#print axioms EFX.CostRun.peelC_cost
#print axioms EFX.algorithmOC_val_of_agree
#print axioms EFX.algorithmOC_cost_poly
#print axioms EFX.algorithmC_val
#print axioms EFX.algorithmC_cost_poly
#print axioms EFX.algorithmC_cost
#print axioms EFX.running_time
#print axioms EFX.algorithmOC_val
#print axioms EFX.algorithmOC_cost
#print axioms EFX.running_time_ordered
