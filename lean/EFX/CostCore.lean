import EFX.Algorithm
import EFX.Timed

/-!
# Running time, part 1: the core in `O((|agents| + 1)(n + m + 1))` counted operations

`coreC` is the core of the algorithm (`EFX.core`, Section 6 of `paper/k3-short/main.tex`: the draft, the loop, the
completion) as a counted program in the cost monad `EFX.Timed`, on instances whose agents and goods are `Fin n` and
`Fin m`. `coreC_val` proves that it computes `EFX.core`, and `coreC_cost` bounds its count by
`coreK (|agents| + 1)(n + m + 1)`: the paper's running-time paragraph, "each iteration takes `O(n + m)` time, and
with at most `4n + 1` iterations the total is `O(n(n + m))`".

**Units.** One unit per list cell visited (a step of a loop or of a walk), per comparison of two agents, goods or
numbers, per addition, per read of a table or of an input value (`rd`; the rankings `R.a`, `R.b`, `R.c` and the ranks
of a state are arrays), and per array write (`wr`). An array is represented by its read function `Fin k → β`; a new
array of `k` entries costs `k` (`constT`; `mkTable` adds the cost of its entries). Building a pair, an `Option` or a
list cell, pattern matching and Boolean connectives are free, and straight-line code is charged by `tick`. These are
the units of the earlier counted programs of the project. Every array is used single-threaded: an entry is
overwritten only when the old version is never read again, and the ranks of a new state go into a new table; so a
RAM implementation updates the arrays in place. (`rd` is reducible, so that `simp` sees through a value read inside
a decidable proposition, whose instance mentions the read.)

**The tables of a state `r`** (`frameC`, `O(n + m)`, specified by `FrameOK`): `hold`, the first listed agent holding
each good (its holder, as holdings are disjoint), and `fe`, the first listed agent that prefers each good; a holding
has at most two goods and an agent prefers at most three, so both are first-wins scatters over the agents
(`scatterC`). From them, in `O(1)` each: the pool test (`inPoolC`: a good of the instance with no holder),
`firstEnvier j` (`feC`: `fe` at `j`'s single good), the source test (`isSrcC`), the label of a pair edge
(`pairLabelC`), and the test of (NC) (`ncTestC`). The membership arrays `inA`, `inG` of the agents and of the goods
are built once.

**One step** (`stepC`):
1. (NC) for each agent. If it fails at `x`, Lemma 4 (`augC`): the walk along first envy edges with an array of the
   visited agents (`walkC`), then the shift along the path (`shiftC`: the successor of each agent of the path by
   `assocC`, and a new rank table) or the rotation of the envy cycle (`cycTabsC`: membership and `cnext` tables;
   `rotateC`: a new rank table).
2. Otherwise the pair edges: under disjoint holdings an agent `x` has at most one outgoing pair edge, into the holder
   of `b x` or of `c x` (`peC`, `pe_spec`), so one pass over the agents puts the pair edges into buckets by head
   (`bucketC`). The sources, and `|H_o|` for all of them at once: the number of distinct labels in the bucket of `o`,
   by `nub` with a mark array over the goods, cleared after each source (`nubM`, `cntC`; `srcInfoC_ok` proves that it
   is `(labelsInto ...).length`). Then the test "can absorb" for each agent (`absorbC`).
3. Otherwise Theorem 3 (`improveC`): `chosen` from the buckets, with an array of the labels used so far (`chosenC`),
   its lookup table, the walk along `improvePred`, and the rotation with the labels `improveLabel`.
The buckets of distinct sources are disjoint (`sum_bucket_le`), so steps 2 and 3 cost `O(n)` besides new arrays.

**The loop, the draft, the completion.** `loopC` runs at most `fuel` steps. `draftC` is the draft with an array of
the goods taken. `completionC` runs once, in `O(n + m)`: the tables of the final state, `H_o` (`nubM`), the sources
other than `o`, the slot of each label of `H_o` (`assocC` on the `zip`), and a new table over the goods.

**Results.**
- `coreC_val`: `coreC` computes `core` (under the hypotheses of `EFX.core_correct`). The value lemmas of the parts:
  `frameC_ok`, `feC_val`, `isSrcC_val`, `inPoolC_val`, `pairLabelC_val`, `pe_spec`, `srcInfoC_ok`, `absorbC_val`,
  `chosenC_val`, `walkC_val`, `shiftC_val`, `rotateC_val`, `augC_val`, `improveC_val`, `stepC_val`, `loopC_val`,
  `draftC_val`, `completionC_val`. Every table reproduces the specification exactly on all agents and goods (a
  first-wins scatter is `List.find?`, `assocC` is `List.lookup`, `nubM` is `EFX.nub`). The one invariant used is that
  the holdings are disjoint (`IsPartial`), for the buckets of pair edges (`pe_spec`); it holds along the loop by
  `draft_valid` and `step_spec`.
- `coreC_cost`: at most `coreK (|agents| + 1)(n + m + 1)` with `coreK = 1100`, for all duplicate-free lists of
  agents and goods (`hWF` and `hne` are not needed). The parts: `stepC_cost` (one step costs at most
  `230 (n + m + 1)`, as `|agents| ≤ n`), `loopC_cost` (at most `4 |agents| + 1` steps), `draftC_cost`
  (`n + 15 |agents|`) and `completionC_cost` (`7m + 100 |agents|`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EFX
namespace CostCore

open Timed

/-! ## Arrays: reads, writes, new arrays -/

section arrays
variable {α β κ : Type}

/-- Read entry `a` of the array `f`: one unit. -/
abbrev rd (f : α → β) (a : α) : Timed β := ⟨f a, 1⟩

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

/-! ## Loops over lists -/

/-- Write `b` into the entries of `l`, in order: two units per element. -/
def setAllC [DecidableEq α] (b : β) : List α → (α → β) → Timed (α → β)
  | [], T => pure T
  | x :: l, T => do
    tick 1
    let T' ← wr T x b
    setAllC b l T'

theorem setAllC_val [DecidableEq α] (b : β) : ∀ (l : List α) (T : α → β),
    (setAllC b l T).val = fun y => if y ∈ l then b else T y
  | [], T => by simp [setAllC]
  | x :: l, T => by
    simp only [setAllC, bind_val, wr_val]
    rw [setAllC_val b l]
    funext y
    by_cases h1 : y ∈ l
    · simp [h1]
    · by_cases h2 : y = x
      · simp [h2]
      · simp [h1, h2]

theorem setAllC_cost [DecidableEq α] (b : β) : ∀ (l : List α) (T : α → β), (setAllC b l T).cost = 2 * l.length
  | [], T => by simp [setAllC]
  | x :: l, T => by
    simp only [setAllC, bind_cost, tick_cost, wr_cost, setAllC_cost b l, List.length_cons]
    omega

/-- `x` takes every key of `ks` that has no element yet (a step, a read and possibly a write per key). -/
def putC [DecidableEq κ] (x : α) : List κ → (κ → Option α) → Timed (κ → Option α)
  | [], T => pure T
  | k :: ks, T => do
    tick 1
    let t ← rd T k
    match t with
    | some _ => putC x ks T
    | none => do
      let T' ← wr T k (some x)
      putC x ks T'

theorem putC_val [DecidableEq κ] (x : α) : ∀ (ks : List κ) (T : κ → Option α),
    (putC x ks T).val = fun k => (T k).or (if k ∈ ks then some x else none)
  | [], T => by simp [putC]
  | k :: ks, T => by
    funext k'
    cases hT : T k with
    | some y =>
      simp only [putC, bind_val, hT]
      rw [putC_val x ks T]
      by_cases hk : k' = k
      · subst hk; simp [hT]
      · simp [hk]
    | none =>
      simp only [putC, bind_val, hT, wr_val]
      rw [putC_val x ks]
      by_cases hk : k' = k
      · subst hk; simp [hT]
      · simp [hk]

theorem putC_cost [DecidableEq κ] (x : α) :
    ∀ (ks : List κ) (T : κ → Option α), (putC x ks T).cost ≤ 3 * ks.length
  | [], T => by simp [putC]
  | k :: ks, T => by
    have h1 := putC_cost x ks T
    cases hT : T k with
    | some y =>
      simp only [putC, bind_cost, tick_cost, hT, List.length_cons]
      omega
    | none =>
      have h2 := putC_cost x ks (fun z => if z = k then some x else T z)
      simp only [putC, bind_cost, tick_cost, hT, wr_cost, wr_val, List.length_cons]
      omega

/-- **First-wins scatter.** Each element `x` of `l`, in order, takes the keys `keys x` that have no element yet:
afterwards a key holds the first element of `l` that lists it. -/
def scatterC [DecidableEq κ] (keys : α → Timed (List κ)) :
    List α → (κ → Option α) → Timed (κ → Option α)
  | [], T => pure T
  | x :: l, T => do
    tick 1
    let ks ← keys x
    let T' ← putC x ks T
    scatterC keys l T'

theorem scatterC_val [DecidableEq κ] (keys : α → Timed (List κ)) : ∀ (l : List α) (T : κ → Option α),
    (scatterC keys l T).val = fun k => (T k).or (l.find? (fun x => decide (k ∈ (keys x).val)))
  | [], T => by simp [scatterC]
  | x :: l, T => by
    simp only [scatterC, bind_val, putC_val]
    rw [scatterC_val keys l]
    funext k
    rw [Option.or_assoc, List.find?_cons]
    by_cases h : k ∈ (keys x).val <;> simp [h]

theorem scatterC_cost [DecidableEq κ] (keys : α → Timed (List κ)) (B : Nat) :
    ∀ (l : List α) (T : κ → Option α),
    (∀ x ∈ l, (keys x).cost + 3 * (keys x).val.length ≤ B) → (scatterC keys l T).cost ≤ l.length * (B + 1)
  | [], T, _ => by simp [scatterC]
  | x :: l, T, h => by
    have hx := h x (by simp)
    have ih := scatterC_cost keys B l ((putC x (keys x).val T).val) (fun y hy => h y (by simp [hy]))
    have hp := putC_cost x (keys x).val T
    simp only [scatterC, bind_cost, tick_cost, List.length_cons, Nat.succ_mul]
    omega

/-- **First-wins association.** Each pair `(k, v)` of `l`, in order, writes `v` into entry `k` if the entry is
empty: afterwards entry `k` holds `l.lookup k`. -/
def assocC [DecidableEq α] : List (α × β) → (α → Option β) → Timed (α → Option β)
  | [], T => pure T
  | p :: l, T => do
    tick 1
    let t ← rd T p.1
    match t with
    | some _ => assocC l T
    | none => do
      let T' ← wr T p.1 (some p.2)
      assocC l T'

theorem lookup_cons_eq [DecidableEq α] (k : α) (p : α × β) (l : List (α × β)) :
    (p :: l).lookup k = if k = p.1 then some p.2 else l.lookup k := by
  obtain ⟨a, b⟩ := p
  by_cases h : k = a
  · subst h; simp [List.lookup]
  · have : (k == a) = false := by simp [h]
    simp [List.lookup, this, h]

theorem assocC_val [DecidableEq α] : ∀ (l : List (α × β)) (T : α → Option β),
    (assocC l T).val = fun k => (T k).or (l.lookup k)
  | [], T => by funext k; simp [assocC, List.lookup]
  | p :: l, T => by
    funext k
    cases hT : T p.1 with
    | some y =>
      simp only [assocC, bind_val, hT]
      rw [assocC_val l T, lookup_cons_eq]
      by_cases hk : k = p.1
      · subst hk; simp [hT]
      · simp [hk]
    | none =>
      simp only [assocC, bind_val, hT, wr_val]
      rw [assocC_val l, lookup_cons_eq]
      by_cases hk : k = p.1
      · subst hk; simp [hT]
      · simp [hk]

theorem assocC_cost [DecidableEq α] :
    ∀ (l : List (α × β)) (T : α → Option β), (assocC l T).cost ≤ 3 * l.length
  | [], T => by simp [assocC]
  | p :: l, T => by
    have h1 := assocC_cost l T
    cases hT : T p.1 with
    | some y =>
      simp only [assocC, bind_cost, tick_cost, hT, List.length_cons]
      omega
    | none =>
      have h2 := assocC_cost l (fun z => if z = p.1 then some p.2 else T z)
      simp only [assocC, bind_cost, tick_cost, hT, wr_cost, wr_val, List.length_cons]
      omega

/-- `List.lookup` is the second component of `find?` on the first components. -/
theorem find?_fst_map_snd [DecidableEq α] (k : α) : ∀ l : List (α × β),
    (l.find? (fun p => decide (p.1 = k))).map Prod.snd = l.lookup k
  | [] => by simp [List.lookup]
  | p :: l => by
    rw [lookup_cons_eq, List.find?_cons]
    by_cases h : p.1 = k
    · simp [h]
    · have : ¬ k = p.1 := fun e => h e.symm
      simp [h, this, find?_fst_map_snd k l]

/-- `List.zip`: one unit per pair. -/
def zipC : List α → List β → Timed (List (α × β))
  | a :: as, b :: bs => do
    tick 1
    let t ← zipC as bs
    pure ((a, b) :: t)
  | _, _ => pure []

theorem zipC_val : ∀ (l : List α) (l' : List β), (zipC l l').val = l.zip l'
  | [], _ => by simp [zipC]
  | _ :: _, [] => by simp [zipC]
  | a :: as, b :: bs => by simp [zipC, zipC_val as bs]

theorem zipC_cost : ∀ (l : List α) (l' : List β), (zipC l l').cost ≤ l.length
  | [], _ => by simp [zipC]
  | _ :: _, [] => by simp [zipC]
  | a :: as, b :: bs => by
    have := zipC_cost as bs
    simp only [zipC, bind_cost, tick_cost, pure_cost, List.length_cons]
    omega

/-- `List.idxOf`: one unit per comparison and one per addition. -/
def idxOfC [DecidableEq α] (a : α) : List α → Timed Nat
  | [] => pure 0
  | x :: l => do
    tick 1
    if x = a then pure 0 else do
      let k ← idxOfC a l
      tick 1
      pure (k + 1)

theorem idxOfC_val [DecidableEq α] (a : α) : ∀ l : List α, (idxOfC a l).val = l.idxOf a
  | [] => by simp [idxOfC]
  | x :: l => by
    rw [List.idxOf_cons]
    by_cases h : x = a
    · simp [idxOfC, h]
    · simp [idxOfC, h, idxOfC_val a l]

theorem idxOfC_cost [DecidableEq α] (a : α) : ∀ l : List α, (idxOfC a l).cost ≤ 2 * l.length
  | [] => by simp [idxOfC]
  | x :: l => by
    have := idxOfC_cost a l
    simp only [idxOfC, bind_cost, tick_cost, List.length_cons]
    split
    · simp only [pure_cost]; omega
    · simp only [bind_cost, tick_cost, pure_cost]; omega

/-- `List.take`: one unit per element taken. -/
def takeC : Nat → List α → Timed (List α)
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | k + 1, x :: l => do
    tick 1
    let t ← takeC k l
    pure (x :: t)

theorem takeC_val : ∀ (k : Nat) (l : List α), (takeC k l).val = l.take k
  | 0, _ => by simp [takeC]
  | _ + 1, [] => by simp [takeC]
  | k + 1, x :: l => by simp [takeC, takeC_val k l]

theorem takeC_cost : ∀ (k : Nat) (l : List α), (takeC k l).cost ≤ l.length
  | 0, _ => by simp [takeC]
  | _ + 1, [] => by simp [takeC]
  | k + 1, x :: l => by
    have := takeC_cost k l
    simp only [takeC, bind_cost, tick_cost, pure_cost, List.length_cons]
    omega

/-- **`nub` with a mark array.** Walks the list from its end, as `EFX.nub`: an element is kept unless it is marked
(it occurs later), and is then marked. From an array without marks it returns `nub l` and the marks of the
elements of `l`. -/
def nubM [DecidableEq α] : List α → (α → Bool) → Timed (List α × (α → Bool))
  | [], M => pure ([], M)
  | g :: l, M => do
    tick 1
    let p ← nubM l M
    let seen ← rd p.2 g
    if seen then pure p else do
      let M' ← wr p.2 g true
      pure (g :: p.1, M')

theorem nubM_val [DecidableEq α] : ∀ (l : List α) (M : α → Bool), (∀ y, M y = false) →
    (nubM l M).val = (nub l, fun y => decide (y ∈ l))
  | [], M, hM => by
    simp only [nubM, pure_val, Prod.mk.injEq]
    exact ⟨by simp [nub], funext fun y => by simp [hM y]⟩
  | g :: l, M, hM => by
    have ih := nubM_val l M hM
    simp only [nubM, bind_val, ih]
    by_cases hg : g ∈ l
    · have hg' : g ∈ nub l := mem_nub.mpr hg
      simp only [hg, decide_true, ↓reduceIte, pure_val, Prod.mk.injEq]
      refine ⟨by simp [nub, hg'], funext fun y => ?_⟩
      by_cases hy : y = g
      · subst hy; simp [hg]
      · simp [hy]
    · have hg' : g ∉ nub l := fun h => hg (mem_nub.mp h)
      simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, bind_val, wr_val, pure_val,
        Prod.mk.injEq]
      refine ⟨by simp [nub, hg'], funext fun y => ?_⟩
      by_cases hy : y = g
      · subst hy; simp
      · simp [hy]

theorem nubM_cost [DecidableEq α] : ∀ (l : List α) (M : α → Bool), (nubM l M).cost ≤ 3 * l.length
  | [], M => by simp [nubM]
  | g :: l, M => by
    have ih := nubM_cost l M
    simp only [nubM, bind_cost, tick_cost, List.length_cons]
    split
    · simp only [pure_cost]; omega
    · simp only [bind_cost, wr_cost, pure_cost]; omega

/-- `List.filterMap`: one unit per element, plus the element's cost. -/
def filterMapC (f : α → Timed (Option β)) : List α → Timed (List β)
  | [] => pure []
  | x :: xs => do
    tick 1
    let y ← f x
    let ys ← filterMapC f xs
    pure (match y with
      | some b => b :: ys
      | none => ys)

theorem filterMapC_val (f : α → Timed (Option β)) : ∀ l : List α,
    (filterMapC f l).val = l.filterMap (fun x => (f x).val)
  | [] => rfl
  | x :: xs => by
    simp only [filterMapC, bind_val, pure_val, filterMapC_val f xs, List.filterMap_cons]
    cases (f x).val <;> rfl

theorem filterMapC_cost (f : α → Timed (Option β)) (B : Nat) : ∀ l : List α, (∀ x ∈ l, (f x).cost ≤ B) →
    (filterMapC f l).cost ≤ l.length * (B + 1)
  | [], _ => by simp [filterMapC]
  | x :: xs, h => by
    have := filterMapC_cost f B xs (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [filterMapC, bind_cost, tick_cost, pure_cost, List.length_cons, Nat.succ_mul]
    omega

theorem filterMapC_length (f : α → Timed (Option β)) :
    ∀ l : List α, (filterMapC f l).val.length ≤ l.length := by
  intro l
  rw [filterMapC_val]
  exact List.length_filterMap_le _ _

theorem nubM_length [DecidableEq α] : ∀ (l : List α) (M : α → Bool), (nubM l M).val.1.length ≤ l.length
  | [], M => by simp [nubM]
  | g :: l, M => by
    have ih := nubM_length l M
    simp only [nubM, bind_val, List.length_cons]
    split
    · simp only [pure_val]; omega
    · simp only [bind_val, pure_val, List.length_cons]; omega

end arrays

/-! ## Backward walks with a visited array -/

section walks
variable {α : Type} [DecidableEq α]

/-- **A backward walk** (`EFX.walk`) with an array `vis` marking the agents of the walk so far, so that the test
"has the agent been visited" is one read. When an agent repeats, the cycle is cut out of the walk by `idxOfC` and
`takeC` (once, at the end). -/
def walkC (pred : α → Timed (Option α)) : Nat → List α → (α → Bool) → Timed (Walk α)
  | 0, js, _ => pure (.path js)
  | _ + 1, [], _ => pure (.path [])
  | fuel + 1, j :: js, vis => do
    tick 1
    let p ← pred j
    match p with
    | none => pure (.path (j :: js))
    | some i => do
      let b ← rd vis i
      if b then do
        let k ← idxOfC i (j :: js)
        tick 1
        let C ← takeC (k + 1) (j :: js)
        pure (.cycle C)
      else do
        let vis' ← wr vis i true
        walkC pred fuel (i :: j :: js) vis'

theorem walkC_val (pred : α → Option α) (predC : α → Timed (Option α)) (hp : ∀ j, (predC j).val = pred j) :
    ∀ (fuel : Nat) (js : List α) (vis : α → Bool), (∀ y, vis y = decide (y ∈ js)) →
      (walkC predC fuel js vis).val = walk pred fuel js
  | 0, js, vis, _ => by simp [walkC, walk]
  | _ + 1, [], vis, _ => by simp [walkC, walk]
  | fuel + 1, j :: js, vis, hv => by
    simp only [walkC, walk, bind_val, hp j]
    cases pred j with
    | none => rfl
    | some i =>
      simp only [bind_val, hv i]
      by_cases hi : i ∈ j :: js
      · simp only [hi, decide_true, ↓reduceIte, bind_val, idxOfC_val, takeC_val, pure_val]
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, bind_val, wr_val]
        apply walkC_val pred predC hp fuel (i :: j :: js)
        intro y
        by_cases hy : y = i
        · subst hy; simp
        · simp [hy, hv y]

theorem walkC_cost (predC : α → Timed (Option α)) (B : Nat) (hB : ∀ j, (predC j).cost ≤ B) :
    ∀ (fuel : Nat) (js : List α) (vis : α → Bool),
      (walkC predC fuel js vis).cost ≤ fuel * (B + 3) + 3 * (js.length + fuel)
  | 0, js, vis => by simp [walkC]
  | _ + 1, [], vis => by simp [walkC]
  | fuel + 1, j :: js, vis => by
    have hj := hB j
    simp only [walkC, bind_cost, tick_cost]
    split
    · simp only [pure_cost, List.length_cons, Nat.succ_mul]; omega
    · simp only [bind_cost]
      split
      · rename_i i _ _
        have h1 := idxOfC_cost i (j :: js)
        have h2 := takeC_cost ((idxOfC i (j :: js)).val + 1) (j :: js)
        simp only [bind_cost, tick_cost, pure_cost, List.length_cons, Nat.succ_mul] at h1 h2 ⊢
        omega
      · rename_i i _ _
        have ih := walkC_cost predC B hB fuel (i :: j :: js) (wr vis i true).val
        simp only [bind_cost, wr_cost, List.length_cons, Nat.succ_mul] at ih ⊢
        omega

/-- The length of the list a walk returns. -/
def walkLen : Walk α → Nat
  | .path js => js.length
  | .cycle C => C.length

/-- A walk returns at most `fuel` agents more than it started with. -/
theorem walkC_length (predC : α → Timed (Option α)) :
    ∀ (fuel : Nat) (js : List α) (vis : α → Bool), walkLen (walkC predC fuel js vis).val ≤ js.length + fuel
  | 0, js, vis => by simp [walkC, walkLen]
  | _ + 1, [], vis => by simp [walkC, walkLen]
  | fuel + 1, j :: js, vis => by
    simp only [walkC, bind_val]
    split
    · simp only [pure_val, walkLen, List.length_cons]; omega
    · simp only [bind_val]
      split
      · simp only [bind_val, pure_val, walkLen, takeC_val, List.length_take, List.length_cons]
        omega
      · rename_i i _ _
        simp only [bind_val]
        have := walkC_length predC fuel (i :: j :: js) (wr vis i true).val
        simp only [List.length_cons] at this ⊢
        omega

end walks

/-! ## Agents' goods and ranks -/

section ranking
variable {n m : Nat} (R : Ranking (Fin n) (Fin m))

/-- The ranking that gives every agent the goods `a, b, c`: the spec's functions of one agent, applied to the
values read from the arrays. -/
def mk3 (a b c : Fin m) : Ranking (Fin n) (Fin m) := ⟨fun _ => a, fun _ => b, fun _ => c⟩

theorem single_mk3 (i : Fin n) (k : Nat) : (mk3 (R.a i) (R.b i) (R.c i)).single i k = R.single i k := by
  rcases k with _ | _ | _ | _ | k <;> rfl

theorem holding_mk3 (i : Fin n) (k : Nat) : (mk3 (R.a i) (R.b i) (R.c i)).holding i k = R.holding i k := by
  rcases k with _ | _ | _ | _ | _ | k <;> rfl

theorem rankOf_mk3 (i : Fin n) (g : Fin m) : (mk3 (R.a i) (R.b i) (R.c i)).rankOf i g = R.rankOf i g := rfl

/-- `R.single j (r j)`: four reads, and three comparisons of the rank. -/
def singleC (r : Fin n → Nat) (j : Fin n) : Timed (Option (Fin m)) := do
  let k ← rd r j
  let a ← rd R.a j
  let b ← rd R.b j
  let c ← rd R.c j
  tick 3
  pure ((mk3 a b c : Ranking (Fin n) (Fin m)).single j k)

@[simp] theorem singleC_val (r : Fin n → Nat) (j : Fin n) : (singleC R r j).val = R.single j (r j) := by
  simp [singleC, single_mk3]

@[simp] theorem singleC_cost (r : Fin n → Nat) (j : Fin n) : (singleC R r j).cost = 7 := by
  simp [singleC]

/-- `R.holding i (r i)`: four reads, and four comparisons of the rank. -/
def holdingC (r : Fin n → Nat) (i : Fin n) : Timed (List (Fin m)) := do
  let k ← rd r i
  let a ← rd R.a i
  let b ← rd R.b i
  let c ← rd R.c i
  tick 4
  pure ((mk3 a b c : Ranking (Fin n) (Fin m)).holding i k)

@[simp] theorem holdingC_val (r : Fin n → Nat) (i : Fin n) : (holdingC R r i).val = R.holding i (r i) := by
  simp [holdingC, holding_mk3]

@[simp] theorem holdingC_cost (r : Fin n → Nat) (i : Fin n) : (holdingC R r i).cost = 8 := by
  simp [holdingC]

theorem length_holding (i : Fin n) (k : Nat) : (R.holding i k).length ≤ 2 := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [Ranking.holding]

/-- `R.rankOf i g`: three reads and three comparisons. -/
def rankOfC (i : Fin n) (g : Fin m) : Timed Nat := do
  let a ← rd R.a i
  let b ← rd R.b i
  let c ← rd R.c i
  tick 3
  pure ((mk3 a b c : Ranking (Fin n) (Fin m)).rankOf i g)

@[simp] theorem rankOfC_val (i : Fin n) (g : Fin m) : (rankOfC R i g).val = R.rankOf i g := by
  simp [rankOfC, rankOf_mk3]

@[simp] theorem rankOfC_cost (i : Fin n) (g : Fin m) : (rankOfC R i g).cost = 6 := by
  simp [rankOfC]

/-- The goods that agent `i` prefers (at most three): four reads, and thirteen comparisons (`k = 4`, the three
ranks, and `k` against each). -/
def prefKeysC (r : Fin n → Nat) (i : Fin n) : Timed (List (Fin m)) := do
  let k ← rd r i
  let a ← rd R.a i
  let b ← rd R.b i
  let c ← rd R.c i
  tick 13
  pure (if k = 4 then [] else
    [a, b, c].filter (fun g => decide (k < (mk3 a b c : Ranking (Fin n) (Fin m)).rankOf i g)))

theorem rankOf_pos (i : Fin n) (g : Fin m) (h : 0 < R.rankOf i g) : g = R.a i ∨ g = R.b i ∨ g = R.c i := by
  unfold Ranking.rankOf at h
  by_cases ha : g = R.a i
  · exact Or.inl ha
  · by_cases hb : g = R.b i
    · exact Or.inr (Or.inl hb)
    · by_cases hc : g = R.c i
      · exact Or.inr (Or.inr hc)
      · simp [ha, hb, hc] at h

theorem mem_prefKeysC (r : Fin n → Nat) (i : Fin n) (g : Fin m) :
    g ∈ (prefKeysC R r i).val ↔ Prefers R r i g := by
  simp only [prefKeysC, bind_val, pure_val, rankOf_mk3, Prefers]
  by_cases h4 : r i = 4
  · simp [h4]
  · simp only [h4, ↓reduceIte, List.mem_filter, ne_eq, not_false_eq_true, true_and]
    constructor
    · exact fun h => of_decide_eq_true h.2
    · intro h
      refine ⟨?_, decide_eq_true h⟩
      rcases rankOf_pos R i g (by omega) with e | e | e <;> simp [e]

theorem prefKeysC_cost (r : Fin n → Nat) (i : Fin n) :
    (prefKeysC R r i).cost + 3 * (prefKeysC R r i).val.length ≤ 26 := by
  have : (prefKeysC R r i).val.length ≤ 3 := by
    simp only [prefKeysC, bind_val, pure_val]
    by_cases h4 : r i = 4
    · simp [h4]
    · simp only [h4, ↓reduceIte]
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hc : (prefKeysC R r i).cost = 17 := by simp [prefKeysC]
  omega

end ranking

/-! ## The tables of a state -/

/-- The tables of a state `r`, built in `O(n + m)`: the holder of each good, and for each good the first listed agent
that prefers it. -/
structure Frame (n m : Nat) where
  hold : Fin m → Option (Fin n)
  fe : Fin m → Option (Fin n)

section frame
variable {n m : Nat} (R : Ranking (Fin n) (Fin m))

/-- The tables are those of the state `r`. -/
def FrameOK (agents : List (Fin n)) (r : Fin n → Nat) (F : Frame n m) : Prop :=
  (∀ g, F.hold g = agents.find? (fun i => decide (g ∈ R.holding i (r i)))) ∧
    ∀ g, F.fe g = agents.find? (fun i => decide (Prefers R r i g))

/-- **The tables of a state**: two new arrays over the goods, filled by one pass over the agents each (a holding
has at most two goods, an agent prefers at most three). -/
def frameC (agents : List (Fin n)) (r : Fin n → Nat) : Timed (Frame n m) := do
  let H0 ← constT m none
  let hold ← scatterC (holdingC R r) agents H0
  let F0 ← constT m none
  let fe ← scatterC (prefKeysC R r) agents F0
  pure ⟨hold, fe⟩

/-- The first agent with an envy edge into `j`: the first agent that prefers `j`'s single good. -/
def feC (r : Fin n → Nat) (F : Frame n m) (j : Fin n) : Timed (Option (Fin n)) := do
  let s ← singleC R r j
  match s with
  | some g => rd F.fe g
  | none => pure none

/-- Is `o` a source: a listed agent outside `U` with no envy edge into it. -/
def isSrcC (inA : Fin n → Bool) (r : Fin n → Nat) (F : Frame n m) (o : Fin n) : Timed Bool := do
  let a ← rd inA o
  let k ← rd r o
  let f ← feC R r F o
  tick 2
  pure (a && decide (k ≠ 4) && f.isNone)

/-- Is `g` in the pool: a good of the instance that nobody holds. -/
def inPoolC (inG : Fin m → Bool) (F : Frame n m) (g : Fin m) : Timed Bool := do
  let a ← rd inG g
  let h ← rd F.hold g
  tick 1
  pure (a && h.isNone)

theorem frameC_ok (agents : List (Fin n)) (r : Fin n → Nat) : FrameOK R agents r (frameC R agents r).val := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · simp [frameC, scatterC_val]
  · simp only [frameC, bind_val, scatterC_val, constT_val, pure_val, Option.none_or]
    congr 1
    funext i
    exact decide_eq_decide.mpr (mem_prefKeysC R r i g)

theorem frameC_cost (agents : List (Fin n)) (r : Fin n → Nat) :
    (frameC R agents r).cost ≤ 2 * m + 42 * agents.length := by
  have h1 := constT_cost m (none : Option (Fin n))
  have h2 := scatterC_cost (holdingC R r) 14 agents (constT m none).val (fun x _ => by
    have := length_holding R x (r x)
    simp only [holdingC_cost, holdingC_val]
    omega)
  have h3 := scatterC_cost (prefKeysC R r) 26 agents (constT m none).val (fun x _ => prefKeysC_cost R r x)
  simp only [frameC, bind_cost, pure_cost]
  omega

theorem feC_cost (r : Fin n → Nat) (F : Frame n m) (j : Fin n) : (feC R r F j).cost ≤ 8 := by
  simp only [feC, bind_cost, singleC_cost]
  split <;> simp

theorem isSrcC_cost (inA : Fin n → Bool) (r : Fin n → Nat) (F : Frame n m) (o : Fin n) :
    (isSrcC R inA r F o).cost ≤ 12 := by
  have := feC_cost R r F o
  simp only [isSrcC, bind_cost, tick_cost, pure_cost]
  omega

@[simp] theorem inPoolC_cost (inG : Fin m → Bool) (F : Frame n m) (g : Fin m) : (inPoolC inG F g).cost = 3 := by
  simp [inPoolC]

variable {R}
variable {agents : List (Fin n)} {goods : List (Fin m)} {r : Fin n → Nat} {F : Frame n m}

/-- If the holdings are disjoint, the holder of a good is the agent that holds it. -/
theorem hold_eq_of_mem (hF : FrameOK R agents r F) (hP : IsPartial R agents r) {o : Fin n} {g : Fin m}
    (ho : o ∈ agents) (hg : g ∈ R.holding o (r o)) : F.hold g = some o := by
  rw [hF.1 g]
  cases h : agents.find? (fun i => decide (g ∈ R.holding i (r i))) with
  | none =>
    exact absurd (by simpa using hg) (List.find?_eq_none.mp h o ho)
  | some i =>
    have hi := List.mem_of_find?_eq_some h
    have hgi : g ∈ R.holding i (r i) := by simpa using List.find?_some h
    by_cases e : i = o
    · rw [e]
    · exact absurd hg (hP.2 i hi o ho e g hgi)

theorem hold_some (hF : FrameOK R agents r F) {o : Fin n} {g : Fin m} (h : F.hold g = some o) :
    o ∈ agents ∧ g ∈ R.holding o (r o) := by
  rw [hF.1 g] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem hold_none (hF : FrameOK R agents r F) {g : Fin m} :
    F.hold g = none ↔ ∀ i ∈ agents, g ∉ R.holding i (r i) := by
  rw [hF.1 g, List.find?_eq_none]
  simp

theorem feC_val (hF : FrameOK R agents r F) (j : Fin n) : (feC R r F j).val = firstEnvier R agents r j := by
  unfold firstEnvier
  simp only [feC, bind_val, singleC_val]
  cases hs : R.single j (r j) with
  | some g =>
    simp only [hF.2 g]
    congr 1
    funext i
    apply decide_eq_decide.mpr
    constructor
    · intro hp; exact ⟨g, hs, hp⟩
    · rintro ⟨g', hg', hp⟩
      rw [hs] at hg'
      cases hg'
      exact hp
  | none =>
    simp only [pure_val]
    symm
    apply List.find?_eq_none.mpr
    intro i _ he
    obtain ⟨g', hg', _⟩ := of_decide_eq_true he
    rw [hs] at hg'
    cases hg'

theorem isSrcC_val {inA : Fin n → Bool} (hA : ∀ i, inA i = decide (i ∈ agents)) (hF : FrameOK R agents r F)
    (o : Fin n) : (isSrcC R inA r F o).val = decide (IsSource R agents r o) := by
  simp only [isSrcC, bind_val, feC_val hF, pure_val, hA]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
  unfold IsSource firstEnvier
  rw [List.find?_eq_none]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun i hi he => h3 i hi (by simpa using he)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun i hi he => h3 i hi (by simpa using he)⟩

theorem inPoolC_val {inG : Fin m → Bool} (hG : ∀ g, inG g = decide (g ∈ goods)) (hF : FrameOK R agents r F)
    (g : Fin m) : (inPoolC inG F g).val = decide (g ∈ pool R agents goods r) := by
  simp only [inPoolC, bind_val, pure_val, hG]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, hold_none hF, mem_pool]

end frame

/-! ## Pair edges -/

section pairs
variable {n m : Nat} (R : Ranking (Fin n) (Fin m))

/-- The label of the pair edge `x → o` (`EFX.pairLabel`): `O(1)` reads. -/
def pairLabelC (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m) (x o : Fin n) :
    Timed (Option (Fin m)) := do
  let ax ← rd inA x
  let so ← isSrcC R inA r F o
  let kx ← rd r x
  let y? ← singleC R r o
  let bx ← rd R.b x
  let cx ← rd R.c x
  let pc ← inPoolC inG F cx
  let pb ← inPoolC inG F bx
  tick 4
  pure (if ax = true ∧ so = true ∧ kx = 3 then
      match y? with
      | some y => if bx = y ∧ pc = true then some cx else if cx = y ∧ pb = true then some bx else none
      | none => none
    else none)

/-- The pair edge from `x` into the agent `o?` (if any), with its label. -/
def edgeToC (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m) (x : Fin n) :
    Option (Fin n) → Timed (Option (Fin n × Fin m))
  | some o => do
    let l ← pairLabelC R inA inG r F x o
    pure (l.map (fun h => (o, h)))
  | none => pure none

/-- **The pair edge out of `x`**, if any: its head is the holder of `b x` or of `c x` (`pe_spec`). -/
def peC (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m) (x : Fin n) :
    Timed (Option (Fin n × Fin m)) := do
  let bx ← rd R.b x
  let cx ← rd R.c x
  let ob ← rd F.hold bx
  let oc ← rd F.hold cx
  let e1 ← edgeToC R inA inG r F x ob
  let e2 ← edgeToC R inA inG r F x oc
  pure (e1.or e2)

/-- The test of (NC) for `x`: `x` holds its top good and `b x`, `c x` are in the pool. -/
def ncTestC (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m) (x : Fin n) : Timed Bool := do
  let k ← rd r x
  let bx ← rd R.b x
  let cx ← rd R.c x
  let pb ← inPoolC inG F bx
  let pc ← inPoolC inG F cx
  tick 2
  pure (decide (k = 3) && pb && pc)

/-- The pair edge from `x` into `o?`, in terms of the specification. -/
def edgeTo (agents : List (Fin n)) (goods : List (Fin m)) (r : Fin n → Nat) (x : Fin n) :
    Option (Fin n) → Option (Fin n × Fin m)
  | some o => (pairLabel R agents goods r x o).map (fun h => (o, h))
  | none => none

theorem pairLabelC_cost (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m)
    (x o : Fin n) : (pairLabelC R inA inG r F x o).cost ≤ 33 := by
  have := isSrcC_cost R inA r F o
  simp only [pairLabelC, bind_cost, singleC_cost, inPoolC_cost, tick_cost, pure_cost]
  omega

theorem edgeToC_cost (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m) (x : Fin n) :
    ∀ o? : Option (Fin n), (edgeToC R inA inG r F x o?).cost ≤ 33
  | some o => by
    have := pairLabelC_cost R inA inG r F x o
    simp only [edgeToC, bind_cost, pure_cost]
    omega
  | none => by simp [edgeToC]

theorem peC_cost (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m) (x : Fin n) :
    (peC R inA inG r F x).cost ≤ 70 := by
  have h1 := edgeToC_cost R inA inG r F x (F.hold (R.b x))
  have h2 := edgeToC_cost R inA inG r F x (F.hold (R.c x))
  simp only [peC, bind_cost, pure_cost]
  omega

@[simp] theorem ncTestC_cost (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m) (x : Fin n) :
    (ncTestC R inG r F x).cost = 11 := by
  simp [ncTestC]

variable {R}
variable {agents : List (Fin n)} {goods : List (Fin m)} {r : Fin n → Nat} {F : Frame n m}
  {inA : Fin n → Bool} {inG : Fin m → Bool}

theorem pairLabelC_val (hA : ∀ i, inA i = decide (i ∈ agents)) (hG : ∀ g, inG g = decide (g ∈ goods))
    (hF : FrameOK R agents r F) (x o : Fin n) :
    (pairLabelC R inA inG r F x o).val = pairLabel R agents goods r x o := by
  simp only [pairLabelC, bind_val, isSrcC_val hA hF, singleC_val, inPoolC_val hG hF, pure_val, hA,
    decide_eq_true_eq]
  unfold pairLabel
  by_cases hc : x ∈ agents ∧ IsSource R agents r o ∧ r x = 3
  · rw [ite_eq_left hc, ite_eq_left hc]
    cases R.single o (r o) with
    | none => rfl
    | some y => dsimp only
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem edgeToC_val (hA : ∀ i, inA i = decide (i ∈ agents)) (hG : ∀ g, inG g = decide (g ∈ goods))
    (hF : FrameOK R agents r F) (x : Fin n) :
    ∀ o? : Option (Fin n), (edgeToC R inA inG r F x o?).val = edgeTo R agents goods r x o?
  | some o => by simp [edgeToC, edgeTo, pairLabelC_val hA hG hF]
  | none => rfl

theorem peC_val (hA : ∀ i, inA i = decide (i ∈ agents)) (hG : ∀ g, inG g = decide (g ∈ goods))
    (hF : FrameOK R agents r F) (x : Fin n) :
    (peC R inA inG r F x).val =
      (edgeTo R agents goods r x (F.hold (R.b x))).or (edgeTo R agents goods r x (F.hold (R.c x))) := by
  simp [peC, edgeToC_val hA hG hF]

theorem ncTestC_val (hG : ∀ g, inG g = decide (g ∈ goods)) (hF : FrameOK R agents r F) (x : Fin n) :
    (ncTestC R inG r F x).val =
      decide (r x = 3 ∧ R.b x ∈ pool R agents goods r ∧ R.c x ∈ pool R agents goods r) := by
  simp only [ncTestC, bind_val, inPoolC_val hG hF, pure_val]
  apply Bool.eq_iff_iff.mpr
  simp [and_assoc]

theorem edgeTo_some {x : Fin n} {o? : Option (Fin n)} {o : Fin n} {h : Fin m}
    (he : edgeTo R agents goods r x o? = some (o, h)) : pairLabel R agents goods r x o = some h := by
  cases o? with
  | none => cases he
  | some o' =>
    simp only [edgeTo, Option.map_eq_some_iff, Prod.mk.injEq] at he
    obtain ⟨h', hl, rfl, rfl⟩ := he
    exact hl

/-- A pool good is held by nobody. -/
theorem not_held_of_pool {g : Fin m} (hg : g ∈ pool R agents goods r) {i : Fin n} (hi : i ∈ agents)
    (h : g ∈ R.holding i (r i)) : False :=
  (mem_pool.mp hg).2 i hi h

/-- If the holdings are disjoint (`IsPartial`), `x` has at most one outgoing pair edge. -/
theorem pairLabel_unique (hP : IsPartial R agents r) {x o o' : Fin n} {h h' : Fin m}
    (h1 : pairLabel R agents goods r x o = some h) (h2 : pairLabel R agents goods r x o' = some h') : o = o' := by
  obtain ⟨_, ho, _, hh, y, hy, hxy⟩ := pairLabel_eq_some.mp h1
  obtain ⟨_, ho', _, hh', y', hy', hxy'⟩ := pairLabel_eq_some.mp h2
  have hyo : y ∈ R.holding o (r o) := by simp [mem_holding_of_single hy]
  have hyo' : y' ∈ R.holding o' (r o') := by simp [mem_holding_of_single hy']
  apply Classical.byContradiction
  intro hne
  rcases hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hxy' with ⟨e1', e2'⟩ | ⟨e1', e2'⟩
  · exact hP.2 o ho.1 o' ho'.1 hne y hyo (e1 ▸ e1' ▸ hyo')
  · exact not_held_of_pool hh' ho.1 (e1' ▸ e1 ▸ hyo)
  · exact not_held_of_pool hh ho'.1 (e1 ▸ e1' ▸ hyo')
  · exact hP.2 o ho.1 o' ho'.1 hne y hyo (e2 ▸ e2' ▸ hyo')

/-- If the holdings are disjoint (`IsPartial`), the head of a pair edge out of `x` holds `b x` or `c x`. -/
theorem pairLabel_head (hF : FrameOK R agents r F) (hP : IsPartial R agents r) {x o : Fin n} {h : Fin m}
    (h1 : pairLabel R agents goods r x o = some h) : F.hold (R.b x) = some o ∨ F.hold (R.c x) = some o := by
  obtain ⟨_, ho, _, _, y, hy, hxy⟩ := pairLabel_eq_some.mp h1
  have hyo : y ∈ R.holding o (r o) := by simp [mem_holding_of_single hy]
  rcases hxy with ⟨e1, _⟩ | ⟨_, e2⟩
  · exact Or.inl (hold_eq_of_mem hF hP ho.1 (e1 ▸ hyo))
  · exact Or.inr (hold_eq_of_mem hF hP ho.1 (e2 ▸ hyo))

/-- **The pair edges out of `x`** (the paper's "each agent has at most one outgoing pair edge"): if the holdings
are disjoint (`IsPartial`), the label of `x → o` is the label of the pair edge found by `peC`, if its head is `o`. -/
theorem pe_spec (hF : FrameOK R agents r F) (hP : IsPartial R agents r) (x o : Fin n) :
    pairLabel R agents goods r x o =
      ((edgeTo R agents goods r x (F.hold (R.b x))).or (edgeTo R agents goods r x (F.hold (R.c x)))).bind
        (fun p => if p.1 = o then some p.2 else none) := by
  cases hpl : pairLabel R agents goods r x o with
  | some h =>
    have key : (edgeTo R agents goods r x (F.hold (R.b x))).or (edgeTo R agents goods r x (F.hold (R.c x))) =
        some (o, h) := by
      cases he1 : edgeTo R agents goods r x (F.hold (R.b x)) with
      | some p =>
        obtain ⟨o1, h1⟩ := p
        have hl := edgeTo_some he1
        have e := pairLabel_unique hP hl hpl
        subst e
        rw [hpl] at hl
        cases hl
        rfl
      | none =>
        rcases pairLabel_head hF hP hpl with hb | hc
        · rw [hb] at he1
          simp [edgeTo, hpl] at he1
        · rw [hc]
          simp [edgeTo, hpl]
    rw [key]
    simp
  | none =>
    cases hpe : (edgeTo R agents goods r x (F.hold (R.b x))).or (edgeTo R agents goods r x (F.hold (R.c x))) with
    | none => rfl
    | some p =>
      obtain ⟨o', h'⟩ := p
      have hl : pairLabel R agents goods r x o' = some h' := by
        cases he1 : edgeTo R agents goods r x (F.hold (R.b x)) with
        | some q =>
          rw [he1] at hpe
          simp only [Option.some_or, Option.some.injEq] at hpe
          subst hpe
          exact edgeTo_some he1
        | none =>
          rw [he1] at hpe
          simp only [Option.none_or] at hpe
          exact edgeTo_some hpe
      by_cases e : o' = o
      · subst e; rw [hpl] at hl; cases hl
      · simp [e]

end pairs

/-! ## Buckets, and counting distinct labels -/

section sums
variable {α κ γ : Type}

theorem sum_map_add' (f g : α → Nat) : ∀ l : List α,
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: l => by
    have := sum_map_add' f g l
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_ite_eq_zero [DecidableEq κ] (k : Option κ) : ∀ os : List κ, (∀ o ∈ os, k ≠ some o) →
    (os.map (fun o => if k = some o then 1 else 0)).sum = 0
  | [], _ => by simp
  | o :: os, h => by
    have ih := sum_ite_eq_zero k os (fun o' ho' => h o' (by simp [ho']))
    have ho := h o (by simp)
    simp only [List.map_cons, List.sum_cons, ho, ↓reduceIte, ih]

theorem sum_ite_le_one [DecidableEq κ] (k : Option κ) : ∀ os : List κ, os.Nodup →
    (os.map (fun o => if k = some o then 1 else 0)).sum ≤ 1
  | [], _ => by simp
  | o :: os, h => by
    obtain ⟨hno, hnd⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, List.sum_cons]
    by_cases hk : k = some o
    · have := sum_ite_eq_zero k os (fun o' ho' e => hno (by rw [hk] at e; cases e; exact ho'))
      rw [this, ite_eq_left hk]
      omega
    · have := sum_ite_le_one k os hnd
      simp only [hk, ↓reduceIte]
      omega

/-- The bucket of `o`: the elements `x` of `l` whose key `t x` has first component `o`, with the second one. -/
def bucket [DecidableEq κ] (t : α → Option (κ × γ)) (l : List α) (o : κ) : List (α × γ) :=
  l.filterMap (fun x => (t x).bind (fun q => if q.1 = o then some (x, q.2) else none))

/-- **The buckets of distinct keys are disjoint**: their sizes add up to at most the length of the list. -/
theorem sum_bucket_le [DecidableEq κ] (t : α → Option (κ × γ)) (os : List κ) (hos : os.Nodup) :
    ∀ l : List α, (os.map (fun o => (bucket t l o).length)).sum ≤ l.length
  | [] => by
    have := sum_ite_eq_zero (none : Option κ) os (fun _ _ e => by cases e)
    simpa [bucket] using this
  | x :: l => by
    have ih := sum_bucket_le t os hos l
    have e : ∀ o, (bucket t (x :: l) o).length =
        (if (t x).map Prod.fst = some o then 1 else 0) + (bucket t l o).length := by
      intro o
      simp only [bucket, List.filterMap_cons]
      cases t x with
      | none => simp
      | some q =>
        by_cases h : q.1 = o
        · simp [h]; omega
        · simp [h]
    have h1 := sum_ite_le_one ((t x).map Prod.fst) os hos
    rw [List.map_congr_left (fun o _ => e o), sum_map_add']
    simp only [List.length_cons]
    omega

end sums

theorem length_nub {α : Type} [DecidableEq α] : ∀ l : List α, (nub l).length ≤ l.length
  | [] => by simp [nub]
  | g :: l => by
    have := length_nub l
    simp only [nub]
    split <;> simp <;> omega

section buckets
variable {n m : Nat}

/-- **The buckets** of a function `pe` from agents to optional `(head, label)` pairs: for each head `o`, the
agents `x` of the list with `pe x = some (o, h)`, with `h`, in the order of the list. A new array, and one read and
one write per agent with a pair. -/
def bucketC (pe : Fin n → Timed (Option (Fin n × Fin m))) : List (Fin n) → Timed (Fin n → List (Fin n × Fin m))
  | [] => constT n []
  | x :: xs => do
    tick 1
    let T ← bucketC pe xs
    let p ← pe x
    match p with
    | some q => do
      let L ← rd T q.1
      wr T q.1 ((x, q.2) :: L)
    | none => pure T

theorem bucketC_val (pe : Fin n → Timed (Option (Fin n × Fin m))) : ∀ l : List (Fin n),
    (bucketC pe l).val = bucket (fun x => (pe x).val) l
  | [] => by funext o; simp [bucketC, bucket]
  | x :: xs => by
    funext o
    simp only [bucketC, bind_val]
    rw [bucketC_val pe xs]
    simp only [bucket, List.filterMap_cons]
    cases (pe x).val with
    | none => simp [bucket]
    | some q =>
      simp only [bind_val, wr_val, Option.bind_some]
      by_cases h : o = q.1
      · subst h; simp [bucket]
      · have : ¬ q.1 = o := fun e => h e.symm
        simp [h, this, bucket]

theorem bucketC_cost (pe : Fin n → Timed (Option (Fin n × Fin m))) (B : Nat) (hB : ∀ x, (pe x).cost ≤ B) :
    ∀ l : List (Fin n), (bucketC pe l).cost ≤ n + l.length * (B + 3)
  | [] => by simpa [bucketC] using constT_cost n ([] : List (Fin n × Fin m))
  | x :: xs => by
    have ih := bucketC_cost pe B hB xs
    have hx := hB x
    simp only [bucketC, bind_cost, tick_cost, List.length_cons, Nat.succ_mul]
    split
    · simp only [bind_cost, wr_cost]; omega
    · simp only [pure_cost]; omega

/-- The number of distinct labels in the bucket of `o`, with marks over the goods set by `nubM` and cleared
afterwards. -/
def cntOne (bk : Fin n → List (Fin n × Fin m)) (o : Fin n) (M : Fin m → Bool) :
    Timed (Nat × (Fin m → Bool)) := do
  let B ← rd bk o
  let L ← mapC (fun p => pure p.2) B
  let q ← nubM L M
  let k ← lengthC q.1
  let M' ← setAllC false L q.2
  pure (k, M')

theorem cntOne_val (bk : Fin n → List (Fin n × Fin m)) (o : Fin n) (M : Fin m → Bool) (hM : ∀ y, M y = false) :
    (cntOne bk o M).val.1 = (nub ((bk o).map Prod.snd)).length ∧ ∀ y, (cntOne bk o M).val.2 y = false := by
  have hL : (mapC (fun p => (pure p.2 : Timed (Fin m))) (bk o)).val = (bk o).map Prod.snd := by simp
  have hq := nubM_val ((bk o).map Prod.snd) M hM
  simp only [cntOne, bind_val, hL, hq, lengthC_val, setAllC_val, pure_val]
  refine ⟨by trivial, fun y => ?_⟩
  by_cases h : y ∈ (bk o).map Prod.snd <;> simp [h]

theorem cntOne_cost (bk : Fin n → List (Fin n × Fin m)) (o : Fin n) (M : Fin m → Bool) :
    (cntOne bk o M).cost ≤ 7 * (bk o).length + 1 := by
  have h1 := mapC_cost (fun p => (pure p.2 : Timed (Fin m))) 0 (bk o) (fun _ _ => by simp)
  have hL : (mapC (fun p => (pure p.2 : Timed (Fin m))) (bk o)).val.length = (bk o).length := by simp
  have h2 := nubM_cost (mapC (fun p => (pure p.2 : Timed (Fin m))) (bk o)).val M
  have h4 := nubM_length (mapC (fun p => (pure p.2 : Timed (Fin m))) (bk o)).val M
  simp only [cntOne, bind_cost, setAllC_cost, lengthC_cost, pure_cost]
  omega

/-- For each agent `o` of the list, the number of distinct labels in its bucket, written into `T`. -/
def cntC (bk : Fin n → List (Fin n × Fin m)) : List (Fin n) → (Fin m → Bool) → (Fin n → Nat) →
    Timed ((Fin n → Nat) × (Fin m → Bool))
  | [], M, T => pure (T, M)
  | o :: os, M, T => do
    tick 1
    let p ← cntOne bk o M
    let T' ← wr T o p.1
    cntC bk os p.2 T'

theorem cntC_val (bk : Fin n → List (Fin n × Fin m)) :
    ∀ (os : List (Fin n)) (M : Fin m → Bool) (T : Fin n → Nat),
    (∀ y, M y = false) →
      ((cntC bk os M T).val.1 = fun o => if o ∈ os then (nub ((bk o).map Prod.snd)).length else T o) ∧
        ∀ y, (cntC bk os M T).val.2 y = false
  | [], M, T, hM => by simp [cntC, hM]
  | o :: os, M, T, hM => by
    obtain ⟨h1, h2⟩ := cntOne_val bk o M hM
    simp only [cntC, bind_val, wr_val, h1]
    obtain ⟨ih1, ih2⟩ := cntC_val bk os (cntOne bk o M).val.2
      (fun x => if x = o then (nub ((bk o).map Prod.snd)).length else T x) h2
    refine ⟨?_, ih2⟩
    rw [ih1]
    funext x
    by_cases h1 : x ∈ os
    · simp [h1]
    · by_cases h2 : x = o
      · subst h2; simp
      · simp [h1, h2]

theorem cntC_cost (bk : Fin n → List (Fin n × Fin m)) :
    ∀ (os : List (Fin n)) (M : Fin m → Bool) (T : Fin n → Nat),
    (cntC bk os M T).cost ≤ (os.map (fun o => 7 * (bk o).length + 3)).sum
  | [], M, T => by simp [cntC]
  | o :: os, M, T => by
    have h1 := cntOne_cost bk o M
    have ih := cntC_cost bk os (cntOne bk o M).val.2 (wr T o (cntOne bk o M).val.1).val
    simp only [cntC, bind_cost, tick_cost, wr_cost, List.map_cons, List.sum_cons]
    omega

end buckets

/-! ## The sources, `|H_o|`, and the chosen pair edges -/

/-- The data of a state used by steps 2 and 3 of the loop: the buckets of pair edges, the sources, their number,
and `|H_o|` for every source `o`. -/
structure SrcInfo (n m : Nat) where
  bk : Fin n → List (Fin n × Fin m)
  srcs : List (Fin n)
  nS : Nat
  cnt : Fin n → Nat

section srcinfo
variable {n m : Nat} (R : Ranking (Fin n) (Fin m))

/-- **All the sets `H_o` in one pass** (the paper's running-time paragraph): the buckets of the pair edges by
head (each agent has at most one outgoing pair edge, `pe_spec`), the sources, and the number of distinct labels of
each source's bucket. -/
def srcInfoC (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m) (agents : List (Fin n)) :
    Timed (SrcInfo n m) := do
  let bk ← bucketC (peC R inA inG r F) agents
  let srcs ← filterC (isSrcC R inA r F) agents
  let nS ← lengthC srcs
  let M ← constT m false
  let T ← constT n 0
  let q ← cntC bk srcs M T
  pure ⟨bk, srcs, nS, q.1⟩

/-- Can `o` absorb the pool: `o` is a source and `|H_o| + 1 ≤ |S|`. -/
def absorbC (inA : Fin n → Bool) (r : Fin n → Nat) (F : Frame n m) (si : SrcInfo n m) (o : Fin n) : Timed Bool := do
  let s ← isSrcC R inA r F o
  let c ← rd si.cnt o
  tick 2
  pure (s && decide (c + 1 ≤ si.nS))

/-- The pair edge chosen into `o`: the first of its bucket whose label is not marked as used. -/
def chooseOne (bk : Fin n → List (Fin n × Fin m)) (o : Fin n) (U : Fin m → Bool) :
    Timed (Option (Fin n × Fin m)) := do
  let B ← rd bk o
  findSomeC (fun q => do
    let u ← rd U q.2
    pure (bif u then none else some q)) B

/-- **The chosen pair edges** (`EFX.chosen`), with an array marking the labels used so far. -/
def chosenC (bk : Fin n → List (Fin n × Fin m)) : List (Fin n) → (Fin m → Bool) →
    Timed (List (Fin n × (Fin n × Fin m)))
  | [], _ => pure []
  | o :: os, U => do
    tick 1
    let f ← chooseOne bk o U
    match f with
    | some q => do
      let U' ← wr U q.2 true
      let rest ← chosenC bk os U'
      pure ((o, q) :: rest)
    | none => chosenC bk os U

/-- The specification of the source data. -/
def SrcOK (agents : List (Fin n)) (goods : List (Fin m)) (r : Fin n → Nat) (si : SrcInfo n m) : Prop :=
  (∀ o, si.bk o = agents.filterMap (fun x => (pairLabel R agents goods r x o).map (fun h => (x, h)))) ∧
    si.srcs = sources R agents r ∧ si.nS = (sources R agents r).length ∧
    ∀ o ∈ sources R agents r, si.cnt o = (labelsInto R agents goods r o).length

theorem srcInfoC_cost (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m)
    {agents : List (Fin n)} (hag : agents.Nodup) :
    (srcInfoC R inA inG r F agents).cost ≤ 2 * n + m + 100 * agents.length := by
  have h1 := bucketC_cost (peC R inA inG r F) 70 (peC_cost R inA inG r F) agents
  have h2 := filterC_cost (isSrcC R inA r F) 12 agents (fun x _ => isSrcC_cost R inA r F x)
  have hsub : ((filterC (isSrcC R inA r F) agents).val).Sublist agents := by
    simp only [filterC_val]; exact List.filter_sublist
  have h3 := lengthC_cost (filterC (isSrcC R inA r F) agents).val
  have h4 := constT_cost m false
  have h5 := constT_cost n 0
  have h6 := cntC_cost (bucketC (peC R inA inG r F) agents).val (filterC (isSrcC R inA r F) agents).val
    (constT m false).val (constT n 0).val
  have hnd : ((filterC (isSrcC R inA r F) agents).val).Nodup := hsub.nodup hag
  have h7 := sum_bucket_le (fun x => (peC R inA inG r F x).val) _ hnd agents
  rw [← bucketC_val] at h7
  have h8 : ((filterC (isSrcC R inA r F) agents).val.map
      (fun o => 7 * ((bucketC (peC R inA inG r F) agents).val o).length + 3)).sum =
      7 * ((filterC (isSrcC R inA r F) agents).val.map
        (fun o => ((bucketC (peC R inA inG r F) agents).val o).length)).sum +
      3 * (filterC (isSrcC R inA r F) agents).val.length := by
    generalize (filterC (isSrcC R inA r F) agents).val = L
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have h9 := hsub.length_le
  simp only [srcInfoC, bind_cost, pure_cost]
  omega

theorem absorbC_cost (inA : Fin n → Bool) (r : Fin n → Nat) (F : Frame n m) (si : SrcInfo n m) (o : Fin n) :
    (absorbC R inA r F si o).cost ≤ 15 := by
  have := isSrcC_cost R inA r F o
  simp only [absorbC, bind_cost, tick_cost, pure_cost]
  omega

theorem chooseOne_cost (bk : Fin n → List (Fin n × Fin m)) (o : Fin n) (U : Fin m → Bool) :
    (chooseOne bk o U).cost ≤ 2 * (bk o).length + 1 := by
  have := findSomeC_cost (fun q => do
    let u ← rd U q.2
    pure (bif u then none else some q)) 1 (bk o) (fun _ _ => by simp)
  simp only [chooseOne, bind_cost]
  omega

theorem chosenC_cost (bk : Fin n → List (Fin n × Fin m)) : ∀ (os : List (Fin n)) (U : Fin m → Bool),
    (chosenC bk os U).cost ≤ (os.map (fun o => 2 * (bk o).length + 3)).sum
  | [], U => by simp [chosenC]
  | o :: os, U => by
    have h1 := chooseOne_cost bk o U
    simp only [chosenC, bind_cost, tick_cost, List.map_cons, List.sum_cons]
    split
    · rename_i q _
      have ih := chosenC_cost bk os (wr U q.2 true).val
      simp only [bind_cost, wr_cost, pure_cost]
      omega
    · have ih := chosenC_cost bk os U
      omega

variable {R}
variable {agents : List (Fin n)} {goods : List (Fin m)} {r : Fin n → Nat} {F : Frame n m}
  {inA : Fin n → Bool} {inG : Fin m → Bool}

theorem srcInfoC_ok (hA : ∀ i, inA i = decide (i ∈ agents)) (hG : ∀ g, inG g = decide (g ∈ goods))
    (hF : FrameOK R agents r F) (hP : IsPartial R agents r) :
    SrcOK R agents goods r (srcInfoC R inA inG r F agents).val := by
  have hbk : ∀ o, (bucketC (peC R inA inG r F) agents).val o =
      agents.filterMap (fun x => (pairLabel R agents goods r x o).map (fun h => (x, h))) := by
    intro o
    rw [bucketC_val]
    simp only [bucket]
    congr 1
    funext x
    rw [peC_val hA hG hF, pe_spec hF hP x o]
    cases (edgeTo R agents goods r x (F.hold (R.b x))).or (edgeTo R agents goods r x (F.hold (R.c x))) with
    | none => rfl
    | some q =>
      by_cases h : q.1 = o <;> simp [h]
  have hsrc : (filterC (isSrcC R inA r F) agents).val = sources R agents r := by
    simp only [filterC_val, isSrcC_val hA hF]
    rfl
  obtain ⟨hc, _⟩ := cntC_val (bucketC (peC R inA inG r F) agents).val (filterC (isSrcC R inA r F) agents).val
    (constT m false).val (constT n 0).val (fun _ => by simp)
  refine ⟨hbk, hsrc, ?_, fun o ho => ?_⟩
  · simp only [srcInfoC, bind_val, pure_val, lengthC_val, hsrc]
  · simp only [srcInfoC, bind_val, pure_val]
    rw [hc]
    simp only [hsrc, ho, ↓reduceIte, hbk, labelsInto, List.map_filterMap]
    congr 3
    funext x
    cases pairLabel R agents goods r x o <;> rfl

theorem absorbC_val (hA : ∀ i, inA i = decide (i ∈ agents)) (hF : FrameOK R agents r F) {si : SrcInfo n m}
    (hsi : SrcOK R agents goods r si) (o : Fin n) :
    (absorbC R inA r F si o).val = decide (CanAbsorb R agents goods r o) := by
  simp only [absorbC, bind_val, isSrcC_val hA hF, pure_val]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  unfold CanAbsorb
  constructor
  · rintro ⟨h1, h2⟩
    rw [hsi.2.2.2 o (mem_sources.mpr h1), hsi.2.2.1] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [hsi.2.2.2 o (mem_sources.mpr h1), hsi.2.2.1]
    exact ⟨h1, h2⟩

theorem findSome?_filterMap' {α β γ : Type} (f : α → Option β) (g : β → Option γ) : ∀ l : List α,
    (l.filterMap f).findSome? g = l.findSome? (fun x => (f x).bind g)
  | [] => rfl
  | x :: l => by
    rw [List.filterMap_cons, List.findSome?_cons]
    cases hf : f x with
    | none => simp [findSome?_filterMap' f g l]
    | some b =>
      simp only [Option.bind_some, List.findSome?_cons]
      cases g b <;> simp [findSome?_filterMap' f g l]

theorem chooseOne_val {bk : Fin n → List (Fin n × Fin m)}
    (hbk : ∀ o, bk o = agents.filterMap (fun x => (pairLabel R agents goods r x o).map (fun h => (x, h))))
    (o : Fin n) {U : Fin m → Bool} {used : List (Fin m)} (hU : ∀ h, U h = decide (h ∈ used)) :
    (chooseOne bk o U).val = agents.findSome? (fun x => (pairLabel R agents goods r x o).bind
        (fun h => if h ∈ used then none else some (x, h))) := by
  simp only [chooseOne, bind_val, findSomeC_val, pure_val, hU, hbk o, findSome?_filterMap']
  congr 1
  funext x
  cases pairLabel R agents goods r x o with
  | none => rfl
  | some h => by_cases hh : h ∈ used <;> simp [hh]

theorem chosenC_val {bk : Fin n → List (Fin n × Fin m)}
    (hbk : ∀ o, bk o = agents.filterMap (fun x => (pairLabel R agents goods r x o).map (fun h => (x, h)))) :
    ∀ (os : List (Fin n)) (used : List (Fin m)) (U : Fin m → Bool), (∀ h, U h = decide (h ∈ used)) →
      (chosenC bk os U).val = chosen R agents goods r os used
  | [], _, _, _ => rfl
  | o :: os, used, U, hU => by
    simp only [chosenC, chosen, bind_val, chooseOne_val hbk o hU]
    cases agents.findSome? (fun x => (pairLabel R agents goods r x o).bind
        (fun h => if h ∈ used then none else some (x, h))) with
    | none => exact chosenC_val hbk os used U hU
    | some q =>
      obtain ⟨x, h⟩ := q
      simp only [bind_val, wr_val, pure_val]
      rw [chosenC_val hbk os (h :: used)]
      intro y
      by_cases hy : y = h
      · subst hy; simp
      · simp [hy, hU y]

theorem chosenC_length (bk : Fin n → List (Fin n × Fin m)) : ∀ (os : List (Fin n)) (U : Fin m → Bool),
    (chosenC bk os U).val.length ≤ os.length
  | [], U => by simp [chosenC]
  | o :: os, U => by
    simp only [chosenC, bind_val, List.length_cons]
    split
    · rename_i q _
      have := chosenC_length bk os (wr U q.2 true).val
      simp only [bind_val, pure_val, List.length_cons]
      omega
    · have := chosenC_length bk os U
      omega

end srcinfo

/-! ## Exchanges: shifting along a path, rotating a cycle -/

section exchange
variable {n m : Nat} (R : Ranking (Fin n) (Fin m))

/-- The tables of a list `C` of agents: membership, and the cyclic successor (`EFX.cnext`), by one pass. -/
def cycTabsC (C : List (Fin n)) : Timed ((Fin n → Bool) × (Fin n → Option (Fin n))) := do
  let I0 ← constT n false
  let inC ← setAllC true C I0
  tick 2
  let tl ← appendC C.tail (C.take 1)
  let Z ← zipC C tl
  let N0 ← constT n none
  let nx ← assocC Z N0
  pure (inC, nx)

/-- The new rank of `w` after rotating the cycle given by the tables `inC`, `nx` and the labels `lab`. -/
def rotEntryC (r : Fin n → Nat) (inC : Fin n → Bool) (nx : Fin n → Option (Fin n))
    (lab : Fin n → Timed (Option (Fin m))) (w : Fin n) : Timed Nat := do
  let b ← rd inC w
  match b with
  | false => rd r w
  | true => do
    let l ← lab w
    match l with
    | some _ => pure 4
    | none => do
      let t ← rd nx w
      let y? ← singleC R r (t.getD w)
      match y? with
      | some y => rankOfC R w y
      | none => rd r w

/-- **Rotating a cycle** (`EFX.rotate`): a new rank table, `O(1)` per agent. -/
def rotateC (r : Fin n → Nat) (inC : Fin n → Bool) (nx : Fin n → Option (Fin n))
    (lab : Fin n → Timed (Option (Fin m))) : Timed (Fin n → Nat) :=
  mkTable n (rotEntryC R r inC nx lab)

/-- The new rank of `i` after shifting along the path whose successor table is `nx`. -/
def shEntryC (r : Fin n → Nat) (x : Fin n) (nx : Fin n → Option (Fin n)) (i : Fin n) : Timed Nat := do
  tick 1
  if i = x then pure 4 else do
    let t ← rd nx i
    match t with
    | some p2 => do
      let y? ← singleC R r p2
      match y? with
      | some y => rankOfC R i y
      | none => rd r i
    | none => rd r i

/-- **Shifting along an augmenting path** (`EFX.shift`): the successor of each agent on the path, by one pass, and
a new rank table. -/
def shiftC (r : Fin n → Nat) (x : Fin n) (js : List (Fin n)) : Timed (Fin n → Nat) := do
  let Z ← zipC js js.tail
  let N0 ← constT n none
  let nx ← assocC Z N0
  mkTable n (shEntryC R r x nx)

/-- **Lemma 4 (augmenting path)**: walk backwards from `x` along first envy edges, then shift along the path or
rotate the envy cycle. -/
def augC (r : Fin n → Nat) (F : Frame n m) (agents : List (Fin n)) (x : Fin n) : Timed (Fin n → Nat) := do
  let len ← lengthC agents
  tick 1
  let V0 ← constT n false
  let V ← wr V0 x true
  let w ← walkC (feC R r F) (len + 1) [x] V
  match w with
  | .path js => shiftC R r x js
  | .cycle C => do
    let t ← cycTabsC C
    rotateC R r t.1 t.2 (fun _ => pure none)

/-- The predecessor in the walk of Theorem 3: the tail of the chosen pair edge into a source, else the first
envier. -/
def improvePredC (r : Fin n → Nat) (F : Frame n m) (ch : Fin n → Option (Fin n × Fin m)) (j : Fin n) :
    Timed (Option (Fin n)) := do
  let c ← rd ch j
  match c with
  | some q => pure (some q.1)
  | none => feC R r F j

/-- The label of `w → cnext C w` in the cycle of Theorem 3. -/
def improveLabC (nx : Fin n → Option (Fin n)) (ch : Fin n → Option (Fin n × Fin m)) (w : Fin n) :
    Timed (Option (Fin m)) := do
  let t ← rd nx w
  let c ← rd ch (t.getD w)
  pure (c.map Prod.snd)

/-- **Theorem 3 (improvement)**: the chosen pair edges and their table, the walk backwards from `s`, and the
rotation of the cycle it finds. -/
def improveC (r : Fin n → Nat) (F : Frame n m) (agents : List (Fin n)) (si : SrcInfo n m) (s : Fin n) :
    Timed (Fin n → Nat) := do
  let U ← constT m false
  let L ← chosenC si.bk si.srcs U
  let T0 ← constT n none
  let ch ← assocC L T0
  let len ← lengthC agents
  tick 1
  let V0 ← constT n false
  let V ← wr V0 s true
  let w ← walkC (improvePredC R r F ch) (len + 1) [s] V
  let C := match w with
    | .cycle C => C
    | .path _ => []
  let t ← cycTabsC C
  rotateC R r t.1 t.2 (improveLabC t.2 ch)

/-! ### Values -/

omit R in
theorem cnext_eq (C : List (Fin n)) (w : Fin n) : cnext C w = ((C.zip (C.tail ++ C.take 1)).lookup w).getD w := by
  unfold cnext
  rw [← find?_fst_map_snd]
  cases (C.zip (C.tail ++ C.take 1)).find? (fun p => decide (p.1 = w)) <;> rfl

omit R in
theorem cycTabsC_val (C : List (Fin n)) :
    ((cycTabsC C).val.1 = fun w => decide (w ∈ C)) ∧
      ∀ w, cnext C w = ((cycTabsC C).val.2 w).getD w := by
  refine ⟨?_, fun w => ?_⟩
  · funext w
    simp only [cycTabsC, bind_val, setAllC_val, constT_val, pure_val]
    by_cases h : w ∈ C <;> simp [h]
  · simp only [cycTabsC, bind_val, assocC_val, zipC_val, appendC_val, constT_val, pure_val, Option.none_or]
    exact cnext_eq C w

theorem rotateC_val (r : Fin n → Nat) {C : List (Fin n)} {inC : Fin n → Bool} {nx : Fin n → Option (Fin n)}
    {lab : Fin n → Timed (Option (Fin m))} {label : Fin n → Option (Fin m)}
    (hC : inC = fun w => decide (w ∈ C)) (hnx : ∀ w, cnext C w = (nx w).getD w)
    (hlab : ∀ w, (lab w).val = label w) :
    (rotateC R r inC nx lab).val = rotate R r C (cnext C) label := by
  funext w
  simp only [rotateC, mkTable_val, rotEntryC, bind_val, hC, rotate]
  by_cases h : w ∈ C
  · simp only [h, decide_true, ↓reduceIte, bind_val, hlab w]
    cases label w with
    | some _ => rfl
    | none =>
      simp only [bind_val, singleC_val, ← hnx w]
      split <;> simp_all
  · simp [h]

theorem shiftC_val (r : Fin n → Nat) (x : Fin n) (js : List (Fin n)) :
    (shiftC R r x js).val = shift R r x js := by
  funext i
  simp only [shiftC, bind_val, mkTable_val, shEntryC, assocC_val, zipC_val, constT_val, Option.none_or, shift]
  by_cases h : i = x
  · simp [h]
  · simp only [h, ↓reduceIte, bind_val, ← find?_fst_map_snd]
    cases (js.zip js.tail).find? (fun p => decide (p.1 = i)) with
    | none => rfl
    | some p =>
      simp only [Option.map_some, bind_val, singleC_val]
      split <;> simp_all

variable {R}
variable {agents : List (Fin n)} {goods : List (Fin m)} {r : Fin n → Nat} {F : Frame n m}
  {inA : Fin n → Bool} {inG : Fin m → Bool}

theorem augC_val (hF : FrameOK R agents r F) (x : Fin n) :
    (augC R r F agents x).val =
      match walk (firstEnvier R agents r) (agents.length + 1) [x] with
      | .path js => shift R r x js
      | .cycle C => rotate R r C (cnext C) (fun _ => none) := by
  have hw := walkC_val (firstEnvier R agents r) (feC R r F) (feC_val hF) (agents.length + 1) [x]
    (wr (constT n false).val x true).val (fun y => by by_cases h : y = x <;> simp [h])
  simp only [augC, bind_val, lengthC_val]
  rw [hw]
  cases walk (firstEnvier R agents r) (agents.length + 1) [x] with
  | path js => exact shiftC_val R r x js
  | cycle C =>
    obtain ⟨h1, h2⟩ := cycTabsC_val C
    simp only [bind_val]
    exact rotateC_val R r h1 h2 (fun _ => rfl)

theorem improveC_val (hF : FrameOK R agents r F) {si : SrcInfo n m}
    (hsi : SrcOK R agents goods r si) {s : Fin n} (hs : agents.find? (fun i => decide (r i ≠ 4)) = some s) :
    (improveC R r F agents si s).val =
      rotate R r (improveCycle R agents goods r) (cnext (improveCycle R agents goods r))
        (improveLabel R agents goods r (improveCycle R agents goods r)) := by
  have hL : (chosenC si.bk si.srcs (constT m false).val).val = chosenEdges R agents goods r := by
    rw [hsi.2.1]
    exact chosenC_val hsi.1 _ [] _ (fun _ => by simp)
  have hch : ∀ j, (assocC (chosenC si.bk si.srcs (constT m false).val).val (constT n none).val).val j =
      (chosenEdges R agents goods r).lookup j := by
    intro j
    rw [assocC_val, hL]
    simp
  have hpred : ∀ j, (improvePredC R r F
      (assocC (chosenC si.bk si.srcs (constT m false).val).val (constT n none).val).val j).val =
      improvePred R agents goods r j := by
    intro j
    simp only [improvePredC, bind_val, hch j, improvePred]
    cases (chosenEdges R agents goods r).lookup j with
    | some q => rfl
    | none => exact feC_val hF j
  have hw := walkC_val (improvePred R agents goods r) _ hpred (agents.length + 1) [s]
    (wr (constT n false).val s true).val (fun y => by by_cases h : y = s <;> simp [h])
  have hC : (match (walkC (improvePredC R r F
      (assocC (chosenC si.bk si.srcs (constT m false).val).val (constT n none).val).val)
      (agents.length + 1) [s] (wr (constT n false).val s true).val).val with
      | .cycle C => C
      | .path _ => []) = improveCycle R agents goods r := by
    rw [hw]
    unfold improveCycle
    rw [hs]
    dsimp only
    cases walk (improvePred R agents goods r) (agents.length + 1) [s] <;> rfl
  simp only [improveC, bind_val, lengthC_val]
  rw [hC]
  obtain ⟨h1, h2⟩ := cycTabsC_val (improveCycle R agents goods r)
  apply rotateC_val R r h1 h2
  intro w
  simp only [improveLabC, bind_val, pure_val, ← h2 w, hch, improveLabel]
  cases (chosenEdges R agents goods r).lookup (cnext (improveCycle R agents goods r) w) with
  | some q => rfl
  | none => rfl

end exchange

/-! ## One step of the loop -/

section step
variable {n m : Nat} (R : Ranking (Fin n) (Fin m))

/-- The test `r i ≠ 4`. -/
def notPairC (r : Fin n → Nat) (i : Fin n) : Timed Bool := do
  let k ← rd r i
  tick 1
  pure (decide (k ≠ 4))

/-- **One step of the loop** (`EFX.step`) in `O(n + m)`: the tables of the state; (NC) for each agent; if it fails,
Lemma 4; otherwise the pair edges and sources, the test "can absorb" for each agent, and Theorem 3. -/
def stepC (inA : Fin n → Bool) (inG : Fin m → Bool) (agents : List (Fin n)) (r : Fin n → Nat) :
    Timed (Step (Fin n)) := do
  let F ← frameC R agents r
  let fx ← findC (ncTestC R inG r F) agents
  match fx with
  | some x => do
    let r' ← augC R r F agents x
    pure (.next r')
  | none => do
    let si ← srcInfoC R inA inG r F agents
    let fo ← findC (absorbC R inA r F si) agents
    match fo with
    | some o => pure (.done o)
    | none => do
      let fs ← findC (notPairC r) agents
      match fs with
      | some s => do
        let r' ← improveC R r F agents si s
        pure (.next r')
      | none =>
        match agents with
        | o :: _ => pure (.done o)
        | [] => pure (.next r)

variable {R}
variable {agents : List (Fin n)} {goods : List (Fin m)} {inA : Fin n → Bool} {inG : Fin m → Bool}

/-- **`stepC` computes `step`** on every partial allocation (disjoint holdings). -/
theorem stepC_val (hA : ∀ i, inA i = decide (i ∈ agents)) (hG : ∀ g, inG g = decide (g ∈ goods))
    {r : Fin n → Nat} (hP : IsPartial R agents r) :
    (stepC R inA inG agents r).val = step R agents goods r := by
  have hF := frameC_ok R agents r
  have h1 : (findC (ncTestC R inG r (frameC R agents r).val) agents).val =
      agents.find? (fun x =>
        decide (r x = 3 ∧ R.b x ∈ pool R agents goods r ∧ R.c x ∈ pool R agents goods r)) := by
    rw [findC_val]
    congr 1
    funext x
    exact ncTestC_val hG hF x
  have hsi := srcInfoC_ok (goods := goods) hA hG hF hP
  have h2 : (findC (absorbC R inA r (frameC R agents r).val (srcInfoC R inA inG r (frameC R agents r).val agents).val)
      agents).val =
      agents.find? (fun o => decide (CanAbsorb R agents goods r o)) := by
    rw [findC_val]
    congr 1
    funext o
    exact absorbC_val hA hF hsi o
  have h3 : (findC (notPairC r) agents).val = agents.find? (fun i => decide (r i ≠ 4)) := by
    simp [notPairC]
  unfold step
  simp only [stepC, bind_val]
  rw [h1]
  cases agents.find?
      (fun x => decide (r x = 3 ∧ R.b x ∈ pool R agents goods r ∧ R.c x ∈ pool R agents goods r)) with
  | some x =>
    simp only [bind_val, pure_val, augC_val hF]
    cases walk (firstEnvier R agents r) (agents.length + 1) [x] <;> rfl
  | none =>
    simp only [bind_val]
    rw [h2]
    cases agents.find? (fun o => decide (CanAbsorb R agents goods r o)) with
    | some o => rfl
    | none =>
      simp only [bind_val]
      rw [h3]
      cases hs : agents.find? (fun i => decide (r i ≠ 4)) with
      | some s =>
        simp only [bind_val, pure_val, improveC_val hF hsi hs]
      | none =>
        dsimp only
        cases agents <;> rfl

end step

/-! ## The loop, the draft, the completion -/

section run
variable {n m : Nat} (R : Ranking (Fin n) (Fin m))

/-- **The loop** (`EFX.loop`): `stepC` until it stops, at most `fuel` steps. -/
def loopC (inA : Fin n → Bool) (inG : Fin m → Bool) (agents : List (Fin n)) :
    Nat → (Fin n → Nat) → Timed (Option (Fin n × (Fin n → Nat)))
  | 0, _ => pure none
  | fuel + 1, r => do
    tick 1
    let s ← stepC R inA inG agents r
    match s with
    | .done o => pure (some (o, r))
    | .next r' => loopC inA inG agents fuel r'

/-- **The draft** (`EFX.draft`) with an array of the goods taken: each agent reads its three goods and whether they
are taken, takes the best one left, and marks it; its rank is written into the table returned by the rest. -/
def draftC : List (Fin n) → (Fin m → Bool) → Timed (Fin n → Nat)
  | [], _ => constT n 0
  | i :: rest, tk => do
    tick 1
    let a ← rd R.a i
    let b ← rd R.b i
    let c ← rd R.c i
    let ta ← rd tk a
    let tb ← rd tk b
    let tc ← rd tk c
    tick 3
    let k := cond ta (cond tb (cond tc 0 1) 2) 3
    let tk' ← setAllC true ((mk3 a b c : Ranking (Fin n) (Fin m)).holding i k) tk
    let T ← draftC rest tk'
    wr T i k

/-- **The completion** (`EFX.completion`): the tables of the final state, `H_o` (the labels of the pair edges into
`o`, `nub` with a mark array), the sources other than `o`, the slot of each label, and a new table over the goods. -/
def completionC (inA : Fin n → Bool) (inG : Fin m → Bool) (agents : List (Fin n)) (r : Fin n → Nat) (o : Fin n) :
    Timed (Fin m → Fin n) := do
  let F ← frameC R agents r
  let L ← filterMapC (fun x => pairLabelC R inA inG r F x o) agents
  let M ← constT m false
  let q ← nubM L M
  let S ← filterC (isSrcC R inA r F) agents
  let S' ← eraseC o S
  let Z ← zipC q.1 S'
  let T0 ← constT m none
  let sl ← assocC Z T0
  mkTable m (fun g => do
    let h ← rd F.hold g
    match h with
    | some i => pure i
    | none => do
      let s ← rd sl g
      pure (s.getD o))

variable {R}
variable {agents : List (Fin n)} {goods : List (Fin m)} {inA : Fin n → Bool} {inG : Fin m → Bool}

theorem loopC_val (hWF : R.WF agents goods) (hag : agents.Nodup) (hgd : goods.Nodup) (hne : agents ≠ [])
    (hA : ∀ i, inA i = decide (i ∈ agents)) (hG : ∀ g, inG g = decide (g ∈ goods)) :
    ∀ (fuel : Nat) (r : Fin n → Nat), IsPartial R agents r → Valid R agents r →
      (loopC R inA inG agents fuel r).val = loop R agents goods fuel r
  | 0, _, _, _ => rfl
  | fuel + 1, r, hP, hV => by
    have hs := step_spec hWF hag hne hP hV
    simp only [loopC, loop, bind_val, stepC_val hA hG hP]
    cases h : step R agents goods r with
    | done o => rfl
    | next r' =>
      rw [h] at hs
      exact loopC_val hWF hag hgd hne hA hG fuel r' hs.1 hs.2.1

theorem draftRank_eq (i : Fin n) (taken : List (Fin m)) :
    cond (decide (R.a i ∈ taken)) (cond (decide (R.b i ∈ taken)) (cond (decide (R.c i ∈ taken)) 0 1) 2) 3 =
      R.draftRank i taken := by
  unfold Ranking.draftRank
  by_cases ha : R.a i ∈ taken <;> by_cases hb : R.b i ∈ taken <;> by_cases hc : R.c i ∈ taken <;>
    simp [ha, hb, hc]

theorem draftC_val : ∀ (l : List (Fin n)) (taken : List (Fin m)) (tk : Fin m → Bool),
    (∀ g, tk g = decide (g ∈ taken)) → (draftC R l tk).val = draftAux R l taken
  | [], _, _, _ => by funext j; simp [draftC, draftAux]
  | i :: rest, taken, tk, htk => by
    simp only [draftC, bind_val, wr_val, htk, draftRank_eq, holding_mk3]
    rw [draftC_val rest (R.holding i (R.draftRank i taken) ++ taken)]
    · funext j
      by_cases h : j = i
      · subst h; simp [draftAux]
      · simp [draftAux, h]
    · intro g
      rw [setAllC_val]
      by_cases h : g ∈ R.holding i (R.draftRank i taken)
      · simp [h]
      · simp [h, htk]

theorem completionC_val (hA : ∀ i, inA i = decide (i ∈ agents)) (hG : ∀ g, inG g = decide (g ∈ goods))
    (r : Fin n → Nat) (o : Fin n) :
    (completionC R inA inG agents r o).val = completion R agents goods r o := by
  have hF := frameC_ok R agents r
  have hL : (filterMapC (fun x => pairLabelC R inA inG r (frameC R agents r).val x o) agents).val =
      agents.filterMap (fun x => pairLabel R agents goods r x o) := by
    rw [filterMapC_val]
    congr 1
    funext x
    exact pairLabelC_val hA hG hF x o
  have hS : (filterC (isSrcC R inA r (frameC R agents r).val) agents).val = sources R agents r := by
    simp only [filterC_val, isSrcC_val hA hF]
    rfl
  have hN : (nubM (agents.filterMap (fun x => pairLabel R agents goods r x o)) (constT m false).val).val.1 =
      labelsInto R agents goods r o := by
    rw [nubM_val _ _ (fun _ => by simp)]
    rfl
  funext g
  simp only [completionC, bind_val, mkTable_val, hL, hS, hN, eraseC_val, zipC_val, assocC_val]
  simp only [constT_val, Option.none_or, completion]
  rw [hF.1 g]
  cases agents.find? (fun i => decide (g ∈ R.holding i (r i))) with
  | some i => rfl
  | none =>
    simp only [bind_val, pure_val, ← find?_fst_map_snd]
    cases ((labelsInto R agents goods r o).zip ((sources R agents r).erase o)).find?
      (fun p => decide (p.1 = g)) <;> rfl

end run


/-! ## Costs -/

section costs
variable {n m : Nat} (R : Ranking (Fin n) (Fin m))

theorem length_le_of_nodup_fin {k : Nat} {l : List (Fin k)} (h : l.Nodup) : l.length ≤ k := by
  have := length_le_of_nodup_of_subset h (fun x _ => List.mem_finRange x)
  rwa [List.length_finRange] at this

theorem cycTabsC_cost (C : List (Fin n)) : (cycTabsC C).cost ≤ 2 * n + 7 * C.length + 2 := by
  have h1 := constT_cost n false
  have h2 := constT_cost n (none : Option (Fin n))
  have h3 := appendC_cost C.tail (C.take 1)
  have h4 := zipC_cost C (appendC C.tail (C.take 1)).val
  have h5 := assocC_cost (zipC C (appendC C.tail (C.take 1)).val).val (constT n none).val
  have h6 : (zipC C (appendC C.tail (C.take 1)).val).val.length ≤ C.length := by
    rw [zipC_val, List.length_zip]; omega
  have h7 : C.tail.length ≤ C.length := by simp
  simp only [cycTabsC, bind_cost, setAllC_cost, tick_cost, pure_cost]
  omega

theorem rotateC_cost (r : Fin n → Nat) (inC : Fin n → Bool) (nx : Fin n → Option (Fin n))
    (lab : Fin n → Timed (Option (Fin m))) (B : Nat) (hB : ∀ w, (lab w).cost ≤ B) :
    (rotateC R r inC nx lab).cost ≤ n * (B + 16) := by
  have := mkTable_cost n (rotEntryC R r inC nx lab) (B + 15) (fun w => by
    have hw := hB w
    simp only [rotEntryC, bind_cost]
    split
    · simp
    · simp only [bind_cost]
      split
      · simp; omega
      · simp only [bind_cost, singleC_cost]
        split
        · simp; omega
        · simp; omega)
  simpa [rotateC] using this

theorem shiftC_cost (r : Fin n → Nat) (x : Fin n) (js : List (Fin n)) :
    (shiftC R r x js).cost ≤ 4 * js.length + 17 * n := by
  have h1 := zipC_cost js js.tail
  have h2 := constT_cost n (none : Option (Fin n))
  have h3 := assocC_cost (zipC js js.tail).val (constT n none).val
  have h4 : (zipC js js.tail).val.length ≤ js.length := by
    rw [zipC_val, List.length_zip]; omega
  have h5 := mkTable_cost n (shEntryC R r x (assocC (zipC js js.tail).val (constT n none).val).val) 15 (fun i => by
    simp only [shEntryC, bind_cost, tick_cost]
    split
    · simp
    · simp only [bind_cost]
      split
      · simp only [bind_cost, singleC_cost]
        split
        · simp
        · simp
      · simp)
  simp only [shiftC, bind_cost]
  omega

theorem augC_cost (r : Fin n → Nat) (F : Frame n m) {agents : List (Fin n)} (x : Fin n) :
    (augC R r F agents x).cost ≤ 19 * n + 22 * agents.length + 40 := by
  have h1 := lengthC_cost agents
  have h2 := constT_cost n false
  have h3 := walkC_cost (feC R r F) 8 (feC_cost R r F) (agents.length + 1) [x] (wr (constT n false).val x true).val
  have h4 := walkC_length (feC R r F) (agents.length + 1) [x] (wr (constT n false).val x true).val
  simp only [augC, bind_cost, wr_cost, tick_cost, lengthC_val]
  simp only [List.length_cons, List.length_nil, Nat.add_mul] at h3 h4
  split
  · rename_i js heq
    have h5 := shiftC_cost R r x js
    rw [heq] at h4
    simp only [walkLen] at h4
    omega
  · rename_i C heq
    have h5 := cycTabsC_cost C
    have h6 := rotateC_cost R r (cycTabsC C).val.1 (cycTabsC C).val.2 (fun _ => pure none) 0 (fun _ => by simp)
    rw [heq] at h4
    simp only [walkLen] at h4
    simp only [bind_cost]
    omega

theorem sum_map_lin {α : Type} (c d : Nat) (f : α → Nat) : ∀ l : List α,
    (l.map (fun o => c * f o + d)).sum = c * (l.map f).sum + d * l.length
  | [] => by simp
  | x :: l => by
    have := sum_map_lin c d f l
    simp only [List.map_cons, List.sum_cons, List.length_cons, this, Nat.mul_add, Nat.mul_one]
    omega

/-- The buckets of the sources hold at most `|agents|` pair edges, and there are at most `|agents|` sources. -/
theorem srcInfoC_bound (inA : Fin n → Bool) (inG : Fin m → Bool) (r : Fin n → Nat) (F : Frame n m)
    {agents : List (Fin n)} (hag : agents.Nodup) :
    ((srcInfoC R inA inG r F agents).val.srcs.map
        (fun o => ((srcInfoC R inA inG r F agents).val.bk o).length)).sum ≤ agents.length ∧
      (srcInfoC R inA inG r F agents).val.srcs.length ≤ agents.length := by
  have hsub : ((filterC (isSrcC R inA r F) agents).val).Sublist agents := by
    simp only [filterC_val]; exact List.filter_sublist
  have h7 := sum_bucket_le (fun x => (peC R inA inG r F x).val) _ (hsub.nodup hag) agents
  rw [← bucketC_val] at h7
  exact ⟨by simpa [srcInfoC] using h7, by simpa [srcInfoC] using hsub.length_le⟩

theorem improvePredC_cost (r : Fin n → Nat) (F : Frame n m) (ch : Fin n → Option (Fin n × Fin m)) (j : Fin n) :
    (improvePredC R r F ch j).cost ≤ 9 := by
  have := feC_cost R r F j
  simp only [improvePredC, bind_cost]
  split
  · simp
  · omega

theorem improveC_cost (r : Fin n → Nat) (F : Frame n m) {agents : List (Fin n)} (si : SrcInfo n m) (s : Fin n)
    (hb1 : (si.srcs.map (fun o => (si.bk o).length)).sum ≤ agents.length) (hb2 : si.srcs.length ≤ agents.length) :
    (improveC R r F agents si s).cost ≤ m + 22 * n + 32 * agents.length + 40 := by
  have h1 := constT_cost m false
  have h2 := chosenC_cost si.bk si.srcs (constT m false).val
  rw [sum_map_lin 2 3 (fun o => (si.bk o).length)] at h2
  have h2' := chosenC_length si.bk si.srcs (constT m false).val
  have h3 := constT_cost n (none : Option (Fin n × Fin m))
  have h4 := assocC_cost (chosenC si.bk si.srcs (constT m false).val).val (constT n none).val
  have h5 := lengthC_cost agents
  have h6 := constT_cost n false
  have h7 := walkC_cost (improvePredC R r F (assocC (chosenC si.bk si.srcs (constT m false).val).val
    (constT n none).val).val) 9 (improvePredC_cost R r F _) (agents.length + 1) [s] (wr (constT n false).val s true).val
  have h8 := walkC_length (improvePredC R r F (assocC (chosenC si.bk si.srcs (constT m false).val).val
    (constT n none).val).val) (agents.length + 1) [s] (wr (constT n false).val s true).val
  simp only [improveC, bind_cost, wr_cost, tick_cost, lengthC_val]
  simp only [List.length_cons, List.length_nil, Nat.add_mul] at h7 h8
  generalize (walkC (improvePredC R r F (assocC (chosenC si.bk si.srcs (constT m false).val).val
    (constT n none).val).val) (agents.length + 1) [s] (wr (constT n false).val s true).val) = W at h7 h8 ⊢
  have hC : (match W.val with
      | .cycle C => C
      | .path _ => []).length ≤ agents.length + 2 := by
    cases hW : W.val with
    | cycle C =>
      rw [hW] at h8
      simp only [walkLen] at h8
      simp only
      omega
    | path _ => simp
  generalize (match W.val with
      | .cycle C => C
      | .path _ => []) = C at hC ⊢
  have h9 := cycTabsC_cost C
  have h10 := rotateC_cost R r (cycTabsC C).val.1 (cycTabsC C).val.2
    (improveLabC (cycTabsC C).val.2 (assocC (chosenC si.bk si.srcs (constT m false).val).val (constT n none).val).val)
    2 (fun _ => by simp [improveLabC])
  omega

theorem notPairC_cost (r : Fin n → Nat) (i : Fin n) : (notPairC r i).cost = 2 := by
  simp [notPairC]

/-- **One step of the loop costs `O(n + m)`.** -/
theorem stepC_cost (inA : Fin n → Bool) (inG : Fin m → Bool) {agents : List (Fin n)} (hag : agents.Nodup)
    (r : Fin n → Nat) : (stepC R inA inG agents r).cost ≤ 230 * (n + m + 1) := by
  have ha := length_le_of_nodup_fin hag
  have h1 := frameC_cost R agents r
  have h2 := findC_cost (ncTestC R inG r (frameC R agents r).val) 11 agents (fun x _ => by simp)
  simp only [stepC, bind_cost]
  split
  · rename_i x _
    have h3 := augC_cost R r (frameC R agents r).val (agents := agents) x
    simp only [bind_cost, pure_cost]
    omega
  · have h4 := srcInfoC_cost R inA inG r (frameC R agents r).val hag
    have hb := srcInfoC_bound R inA inG r (frameC R agents r).val hag
    have h5 := findC_cost (absorbC R inA r (frameC R agents r).val
      (srcInfoC R inA inG r (frameC R agents r).val agents).val) 15 agents (fun o _ => absorbC_cost R _ _ _ _ o)
    have h6 := findC_cost (notPairC r) 2 agents (fun i _ => by simp [notPairC_cost])
    simp only [bind_cost]
    split
    · simp only [pure_cost]; omega
    · simp only [bind_cost]
      split
      · rename_i s _
        have h7 := improveC_cost R r (frameC R agents r).val
          (srcInfoC R inA inG r (frameC R agents r).val agents).val s hb.1 hb.2
        simp only [bind_cost, pure_cost]
        omega
      · split <;> (simp only [pure_cost]; omega)

/-- **The loop**: at most `fuel` steps, `O(n + m)` each. -/
theorem loopC_cost (inA : Fin n → Bool) (inG : Fin m → Bool) {agents : List (Fin n)} (hag : agents.Nodup) :
    ∀ (fuel : Nat) (r : Fin n → Nat), (loopC R inA inG agents fuel r).cost ≤ fuel * (230 * (n + m + 1) + 1)
  | 0, _ => by simp [loopC]
  | fuel + 1, r => by
    have h1 := stepC_cost R inA inG hag r
    simp only [loopC, bind_cost, tick_cost, Nat.add_mul, Nat.one_mul]
    split
    · simp only [pure_cost]; omega
    · rename_i r' _
      have ih := loopC_cost inA inG hag fuel r'
      omega

theorem draftC_cost : ∀ (l : List (Fin n)) (tk : Fin m → Bool), (draftC R l tk).cost ≤ n + 15 * l.length
  | [], _ => by simpa [draftC] using constT_cost n 0
  | i :: rest, tk => by
    have hl := length_holding (mk3 (R.a i) (R.b i) (R.c i)) i
      (cond (tk (R.a i)) (cond (tk (R.b i)) (cond (tk (R.c i)) 0 1) 2) 3)
    have ih := draftC_cost rest (setAllC true ((mk3 (R.a i) (R.b i) (R.c i) : Ranking (Fin n) (Fin m)).holding i
      (cond (tk (R.a i)) (cond (tk (R.b i)) (cond (tk (R.c i)) 0 1) 2) 3)) tk).val
    simp only [draftC, bind_cost, tick_cost, setAllC_cost, wr_cost, List.length_cons]
    omega

theorem completionC_cost (inA : Fin n → Bool) (inG : Fin m → Bool) (agents : List (Fin n)) (r : Fin n → Nat)
    (o : Fin n) : (completionC R inA inG agents r o).cost ≤ 7 * m + 100 * agents.length := by
  simp only [completionC, bind_cost]
  have h1 := frameC_cost R agents r
  have h2 := filterMapC_cost (fun x => pairLabelC R inA inG r (frameC R agents r).val x o) 33 agents
    (fun x _ => pairLabelC_cost R inA inG r _ x o)
  have h2' := filterMapC_length (fun x => pairLabelC R inA inG r (frameC R agents r).val x o) agents
  generalize filterMapC (fun x => pairLabelC R inA inG r (frameC R agents r).val x o) agents = L at h2 h2' ⊢
  have h3 := constT_cost m false
  have h4 := nubM_cost L.val (constT m false).val
  have h4' := nubM_length L.val (constT m false).val
  have h5 := filterC_cost (isSrcC R inA r (frameC R agents r).val) 12 agents (fun x _ => isSrcC_cost R inA r _ x)
  have h5' : (filterC (isSrcC R inA r (frameC R agents r).val) agents).val.length ≤ agents.length := by
    simp only [filterC_val]; exact List.length_filter_le _ _
  have h6 := eraseC_cost o (filterC (isSrcC R inA r (frameC R agents r).val) agents).val
  have h7 := zipC_cost (nubM L.val (constT m false).val).val.1
    (eraseC o (filterC (isSrcC R inA r (frameC R agents r).val) agents).val).val
  have h7' : (zipC (nubM L.val (constT m false).val).val.1
      (eraseC o (filterC (isSrcC R inA r (frameC R agents r).val) agents).val).val).val.length ≤
      (nubM L.val (constT m false).val).val.1.length := by
    rw [zipC_val, List.length_zip]; omega
  have h8 := constT_cost m (none : Option (Fin n))
  have h9 := assocC_cost (zipC (nubM L.val (constT m false).val).val.1
    (eraseC o (filterC (isSrcC R inA r (frameC R agents r).val) agents).val).val).val (constT m none).val
  generalize assocC (zipC (nubM L.val (constT m false).val).val.1
    (eraseC o (filterC (isSrcC R inA r (frameC R agents r).val) agents).val).val).val (constT m none).val = SL
    at h9 ⊢
  have h10 := mkTable_cost m (fun g => do
    let h ← rd (frameC R agents r).val.hold g
    match h with
    | some i => pure i
    | none => do
      let s ← rd SL.val g
      pure (s.getD o)) 2 (fun g => by
        simp only [bind_cost]
        split <;> simp)
  omega

end costs

end CostCore

open CostCore Timed

/-- The constant of the core's count (`coreC_cost`). -/
def coreK : Nat := 1100

/-- **The counted core.** Membership arrays of the agents and of the goods, the draft, at most `4 |agents| + 1`
steps of the loop, and the completion. -/
def coreC {n m : Nat} (R : Ranking (Fin n) (Fin m)) (agents : List (Fin n)) (goods : List (Fin m)) (d : Fin n) :
    Timed (Fin m → Fin n) := do
  let A0 ← constT n false
  let inA ← setAllC true agents A0
  let G0 ← constT m false
  let inG ← setAllC true goods G0
  let len ← lengthC agents
  tick 2
  let T0 ← constT m false
  let r0 ← draftC R agents T0
  let res ← loopC R inA inG agents (4 * len + 1) r0
  match res with
  | some (o, r) => completionC R inA inG agents r o
  | none => constT m d

/-- The counted core computes the core. -/
theorem coreC_val {n m : Nat} {R : Ranking (Fin n) (Fin m)} {agents : List (Fin n)} {goods : List (Fin m)}
    (d : Fin n) (hWF : R.WF agents goods) (hag : agents.Nodup) (hgd : goods.Nodup) (hne : agents ≠ []) :
    (coreC R agents goods d).val = core R agents goods d := by
  have hA : ∀ i, (setAllC true agents (constT n false).val).val i = decide (i ∈ agents) := by
    intro i; rw [setAllC_val]; by_cases h : i ∈ agents <;> simp [h]
  have hG : ∀ g, (setAllC true goods (constT m false).val).val g = decide (g ∈ goods) := by
    intro g; rw [setAllC_val]; by_cases h : g ∈ goods <;> simp [h]
  have hD : (draftC R agents (constT m false).val).val = draft R agents :=
    draftC_val agents [] _ (fun _ => by simp)
  obtain ⟨hP, hV, _⟩ := draft_valid (R := R) hag
  unfold core
  simp only [coreC, bind_val, lengthC_val]
  rw [hD, loopC_val hWF hag hgd hne hA hG _ _ hP hV]
  cases loop R agents goods (4 * agents.length + 1) (draft R agents) with
  | some p =>
    obtain ⟨o, r⟩ := p
    exact completionC_val hA hG r o
  | none => simp

/-- The count of the core: `O((|agents| + 1)(n + m + 1))`, for any duplicate-free lists of agents and goods. -/
theorem coreC_cost {n m : Nat} {R : Ranking (Fin n) (Fin m)} {agents : List (Fin n)} {goods : List (Fin m)}
    (d : Fin n) (hag : agents.Nodup) (hgd : goods.Nodup) :
    (coreC R agents goods d).cost ≤ coreK * (agents.length + 1) * (n + m + 1) := by
  have ha := length_le_of_nodup_fin hag
  have hg := length_le_of_nodup_fin hgd
  have h1 := constT_cost n false
  have h2 := constT_cost m false
  have h3 := draftC_cost R agents (constT m false).val
  have h4 := loopC_cost R (setAllC true agents (constT n false).val).val (setAllC true goods (constT m false).val).val
    hag (4 * agents.length + 1) (draftC R agents (constT m false).val).val
  have e1 : (4 * agents.length + 1) * (230 * (n + m + 1) + 1) =
      920 * (agents.length * (n + m + 1)) + 4 * agents.length + 230 * (n + m + 1) + 1 := by
    grind
  have e2 : coreK * (agents.length + 1) * (n + m + 1) =
      coreK * (agents.length * (n + m + 1)) + coreK * (n + m + 1) := by
    grind
  have e3 : agents.length ≤ agents.length * (n + m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [e1] at h4
  rw [e2]
  simp only [coreC, bind_cost, setAllC_cost, lengthC_cost, lengthC_val, tick_cost, coreK]
  split
  · rename_i o r _
    have h5 := completionC_cost R (setAllC true agents (constT n false).val).val
      (setAllC true goods (constT m false).val).val agents r o
    omega
  · have h5 := constT_cost m d
    omega

end EFX

/-! ## Axiom certificates (audited by `check.sh`) -/

#print axioms EFX.CostCore.stepC_val
#print axioms EFX.CostCore.stepC_cost
#print axioms EFX.coreC_val
#print axioms EFX.coreC_cost
