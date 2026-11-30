import EFX.Ordered

/-!
# Real values

The paper's values are nonnegative reals. Core Lean has no reals, so `EFX/RealValues.lean` works with any type of
values `V` with `0`, `+` and a total order satisfying the axioms of `OrderedValue` (they hold in `ℝ≥0`, `ℚ≥0`,
`ℕ`, `ℝ`, `ℚ` and `ℤ`), and proves that if every agent values at most three goods, there are natural-number
values with the same relevant goods and the same answer to every comparison of two subset sums
(`EFX.nat_values_exist`). EFX₀ depends only on such comparisons (`EFX.efx0_iff_of_agree`).

The algorithm runs directly on the values (`EFX.algorithmO`, `EFX/Ordered.lean`): every decision asks a comparison
oracle `le : V → V → Bool`, and it makes the same decisions as the algorithm on those natural-number values
(`EFX.algorithmO_eq`).

- `main_ordered` (**Theorem 1 on ordered values**): for every instance with `n ≥ 1` agents, nonnegative values in
  `V` and at most three relevant goods per agent, and every correct oracle (`le x y = true ↔ x ≤ y`), the
  algorithm run on the values, `algorithmO le I hn`, is EFX₀.
- `efx0_exists_ordered`: such an instance has an EFX₀ allocation.
-/

set_option autoImplicit false

namespace EFX

/-- **Theorem 1 on ordered values** (for instance nonnegative reals): with a correct comparison oracle, the algorithm
run on the values returns an EFX₀ allocation. -/
theorem main_ordered {V : Type} [OrderedValue V] (le : V → V → Bool) (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (I : OInst V) (hn : 0 < I.n) (hv : ∀ i g, 0 ≤ I.v i g) (h : ∀ i, I.numRelevant i ≤ 3) :
    I.EFX0 (algorithmO le I hn) := by
  obtain ⟨w, -, hw⟩ := nat_values_exist I hv h
  rw [algorithmO_eq le hle I hn w hw, efx0_iff_of_agree I w hw]
  exact main ⟨I.n, I.m, w⟩ hn (fun i => by rw [numRelevant_eq_of_agree I w hw i]; exact h i)

/-- **Theorem 1 on ordered values** (existence). -/
theorem efx0_exists_ordered {V : Type} [OrderedValue V] (I : OInst V) (hn : 0 < I.n) (hv : ∀ i g, 0 ≤ I.v i g)
    (h : ∀ i, I.numRelevant i ≤ 3) : ∃ X : I.Alloc, I.EFX0 X := by
  classical
  exact ⟨algorithmO (fun x y => decide (x ≤ y)) I hn,
    main_ordered _ (fun _ _ => decide_eq_true_iff) I hn hv h⟩

end EFX

#print axioms EFX.main_ordered
#print axioms EFX.efx0_exists_ordered
