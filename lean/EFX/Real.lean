import EFX.Algorithm
import EFX.RealValues

/-!
# Real values

The paper's values are nonnegative reals. Core Lean has no reals, so `EFX/RealValues.lean` works with any type of
values `V` with `0`, `+` and a total order satisfying the axioms of `OrderedValue` (they hold in `ℝ≥0`, `ℚ≥0`,
`ℕ`, `ℝ`, `ℚ` and `ℤ`), and proves that if every agent values at most three goods, there are natural-number
values with the same relevant goods and the same answer to every comparison of two subset sums
(`EFX.nat_values_exist`). EFX₀
depends only on such comparisons (`EFX.efx0_iff_of_agree`).

- `main_ordered` (**Theorem 1 on ordered values**): every instance with `n ≥ 1` agents, nonnegative values in `V`
  and at most three relevant goods per agent has an EFX₀ allocation: the algorithm's output on the natural-number
  values of `EFX.nat_values_exist`.
-/

set_option autoImplicit false

namespace EFX

/-- **Theorem 1 on ordered values** (for instance nonnegative reals). -/
theorem main_ordered {V : Type} [OrderedValue V] (I : OInst V) (hn : 0 < I.n) (hv : ∀ i g, 0 ≤ I.v i g)
    (h : ∀ i, I.numRelevant i ≤ 3) : ∃ X : I.Alloc, I.EFX0 X := by
  obtain ⟨w, -, hw⟩ := nat_values_exist I hv h
  refine ⟨algorithm ⟨I.n, I.m, w⟩ hn, (efx0_iff_of_agree I w hw _).mpr ?_⟩
  exact main ⟨I.n, I.m, w⟩ hn (fun i => by rw [numRelevant_eq_of_agree I w hw i]; exact h i)

end EFX

#print axioms EFX.main_ordered
