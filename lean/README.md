# Lean formalization

The Lean 4 formalization of the short paper `paper/k3-short/` (EFX₀ when every agent values at most three goods),
in core Lean 4. It follows the paper section by section and uses the paper's names: partial allocations and ranks,
the pool, `Prefers`, envy edges, sources, validity, condition (NC), pair edges and their labels, "can absorb",
the completion, exchange cycles, rotation, augmenting paths.

The formalization of the longer version `paper/k3-simple/` is kept, unchanged and still checked, in
`archive/lean-k3-simple/`.

- **Core Lean only**: no Mathlib and no other packages (`lakefile.toml` has no `require`).
- **No `sorry`**: the word may not appear in any source file, and the build must be free of errors and warnings.
- **Standard axioms only**: every declaration of the library depends only on `propext`, `Classical.choice`
  and `Quot.sound`. This rules out unfinished proofs, `native_decide` and new axioms.

Toolchain: `leanprover/lean4:v4.34.0`, pinned in `lean-toolchain`.

## Build and audit

    cd lean && ./check.sh

The script fails if any source file contains the word `sorry`, if any source file or `lakefile.toml` uses a debug
option, metaprogramming or unsafe code, if the project has a dependency, if the build reports an error or a
warning, if any `#print axioms` certificate lists an axiom other than the three standard ones, if the number of
certificates differs from the number of `#print axioms` commands, if any declaration of the library depends on
another axiom (`CheckAxioms.lean`), or if Lean's replay checker `lake env leanchecker --fresh EFX` rejects the
library. On success the last line is `CHECK PASSED: … audited statements, … theorems, standard axioms only`.
CI runs it on every push and pull request.

## The paper's results

| Paper | Lean | File |
|---|---|---|
| Lemma 1 (peeling) | `EFX.peeling` | `EFX/CoreCase.lean` (cases `EFX.peel`, `EFX.peelEmpty` in `EFX/Peeling.lean`) |
| The core case (Section 2) | `EFX.core_case` | `EFX/CoreCase.lean` |
| Definition 1 (partial allocations), pool, potential | `EFX.IsPartial`, `EFX.pool`, `EFX.potential` | `EFX/Partial.lean` |
| Definition 2 (envy graph) | `EFX.Prefers`, `EFX.EnvyEdge`, `EFX.IsSource`, `EFX.Valid` | `EFX/Partial.lean` |
| Lemma 2 (draft) | `EFX.draft_valid` | `EFX/Partial.lean` |
| Lemma 3 (monotonicity) | `EFX.monotonicity` | `EFX/Partial.lean` |
| (NC), Definition 3 (pair edges), Definition 4 (`H_o`, can absorb, completion) | `EFX.NC`, `EFX.PairEdge`, `EFX.labelsInto`, `EFX.CanAbsorb`, `EFX.completion` | `EFX/Completion.lean` |
| Theorem 2 (completion) | `EFX.completion_efx0` | `EFX/Completion.lean` |
| Definition 5 (exchange cycles), rotating | `EFX.IsExchangeCycle`, `EFX.rotate` | `EFX/Exchanges.lean` |
| Lemma 4 (augmenting path) | `EFX.augmentingPath` | `EFX/Exchanges.lean` |
| Lemma 5 (rotation) | `EFX.rotation` | `EFX/Exchanges.lean` |
| Theorem 3 (improvement) | `EFX.improvement` | `EFX/Exchanges.lean` |
| The algorithm (Section 6) | `EFX.run`, `EFX.core`, `EFX.step`, `EFX.loop`, `EFX.algorithm` | `EFX/Algorithm.lean` |
| Theorem 1 (existence, the algorithm) | `EFX.main`, `EFX.efx0_exists` (model), `EFX.run_correct` (lists) | `EFX/Algorithm.lean` |
| At most `4n` exchanges | `EFX.coreExchanges_le` | `EFX/Algorithm.lean` |
| The example of Appendix A | `EFX.example_output` (computed by the kernel) | `EFX/Algorithm.lean` |
| Theorem 1 for real values | `EFX.main_ordered`: the algorithm run directly on the values (`EFX.algorithmO`) is EFX₀ | `EFX/Real.lean` (the algorithm: `EFX/Ordered.lean`) |
| The algorithm makes the same decisions on real values as on natural-number values with the same comparisons | `EFX.algorithmO_eq` | `EFX/Ordered.lean` |
| Running time `O(n(n + m))` (Theorem 1, Section 6) | `EFX.running_time` (natural-number values) and `EFX.running_time_ordered` (real values): a counted program returns the algorithm's allocation after at most `1130 (n + 1)(n + m + 1)` counted operations | `EFX/CostRun.lean` (the core: `EFX/CostCore.lean`) |

Where the paper's proof does not use a hypothesis, the Lean statement leaves it out, so the Lean result is slightly
stronger: Lemma 3 does not need the first allocation to be valid; Lemmas 2, 4 and 5 and Theorem 3 do not need the
ranking to be well formed (three distinct goods per agent); and Theorem 3 needs neither validity nor (NC).

The paper's cycle `w₀ → ⋯ → w_{k-1} → w₀` is a list `C` with the cyclic successor `cnext C`; Definition 5 in Lean
allows any permutation of `C`, so Lemma 5 covers a union of disjoint cycles.

## Trusted base

The definitions a reader must accept are in `EFX/Model.lean` (about 50 lines): an instance (`Inst`: `n` agents,
`m` goods, natural-number values `v`), an allocation as an owner map `Fin m → Fin n` (every good goes to an agent,
so allocations are complete), `EFX0`, and the number of relevant goods. The main theorem is

    theorem main (I : Inst) (hn : 0 < I.n) (h : ∀ i, numRelevant I i ≤ 3) : I.EFX0 (algorithm I hn)

and `main_ordered` (`EFX/Real.lean`) is the same statement for values in any ordered type (for instance nonnegative
reals, with the model of `EFX/RealValues.lean`), for the algorithm `algorithmO` that makes every decision by
comparing the values themselves.

## Files

| File | Contents |
|---|---|
| `EFX/Model.lean` | The model (trusted base). |
| `EFX/Lists.lean`, `EFX/Bridge.lean` | Allocations over explicit lists of agents and goods, and their agreement with the model. |
| `EFX/Peeling.lean` | The proof of Lemma 1. |
| `EFX/CoreCase.lean` | Section 2: Lemma 1 in the paper's form, the peeling rule, the core case. |
| `EFX/Partial.lean` | Section 3. |
| `EFX/Completion.lean` | Section 4. |
| `EFX/Exchanges.lean` | Section 5. |
| `EFX/Algorithm.lean` | Section 6: the algorithm, Theorem 1, the bound on exchanges, the example. |
| `EFX/RealValues.lean` | Values in an ordered type, and natural-number values that answer the same comparisons. |
| `EFX/Ordered.lean` | The algorithm on values in an ordered type, with a comparison oracle, and `algorithmO_eq`. |
| `EFX/Real.lean` | Theorem 1 on values in an ordered type. |
| `EFX/Timed.lean` | A cost monad for counted programs. |
| `EFX/CostCore.lean` | The counted core (draft, loop, completion): `O(n + m)` per iteration, with tables of holders, first preferrers, pair edges by source and the sizes of all `H_o`. |
| `EFX/CostRun.lean` | The counted algorithm on values in an ordered type: relevant goods once, peeling in `O(n + m)` per round, the ranking, the core; `EFX.running_time_ordered`, and `EFX.running_time` as the case of natural numbers. |

**Conventions.** The running time follows the usual convention of formal proofs about running time: the counted
programs are written in a cost monad (`EFX/Timed.lean`) and charge one unit for each elementary operation of a
unit-cost random-access machine (a list cell visited, a comparison or addition of two values or numbers, a read or
write of an array entry; see the module docstring of `EFX/CostCore.lean`), and Lean proves that their value is the
algorithm's output and that the total charge is at most `1130 (n + 1)(n + m + 1)`. That the charges are placed on
every operation is checked by reading the counted programs. On real values every comparison is one call of the
comparison oracle. Core Lean has no real numbers, so the results are proved for every type of values satisfying the
axioms of `OrderedValue` (`EFX/RealValues.lean`); that the nonnegative reals satisfy them is the textbook fact that
they form a totally ordered cancellative commutative monoid.
