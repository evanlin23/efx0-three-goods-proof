# Short paper: EFX₀ when every agent values at most three goods

`main.tex` → `main.pdf` (10 pages: the body and acknowledgments on 8, then the references and Appendices A–B) is the short version of `../k3-simple/main.pdf`. It
proves the same theorem with the same algorithm. Three things changed:

- It uses the standard vocabulary of the EFX literature in place of the paper's own: partial allocation, **pool**,
  **envy graph**, **sources** (unenvied agents), and rotating bundles along cycles.
- It removes notions that the standard ones make unnecessary. Blockers and the finishing test merge into pair edges,
  and chains become augmenting paths in the envy graph.
- It drops the appendices (the worked example, the size of rings, the limits of the shape, the related-work table and
  the verification details) and the claim that at most one bundle has more than two goods, which the proof still uses
  internally. The longer version keeps all of them.

The case of four goods per agent appears only as an open problem.

## Old name → new name

| `k3-simple` (and its archived Lean files) | `k3-short` (and `lean/`) |
|---|---|
| state | partial allocation |
| leftover goods `J` (Lean: junk) | pool `P` |
| score (Lean: utility) | rank; total score Φ = potential |
| `i` wants `g` (Lean: needs) | `i` prefers `g` |
| want arrow (Lean: need arc, reversed) | envy edge (envy graph of Lipton et al.) |
| free agent | source (unenvied agent outside `U`) |
| blocker of `o`, leftover good `h_x` (Lean: exposed, protecting good) | tail and label of a pair edge into `o` (under (NC)) |
| pair arrow (Lean: exposure arc, reversed) | pair edge |
| `o` can finish; Lemma "finishing test" (Lean: valid absorber) | `o` can absorb the pool: #H_o ≤ #S − 1 |
| ring (Lean: need cycle, exchange cycle) | exchange cycle; rotating it |
| chain (Lean: pair chain) | augmenting path |
| Improvement Lemma | Theorem 3 (improvement) |
| Theorem soundness + Lemma finishing test | Theorem 2 (completion) |
| Draft and Exchange (DE) | the algorithm of §6 (same loop: path, absorb, cycle) |

## Checks

- `examples/check_short.py`, written from this text, implements the algorithm as stated here and asserts every
  invariant the text claims (validity, the potential, at most 4n exchanges, the premises of Theorem 3). Run from the
  repository root:

      python3 paper/k3-short/examples/check_short.py 20000

  It checks EFX₀ by the raw definition in exact arithmetic on:
  - the example of Appendix A;
  - the six-agent example of the longer version, whose output it reproduces;
  - 20,000 random instances;
  - 20,000 core instances with heavy contention.

  Output: `examples/check_output.txt`. Exit status 0 iff all checks pass.
- The Lean formalization `lean/` was rewritten from scratch to follow this paper section by section, with this
  paper's names; `lean/README.md` maps every result to its theorem. The Lean names in the table above are those of
  the archived formalization of `k3-simple` (`archive/lean-k3-simple/`).

Sources: `main.tex` holds the preamble, the agreed notation, the fixed labels and who owns which file, and inputs
one file per section from `sections/` (`00-abstract.tex` to `08-open-problem.tex`, `acknowledgments.tex`), the
appendices from `appendix/` (`a-example.tex`, `b-lean-theorems.tex`) and the TikZ figure from `figures/example.tex`.
Each file names its owner in its first lines.

Build: `pdflatex main && bibtex main && pdflatex main && pdflatex main` (TeX Live with `texlive-latex-extra`).
