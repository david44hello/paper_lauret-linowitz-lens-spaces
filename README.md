# The Lauret--Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.01`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDF and LaTeX source lives on `main` and at the link below).

## Paper

- **Article:** *The Lauret--Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True*
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24886958

## What is in this repository

- [lean/](lean/) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization of all 32 mapped mathematical claims in the paper, with zero custom Lean axioms, zero `native_decide`, and zero proof holes in `lean/LauretLinowitz/` or `lean/RegistrySolution.lean`:
  - **Palomar Registry 7-target unconditional challenge ([lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), `230` lines / `9.8` KiB, vs [lean/RegistrySolution.lean](lean/RegistrySolution.lean), [lean/comparator.json](lean/comparator.json)):** compares all seven unconditional main declarations of Theorems 1.1 ($n \ge 3$ and $n = 1$) and 1.2 ($\varphi(q) \le 8$, including sharpness at $q \in \{16, 20\}$) from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero external mathematical hypotheses.
  - **Companion 32-target full library (`lean/LauretLinowitz/Paper/Statements.lean` and [comparator/](comparator/)):** proves **31 of 32 mapped declarations** unconditionally (including all supporting theorems, lemmas, and named proof steps in Sections 2--6) plus **1 of 32 mapped declarations** (`thm_1_1_all_dim_given_dim3`) establishing the parenthetical all-dimension conclusion $\lim_{x \to \infty} \mathcal{U}_n(x) = 1$ for every $n \ge 1$ given 3-dimensional spectral uniqueness ($n = 2$, Ikeda--Yamamoto 1979 and Yamamoto 1980) as an explicit named `Prop` hypothesis.
  - Includes the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map ([lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv)), audit notes ([lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md)), kernel axiom report ([lean/AUDIT.md](lean/AUDIT.md)), metadata ([lean/formalization.yaml](lean/formalization.yaml)), and verification script ([lean/scripts/check.sh](lean/scripts/check.sh)).
- [comparator/](comparator/) — companion 32-target `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 32 declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
