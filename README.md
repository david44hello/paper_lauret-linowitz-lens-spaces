# The Lauret–Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True

Author: Dave Goel

This branch (`palomar/v4.01`) contains the Lean 4 formalization of version 4 of the paper (the full repository including the paper PDF and LaTeX source lives on `main` and at the links below).

## Paper (v4)

- **Article:** *The Lauret–Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True* (version 4)
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24886958
  - Zenodo (v4): https://doi.org/10.5281/zenodo.25550739

## What is proved here

Two published theorems enter as definitions and are not proved in Lean: two lens spaces `L(q; s)` and `L(q; t)` are called isometric if a permutation, signs, and a common unit take one tuple to the other (Lauret and Linowitz 2024, Proposition 2.3), and isospectral if their rational generating functions agree for all `z ∈ ℂ` with `z^q ≠ 1` (Ikeda and Yamamoto 1979, Theorem 3.2). From there on nothing is assumed.

- [lean/](lean/) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization of Theorems 1.1 and 1.2 and 32 statements for the numbered theorems, lemmas and remarks of Sections 1–6 of the paper (of Remark 6.4 only two facts) (including 3-dimensional spectral uniqueness `n = 2`, following Ikeda–Yamamoto 1979 and Yamamoto 1980), proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with no custom Lean axioms and no `native_decide`. See [lean/README.md](lean/README.md) for the directory guide and build instructions.

## License

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
