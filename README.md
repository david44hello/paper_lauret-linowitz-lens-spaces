# The Lauret–Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True

Author: Dave Goel

## Paper (v2.01, December 6, 2026)

- **Standalone focused paper (v2.01, 26 pages, 4 figures):** [paper/lauret_linowitz_lens_spaces_v2.01.pdf](paper/lauret_linowitz_lens_spaces_v2.01.pdf)
- **Public LaTeX source (v2.01):** [tex/main.tex](tex/main.tex)
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24886958
- **Zenodo (v2.01):** https://doi.org/10.5281/zenodo.24912656
- **Hexagon Math:** https://hexagonmath.org/2612.00642

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-06-000082` v1, automated review: no blocking problems identified):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000082&version=1
  - Registers the 7 flagship unconditional declarations of Theorems 1.1 ($n \ge 3$ and $n = 1$) and 1.2 ($\varphi(q) \le 8$ classification and $q \in \{16, 20\}$ sharpness), proved in Lean 4.35.0 (`module` mode) from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `native_decide`, and zero `sorry` in `lean/LauretLinowitz/` and `lean/RegistrySolution.lean`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `LauretLinowitz`, Mathlib `v4.35.0`; tagged [`v2.00`](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/tree/v2.00/lean)): all 32 mapped declarations (31 unconditional plus 1 explicitly parameterized combination with Ikeda–Yamamoto 1979 / Yamamoto 1980 for $n = 2$), Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — standalone 32-target full-library `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and instructions. See [comparator/README.md](comparator/README.md).

## What is in this repository

- `paper/` — frozen PDF of the paper (`lauret_linowitz_lens_spaces_v2.01.pdf`).
- `tex/` — public LaTeX source for the paper.
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair, and verification scripts.
- `comparator/` — full 32-target `lake comparator` challenge and configuration.

## How to verify

Install elan, Git, Bash, and Python 3. From `lean/` run:

```sh
cd lean
bash scripts/check.sh
```

On success the last line reads:

```text
PASS Build, source scan and mapped declaration audit.
```

## Licensing

- **Paper PDF and LaTeX source (`paper/`, `tex/`):** Copyright (C) Dave Goel 2026--now. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
