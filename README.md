# The Lauret–Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Paper (v3, December 20, 2026)

- **Paper (v3, 26 pages, 4 figures):** [paper/Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v3.pdf](paper/Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v3.pdf)
- **Public LaTeX source (v3):** [tex/Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v3.tex](tex/Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v3.tex)
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24886958
- **Zenodo (v3):** https://doi.org/10.5281/zenodo.25457735
- **Hexagon Math:** https://hexagonmath.org/2612.00642
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/tree/main/timestamps)

Version v3 standardizes the front-page Lean verification wording and public chronology; the mathematics and Lean 4 formalization are unchanged.

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-06-000082` v1):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000082&version=1
  - Registers the 7 unconditional declarations of Theorems 1.1 (n ≥ 3 and n = 1) and 1.2 (φ(q) ≤ 8 classification and q ∈ {16, 20} sharpness) on tag [`v2.01`](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/tree/v2.01/lean), proved in Lean 4.35.0 (`module` mode) from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `native_decide`, and zero `sorry` in `lean/LauretLinowitz/` and `lean/RegistrySolution.lean`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `LauretLinowitz`, Mathlib `v4.35.0`; tagged [`v2.00`](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/tree/v2.00/lean)): all 32 mapped declarations (31 unconditional plus 1 explicitly parameterized combination with Ikeda–Yamamoto 1979 / Yamamoto 1980 for n = 2), Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts. Start with [lean/README.md](lean/README.md).
- **[comparator/](comparator/)** — standalone 32-target full-library `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and instructions. See [comparator/README.md](comparator/README.md).

## What is in this repository

- `paper/` — frozen PDF of the paper (`Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v3.pdf`, v3, 26 pages).
- `tex/` — public LaTeX source for the paper (v3).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair, and verification scripts.
- `comparator/` — full 32-target `lake comparator` challenge and configuration.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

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

- **Paper PDF and LaTeX source (`paper/`, `tex/`):** Copyright (C) Dave Goel 2026–present. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (41 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:40:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
