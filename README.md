# The Lauret–Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Paper (v4)

- **Paper (v4, 26 pages, 4 figures):** [paper/Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4.pdf](paper/Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4.pdf)
- **Public LaTeX source (v4):** [tex/Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4.tex](tex/Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4.tex)
- **Permanent record:** https://mathpreprints.org/BTNBN.LUCMM
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24886958
- **Zenodo (v4):** https://doi.org/10.5281/zenodo.25550739
- **Hexagon Math:** https://hexagonmath.org/2612.00642
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/tree/main/timestamps)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorem 1.1 for every n ≥ 1, with the three-dimensional case n = 2 of Ikeda and Yamamoto (1979) and Yamamoto (1980), Theorem 1.2, Lemmas 2.1, 4.1, 4.2, 6.1 and 6.2, Equation (2.6), the results of Section 3, and Theorems 4.3, 4.4, 5.1 and 6.3 are proved in Lean, with no step of this paper assumed. Two published criteria enter as definitions and are not formalized in Lean: isometry by (1.1) (Lauret and Linowitz 2024, Proposition 2.3), and isospectrality as equality of the generating functions (2.1) (Ikeda and Yamamoto 1979, Theorem 3.2). In Theorem 6.3 the constant may also depend on α and κ. Not formalized: that n = 5 is minimal in Theorem 1.2 (cited from Lauret and Linowitz 2024, Table 2), Remark 6.4 except for gcd(rt, q) = rt ≥ √q with q = r²t, Section 7, and the tables and figures.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000082&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lauret-linowitz-lens-spaces/

## What is in this repository

- `paper/` — frozen PDF of the paper (`Goel_the_lauret_linowitz_2024_spectral_uniqueness_conjecture_for_lens_spaces_is_true_v4.pdf`, v4, 26 pages).
- `tex/` — public LaTeX source for the paper (v4).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair, and verification scripts.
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
- **Lean 4 formalization and repository code (`lean/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (41 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:40:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:39:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
