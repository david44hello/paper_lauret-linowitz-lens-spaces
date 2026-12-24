<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-06-000082](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000082&version=2).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no cited results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lauret-linowitz-lens-spaces/
<!-- LIVE-LINKS-END -->

# The Lauret--Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces).

Two published theorems enter as definitions and are not proved here: two lens spaces `L(q; s)` and `L(q; t)` are called isometric if a permutation, signs, and a common unit take one tuple to the other (Lauret and Linowitz 2024, Proposition 2.3), and isospectral if their rational generating functions agree for all `z ∈ ℂ` with `z^q ≠ 1` (Ikeda and Yamamoto 1979, Theorem 3.2). From there on nothing is assumed.

This directory provides a Lean 4 (`v4.35.0`, `module` mode) formalization of version 4 of the paper:

- **Theorems 1.1 and 1.2** (the eight main statements: the `x^{-1/6 + δ}` and `x^{-1/7}` bounds for `1 - U_n(x)` with `n ≥ 3`, where `U_n(x)` is the share of the isometry classes of the orders `1 ≤ q ≤ x` that are determined by their spectrum, the limit `U_n(x) → 1` for `n ≥ 3` and for every `n ≥ 1`, the identity `U_1(x) = 1` for `x ≥ 1`, the sharp `φ(q) ≤ 8` all-dimension classification, and the `n = 5` isospectral non-isometric pairs at `q = 16` and `q = 20`). The `n = 2` (3-dimensional) theorem of Ikeda--Yamamoto (1979) and Yamamoto (1980) is proved here in `Dim3Cotangent.lean`--`Dim3Yamamoto.lean`.
- **32 statements for the numbered theorems, lemmas and remarks and the named proof steps of Sections 1--6** (`LauretLinowitz/Paper/Statements.lean`, of Remark 6.4 only two facts), proved from the two published criteria and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with no custom Lean axioms and no `native_decide`.

Not formalized: the two published criteria themselves, the words in Theorem 1.2 that n = 5 is the smallest n with such a pair (cited from Lauret and Linowitz 2024, Table 2), Remark 6.4 except for gcd(rt, q) = rt >= sqrt(q) with q = r^2 t, the open Conjecture 7.1 and the other statements of Section 7, and the tables and figures.

The [guide](WHAT_TO_READ.md) documents the exact scope of every mapped statement, the two background criteria, and the proof routes.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
