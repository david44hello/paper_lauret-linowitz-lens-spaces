# Audit Notes

## 1. Paper Reference

- **Title:** *The Lauret--Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True*
- **Text version:** `v4` (26 pages)
- **Zenodo (all versions):** `https://doi.org/10.5281/zenodo.24886958`
- **Zenodo (v4):** `https://doi.org/10.5281/zenodo.25550739`
- **Public repository:** `https://github.com/david44hello/paper_lauret-linowitz-lens-spaces`

## 2. Two Published Criteria Used as Definitions, and Claim Coverage

Two published theorems enter as definitions and are not proved in Lean: `Isometric` (Lauret and Linowitz 2024, Proposition 2.3, eq. (1.1)) and `Isospectral` (Ikeda and Yamamoto 1979, Theorem 3.2, eq. (2.1)). From those two definitions on, nothing is assumed.

`CLAIM_MAP.tsv` lists 34 rows:
- **32 rows `PROVED`:** 32 statements for the numbered theorems, lemmas and remarks and the named proof steps of Sections 1--6, of Remark 6.4 only two facts (`C01`--`C32`), including the all-dimension conclusion `C05` (`LauretLinowitz.Paper.thm_1_1_all_dim`, $\lim_{x \to \infty} \mathcal{U}_n(x) = 1$ for every $n \ge 1$), proved from the two published criteria above and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone.
- **2 rows `NOT_COUNTED`:** Conjecture 7.1 (`C33`) and the open question of Section 7 on infinite rigid families in dimension 5 (`C34`).

Not formalized: the two published criteria themselves, the words in Theorem 1.2 that n = 5 is the smallest n with such a pair (cited from Lauret and Linowitz 2024, Table 2), Remark 6.4 except for gcd(rt, q) = rt >= sqrt(q) with q = r^2 t, the open Conjecture 7.1 and the other statements of Section 7, and the tables and figures.

## 3. Statement-Fidelity & Definition Notes

- **Isometry & spectral equivalence (`Defs/LensSpace.lean`):** `Isometric` matches eq. (1.1) (`[LL24, Prop. 2.3]`; not proved in Lean), and `Isospectral` defines equality of the Ikeda--Yamamoto rational generating function eq. (2.1) (`[IY79, Thm. 3.2]`; not proved in Lean) on $\{z \in \mathbb{C} : z^q \neq 1\}$, avoiding division-by-zero junk values at poles.
- **Uniformity of thresholds:** In `thm_4_3_band_ladder`, `thm_4_4_inverse_kill`, `thm_5_1_reconstruction`, and `thm_6_3_bad_density`, the threshold $q_0(n, \kappa)$, $q_1(n, \kappa)$, or $q_2(n, \kappa)$ is quantified outside $\alpha > 0$ (uniform across all $\alpha > 0$ with $\alpha + 2\kappa < 1/5$), matching the printed paper's uniformity statements.
- **Statement hygiene:** Every statement signature in `LauretLinowitz/Paper/Statements.lean` and `RegistryChallenge.lean` uses kernel proof terms (e.g., `finZeroOfThreeLe`, `finOneOfThreeLe`) without tactic-generated `_proof_` or `_private` constants in statement types.
- **Proof-method notes:**
  - Theorem 4.3 (`BandLadder.lean`) uses an elementary Chebyshev quarter-band prime lower bound (`FejerAndPrimes.lean`, built on `Mathlib.NumberTheory.Chebyshev`) in place of Rosser--Schoenfeld `[RS62, Cor. 1]`.
  - Theorem 4.4 (`InverseKill.lean`) uses the elementary telescoping bound $q/\varphi(q) \le \omega(q) + 1$ and an elementary proof of Wigert's divisor bound $\tau(q) \ll_\varepsilon q^\varepsilon$ (`FejerAndPrimes.lean`) in place of Rosser--Schoenfeld `[RS62, Thm. 15]`.
  - Section 3.2 (`SmallTotient1530.lean`) works directly in the degree-4 real cyclotomic subring $R_{15} \cong \mathbb{Z}[2\cos(2\pi/15)]$ with its residue homomorphism to $\mathbb{F}_9$ and reversed-order Galois embeddings, proving the identical statement `sec_3_2_q15_q30`.
  - Dimension 3 (`n = 2`, `Dim3Cotangent.lean`, `Dim3Bridge.lean`, `Dim3YamamotoSetup.lean`, `Dim3Yamamoto.lean`) proves 3-dimensional lens-space spectral uniqueness directly from Mathlib (`dim3_spectral_uniqueness_proved`) following Ikeda--Yamamoto (1979) and Yamamoto (1980): rational cotangent independence via cyclotomic Galois theory and Dirichlet $L(1, \chi) \neq 0$, the exact generating-function identity for $G_p(z)$, double- and simple-pole residue extraction, CRT multiplier construction, and the exhaustive Case 1 / Case 2 / Case 3 congruence analysis.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
