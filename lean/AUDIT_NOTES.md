# Audit Notes

## 1. Frozen Paper Reference

- **Title:** *The Lauret--Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True*
- **Text version:** `v1.01` (standalone Focused edition, 26 pages)
- **Frozen PDF MD5:** `484e6d30105141ddfd27bcf9b2e7071b`
- **Frozen `main.tex` MD5:** `f8a3a2da175e0d9f489e405fcb66894d`
- **Public repository:** `https://github.com/david44hello/paper_lauret-linowitz-lens-spaces`

## 2. Claim Coverage Summary

`CLAIM_MAP.tsv` lists 34 rows:
- **31 rows `PROVED` (unconditional):** every numbered theorem, lemma, remark, and named proof step in Sections 1--6 except the parenthetical $n = 2$ combination in Theorem 1.1 (`C01`--`C04`, `C06`--`C32`), proved solely from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external hypotheses.
- **1 row `PROVED-GIVEN`:** `C05` (`LauretLinowitz.Paper.thm_1_1_all_dim_given_dim3`), proving $\lim_{x \to \infty} \mathcal{U}_n(x) = 1$ for every $n \ge 1$ given 3-dimensional spectral uniqueness ($n = 2$, Ikeda--Yamamoto 1979 and Yamamoto 1980) as an explicit named `Prop` hypothesis `h_dim3`.
- **2 rows `NOT_COUNTED`:** Conjectures 7.1 and 7.2 (`C33`, `C34`), which are open conjectures.

## 3. Statement-Fidelity & Definition Audit Notes

- **Isometry & spectral equivalence (`Defs/LensSpace.lean`):** `Isometric` matches eq. (1.1) verbatim (`[LL24, Prop. 2.3]`), and `Isospectral` defines equality of the Ikeda--Yamamoto rational generating function eq. (2.1) (`[IY79, Thm. 3.2]`) on $\{z \in \mathbb{C} : z^q \neq 1\}$, avoiding division-by-zero junk values at poles.
- **Uniformity of thresholds:** In `thm_4_3_band_ladder`, `thm_4_4_inverse_kill`, `thm_5_1_reconstruction`, and `thm_6_3_bad_density`, the threshold $q_0(n, \kappa)$, $q_1(n, \kappa)$, or $q_2(n, \kappa)$ is quantified outside $\alpha > 0$ (uniform across all $\alpha > 0$ with $\alpha + 2\kappa < 1/5$), matching the printed paper's uniformity statements.
- **Comparator hygiene:** Every statement signature in `LauretLinowitz/Paper/Statements.lean` and `comparator/Challenge.lean` uses pure kernel proof terms (e.g., `finZeroOfThreeLe`, `finOneOfThreeLe`) with zero tactic-generated `_proof_` or `_private` constants in statement types.
- **Proof-method notes:**
  - Theorem 4.3 (`BandLadder.lean`) uses an elementary Chebyshev quarter-band prime lower bound (`FejerAndPrimes.lean`, built on `Mathlib.NumberTheory.Chebyshev`) in place of Rosser--Schoenfeld `[RS62, Cor. 1]`.
  - Theorem 4.4 (`InverseKill.lean`) uses the elementary telescoping bound $q/\varphi(q) \le \omega(q) + 1$ and an elementary proof of Wigert's divisor bound $\tau(q) \ll_\varepsilon q^\varepsilon$ (`FejerAndPrimes.lean`) in place of Rosser--Schoenfeld `[RS62, Thm. 15]`.
  - Section 3.2 (`SmallTotient1530.lean`) works directly in the degree-4 real cyclotomic subring $R_{15} \cong \mathbb{Z}[2\cos(2\pi/15)]$ with its residue homomorphism to $\mathbb{F}_9$ and reversed-order Galois embeddings, proving the identical statement `sec_3_2_q15_q30`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
