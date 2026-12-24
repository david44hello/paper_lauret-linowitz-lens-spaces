# Reading Guide for the Lean 4 Formalization

This guide explains the two background criteria used as definitions, the module layout, the mathematical scope, the proof routes, the Mathlib dependencies, the kernel-checked finite enumerations, and the build commands for the Lean 4 (`v4.35.0`, `module` mode) formalization of version 4 of *The Lauret--Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True*.

## 1. Two Published Criteria Used as Definitions, and Summary of Scope

Two published theorems enter as definitions and are not proved in Lean:
- **`Isometric`** (Lauret and Linowitz 2024, Proposition 2.3, eq. (1.1)): two lens spaces $L(q; s)$ and $L(q; t)$ are called isometric if a permutation $\sigma \in S_n$, signs $\varepsilon_j \in \{\pm 1\}$, and a common unit $c \in (\mathbb{Z}/q\mathbb{Z})^\times$ satisfy $t_{\sigma(j)} = \varepsilon_j c s_j$ for all $j$.
- **`Isospectral`** (Ikeda and Yamamoto 1979, Theorem 3.2, eq. (2.1)): two lens spaces $L(q; s)$ and $L(q; t)$ are called isospectral if their rational generating functions $F_{L(q; s)}(z)$ and $F_{L(q; t)}(z)$ agree for all $z \in \mathbb{C}$ with $z^q \neq 1$.

From those two definitions on, nothing is assumed. 32 statements for the numbered theorems, lemmas and remarks and the named proof steps of Sections 1--6 of the paper (version 4; of Remark 6.4 only two facts) stand in `LauretLinowitz/Paper/Statements.lean` (matched one-for-one in `CLAIM_MAP.tsv`), and every proof module lives under `LauretLinowitz/Proofs/`. Every mapped declaration depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom Lean axioms and no `native_decide`:

- **Theorem 1.1 (`n ≥ 1`, all odd dimensions):** `thm_1_1_power_saving` ($1 - \mathcal{U}_n(x) \le C x^{-1/6+\delta}$ for every $n \ge 3$ and $\delta > 0$, with a constant $C > 0$ that depends on $n$ and $\delta$, for all real $x \ge 2$), `thm_1_1_one_seventh` ($1 - \mathcal{U}_n(x) \le C x^{-1/7}$ for every $n \ge 3$, with a constant $C > 0$ that depends on $n$, for all real $x \ge 2$), `thm_1_1_tendsto_one` ($\lim_{x \to \infty} \mathcal{U}_n(x) = 1$ for $n \ge 3$), `thm_1_1_dim1` ($\mathcal{U}_1(x) = 1$ for $x \ge 1$), and `thm_1_1_all_dim` ($\lim_{x \to \infty} \mathcal{U}_n(x) = 1$ for every $n \ge 1$, combining $n = 1$, $n \ge 3$, and the internal proof of 3-dimensional spectral uniqueness $n = 2$ in `Dim3Yamamoto.lean`).
- **Theorem 1.2 ($\varphi(q) \le 8$ sharp all-dimension classification):** `thm_1_2_classification` (for every $q \ge 1$ with $\varphi(q) \le 8$, every lens space of order $q$ is spectrally unique in every odd dimension $2n - 1$, $n \ge 1$, if and only if $q \in \{1,2,3,4,5,6,7,8,9,10,12,14,15,18,24,30\}$), `thm_1_2_sharp_q16`, and `thm_1_2_sharp_q20`.
- **Section 2:** `lem_2_1_pole_order`, `lem_2_1_invariants`, `lem_2_1_simple_pole_residue`, `lem_2_1_phi_eq`, and `eq_2_6_modulus_identity`.
- **Section 3:** `sec_3_totient_le_8_enum`, `sec_3_1_totient_le_6`, `sec_3_2_q15_q30`, and `sec_3_3_q24`.
- **Section 4:** `lem_4_1_crt_lift`, `lem_4_2_fejer_general`, `lem_4_2_fejer_clean`, `thm_4_3_bad_band_claim`, `thm_4_3_band_ladder`, and `thm_4_4_inverse_kill`.
- **Section 5:** `thm_5_1_step1_bijection`, `thm_5_1_step2_ratio_eq`, `thm_5_1_step3_classif`, and `thm_5_1_reconstruction`.
- **Section 6:** `lem_6_1_orbit_bounds`, `lem_6_1_denom_lower`, `lem_6_2_mod16_quadratic`, `thm_6_3_bad_density`, and `rem_6_4_lmr_family`.
- **Not formalized:** the two published criteria themselves, the words in Theorem 1.2 that n = 5 is the smallest n with such a pair (cited from Lauret and Linowitz 2024, Table 2), Remark 6.4 except for gcd(rt, q) = rt >= sqrt(q) with q = r^2 t, the open Conjecture 7.1 and the other statements of Section 7, and the tables and figures.

## 2. Definitions to Read First

1. `LauretLinowitz/Defs/LensSpace.lean` — Core lens-space definitions matching Sections 1--3 of the paper:
   - `Omega n q := Fin n → (ZMod q)ˣ` representing $\Omega(n, q) = ((\mathbb{Z}/q\mathbb{Z})^\times)^n$.
   - `Isometric s t` implementing eq. (1.1) (Lauret--Linowitz 2024, Prop. 2.3; not proved in Lean).
   - `LensClass n q := Quotient (isometricSetoid n q)` representing $\mathfrak{L}(n, q) = \Omega(n, q)/\!\sim$.
   - `spectralGenFun q s z` implementing the Ikeda--Yamamoto spectral generating function eq. (2.1) (Ikeda--Yamamoto 1979, Thm. 3.2) via `xi q k = Complex.exp (2 * π * I * k / q)`.
   - `Isospectral s t := ∀ z : ℂ, z ^ q ≠ 1 → spectralGenFun q s z = spectralGenFun q t z` (Ikeda--Yamamoto 1979, Thm. 3.2; not proved in Lean). Since every pole of $F_{L(q; s)}(z)$ is a $q$-th root of unity, pointwise equality away from $\{z : z^q = 1\}$ is equivalent to equality as rational functions of $z \in \mathbb{C}$.
   - `IsSpectrallyUnique`, `IsSpectrallyUniqueClass`, `lensCount`, `uniqueCount`, and `cumulativeUniqueness` ($\mathcal{U}_n(x)$, eq. (1.2): the number of spectrally unique isometry classes of the orders $1 \le q \le x$, divided by the number of all classes of these orders).
   - `coordMult`, `maxMult`, `OffDiagonal`, `leadingLaurentCoeff` (a strictly positive real number $C(s)$), `leadingLaurentComplex` (the leading Laurent coefficient at $z = \xi_q$, an explicit nonzero factor times $C(s)$), `Phi_term`, `Phi`, `distToInt` ($\|\cdot\|_{\mathbb{T}}$), and `eExp` ($e(\cdot)$).
   - Explicit sets `totientLeSixSet`, `totientLeEightSet`, `rigidTotientLeEightSet`, and the $n = 5$ sharpness tuples `sharpS16`, `sharpT16`, `sharpS20`, `sharpT20`.
2. `LauretLinowitz/Defs/Genericity.lean` — Genericity parameters and sets from Sections 4--6:
   - `IndexTriple n`, `ratioGcd`, `pairGcd`, `crtMultiplierPos`, `crtMultiplier`.
   - Parameters `bandCount` ($B = 2n(n-1)+1$), `gcdBound` ($D = q^\alpha$), `fejerParam` ($M = \lceil 200 \pi^2 n^2 \log q \rceil$), `bandLen` ($L_r$), `spikeBound` ($U = M q^{\alpha + 2\kappa}$), and `mobiusSplit` ($E = q^{\kappa/2}$).
   - Conditions `CondG1`, `CondG2`, `CondG3a`, `CondG3b`, `CondG3c`, `GenericSet` ($\mathcal{G}_n(q; \alpha, \kappa)$), `SignedRatioSet` ($\mathcal{R}(s)$), and `primeBand` ($\mathcal{P}(L; q)$).
3. `LauretLinowitz/Paper/Statements.lean` — Statement signatures for all 32 mapped claims. Proof modules are imported privately in `module` mode so the public interface depends only on `Defs/` and five Mathlib modules.

## 3. Module Map and Proof Routes

| Module (`LauretLinowitz/Proofs/`) | Claims Covered | Key Ingredients |
|---|---|---|
| `Residues.lean` | `lem_2_1_*`, `eq_2_6_modulus_identity`, `isometric_imp_isospectral` | Complex punctured-neighborhood `Tendsto` Laurent limits at $z = \xi_q^m$, sine-product identity |
| `SmallTotientBase.lean` | `sec_3_totient_le_8_enum`, `sec_3_1_totient_le_6`, `thm_1_2_sharp_q16`, `thm_1_2_sharp_q20` | Totient bound $\varphi(q) > 8$ for $q > 30$, unified $\varphi(q) \le 6$ rigidity, 3-line cubic isospectrality at $q = 16, 20$ |
| `SmallTotient24.lean` | `sec_3_3_q24` | Pole orders at $\xi_8, \xi_{12}$ plus exact $\mathbb{Z}[\sqrt{3}]$ arithmetic and $v_2, v_3$ separation |
| `SmallTotient1530.lean` | `sec_3_2_q15_q30`, `thm_1_2_classification` | Pole order at $\xi_5$, degree-4 real cyclotomic ring $R_{15} \cong \mathbb{Z}[2\cos(2\pi/15)]$, residue hom $R_{15} \to \mathbb{F}_9$, reversed-order Galois embeddings |
| `CRTLift.lean` | `lem_4_1_crt_lift` | Prime-power CRT construction of sign-equivariant spike multiplier $m(r, \sigma)$ |
| `FejerAndPrimes.lean` | `lem_4_2_fejer_general`, `lem_4_2_fejer_clean` | Fejér kernel Fourier bound, elementary Chebyshev quarter-band prime bound, Wigert divisor bound $\tau(q) = q^{o(1)}$, telescoping bound $q/\varphi(q) \le \omega(q)+1$ |
| `BandLadder.lean` | `thm_4_3_bad_band_claim`, `thm_4_3_band_ladder` | Pigeonhole over $B = 2n(n-1)+1$ dyadic prime bands, uniform threshold $q_0(n, \kappa)$ |
| `InverseKill.lean` | `thm_4_4_inverse_kill` | Exponential cofactor expansion of $H(k)$, Möbius inversion split at $E = q^{\kappa/2}$, $(G3c)$ separation |
| `Reconstruction.lean` | `thm_5_1_step1_bijection`, `thm_5_1_step2_ratio_eq`, `thm_5_1_step3_classif`, `thm_5_1_reconstruction` | Divisor-factored injectivity, exact full-modulus signed ratio recovery $\mathcal{R}(t) = \mathcal{R}(s)$, 3-term monomial classification |
| `OrbitDenom.lean` | `lem_6_1_orbit_bounds`, `lem_6_1_denom_lower` | Orbit-stabilizer cardinality bounds and cumulative denominator lower bound |
| `Mod16Quadratic.lean` | `lem_6_2_mod16_quadratic` | Prime-power Hensel / mod-16 quadratic root bound for reciprocal angles in $(G2)$ |
| `BadDensity.lean` | `thm_6_3_bad_density`, `rem_6_4_lmr_family` | Uniform bad-set density estimates for diagonal tuples and $(G1)$--$(G3c)$, plus LMR family remark |
| `MainDensity.lean` | `thm_1_1_power_saving`, `thm_1_1_one_seventh`, `thm_1_1_tendsto_one`, `thm_1_1_dim1`, `thm_1_1_all_dim` | Parameter optimization $\alpha = 1/6$, $\kappa = \min(\delta/12, 1/100)$, cumulative summation, $n = 1$ and all-dimension $n \ge 1$ assembly |
| `Dim3Cotangent.lean` | Internal (`yamamoto_lemma_1`, `cotangent_sum_zero_imp_even`) | Cyclotomic Galois theory, Dirichlet characters, cotangent series, and $L(1, \chi) \neq 0$ proving $\mathbb{Q}$-independence of $\cot(\pi a / m)$ for $0 < a < m/2$, $(a, m) = 1$ |
| `Dim3Bridge.lean` | Internal (`dim3_le_four`, `isospectral_imp_yamamoto_eqs`) | Algebraic bridge from `spectralGenFun` to Yamamoto's $G_p(z)$, double-pole $\gcd(p \pm 1, q)$ invariance, and simple-pole cotangent residue identities $I_k(p) = I_k(p')$ |
| `Dim3YamamotoSetup.lean` | Internal (`exists_case2_k`, `yamamoto_case1`, `yamamoto_case3`) | 4-vs-4 cotangent multiset lemma, $q = \varepsilon u_1 u_2 r$ decomposition, CRT multiplier $k$ for Case 2, and complete proofs of Yamamoto Cases 1 and 3 |
| `Dim3Yamamoto.lean` | Internal (`dim3_spectral_uniqueness_proved`) | Complete proof of Yamamoto Case 2 (Lemma 3, Cases A--D), $p \mapsto -p$ symmetry, exhaustive Case 1--3 split, and 3-dimensional spectral uniqueness for all $q \ge 1$ |
| `Assembly.lean` | Instantiates `thm_4_3_*`, `thm_4_4_*`, `thm_5_1_*`, `thm_1_1_*` | Wires `Residues`, `BandLadder`, `InverseKill`, `Reconstruction`, `BadDensity`, `MainDensity`, and `Dim3Yamamoto` plus the $6 D U < q$ threshold |

### Route Differences vs. Printed Proofs

Four parts of the library replace external literature citations in the paper with self-contained internal proofs from Mathlib yielding the exact same theorem statements:

1. **Theorem 4.3 (`BandLadder.lean` + `FejerAndPrimes.lean`):** Instead of citing Rosser--Schoenfeld (1962, Cor. 1) for prime counts in $(L_r/2, L_r]$, the formalization proves a quarter-band prime lower bound directly from Mathlib's elementary Chebyshev bounds (`Mathlib.NumberTheory.Chebyshev`), yielding $\#\mathcal{P}(L_r; q) \ge c L_r / \log q$ for large $q$.
2. **Theorem 4.4 (`InverseKill.lean` + `FejerAndPrimes.lean`):** Instead of citing Rosser--Schoenfeld (1962, Thm. 15) for $\varphi(q)/q \gg (\log\log q)^{-1}$, the formalization proves the elementary telescoping inequality $q/\varphi(q) \le \omega(q) + 1$ together with an elementary Bernoulli-inequality proof of Wigert's bound $\tau(q) \ll_\varepsilon q^\varepsilon$ and $B^{\omega(q)} \ll_\varepsilon q^\varepsilon$, which gives $\varphi(q)/q \ge 10^n / \log q$ for large $q$ and suffices verbatim for the cofactor tail bound.
3. **Section 3.2 (`SmallTotient1530.lean`):** Instead of constructing the full cyclotomic ring $\mathbb{Z}[\xi_{15}]$ and quotienting by $(1 - \xi_3)$ to obtain $\mathbb{F}_{81}$, the formalization works directly inside the explicit degree-4 maximal real subring $R_{15} \cong \mathbb{Z}[X]/(X^4 - X^3 - 4X^2 + 4X + 1) \cong \mathbb{Z}[2\cos(2\pi/15)]$, proving injectivity of evaluation at $t_1 = 2\cos(2\pi/15)$ by mod-2 infinite descent on the integer regular-representation norm, mapping $R_{15} \to \mathbb{F}_9 = \mathbb{F}_3[X]/(X^2 + X + 2)$ to isolate $v_3(2 D_2) > 0$ while $v_3(2 D_1) = v_3(2 D_3) = 0$, and applying the reversed-order Galois embeddings $t_7 = 2\cos(14\pi/15)$ (for $q = 15$) and $t_2 = 2\cos(4\pi/15)$ (for $q = 30$).
4. **Theorem 1.1, dimension 3 (`n = 2`, `Dim3Cotangent.lean`--`Dim3Yamamoto.lean`):** Instead of taking 3-dimensional spectral uniqueness (Ikeda--Yamamoto 1979; Yamamoto 1980) as an external hypothesis, the formalization proves it directly from Mathlib via Yamamoto's cotangent independence lemma (`CyclotomicField`, `DirichletCharacter.LFunction_apply_one_ne_zero`, `cot_series_rep'`), the rational generating-function residue bridge, and Yamamoto's full Case 1--3 classification.

### Statement Difference vs. Printed Paper

- **Theorem 6.3 (`thm_6_3_bad_density`):** In Lean the constant may also depend on $\alpha$ and $\kappa$ (in the paper it depends on $n$ and $\eta$ only). For Theorem 1.1 this does not affect the result, because $\alpha$ and $\kappa$ are fixed there.

## 4. Imported Mathlib Results and Kernel-Checked Finite Checks

### Imported Mathlib Theorems Used Substantively

The proofs are built on Lean 4 (`v4.35.0`) and specific Mathlib imports (no bare `import Mathlib`), substantively using:
- `Mathlib.NumberTheory.Chebyshev`: elementary Chebyshev bounds on $\psi(x)$ and $\vartheta(x)$ (used in `FejerAndPrimes.lean` for the prime-band lower bound).
- `Mathlib.NumberTheory.ArithmeticFunction.Moebius`: Möbius inversion `ArithmeticFunction.moebius_mul_coe_zeta` (used in `FejerAndPrimes.lean` and `InverseKill.lean` to sieve coprime integers).
- `Mathlib.Data.Nat.ChineseRemainder`: Chinese Remainder Theorem `Nat.chineseRemainder` (used in `CRTLift.lean` and `Dim3YamamotoSetup.lean`) and `ZMod.chineseRemainder` (used in `Mod16Quadratic.lean` and `BadDensity.lean`).
- `Mathlib.Data.Nat.Totient`, `Mathlib.Data.Nat.Factorization.Basic`, `Mathlib.NumberTheory.Divisors`: Euler's totient multiplicativity and prime-power formulas, prime factorizations, and divisor finsets.
- `Mathlib.Algebra.Polynomial.Roots`: root-count bound `Polynomial.card_roots'` (used in `SmallTotient1530.lean` to prove the factorization of $X^4 - X^3 - 4X^2 + 4X + 1$).
- `Mathlib.NumberTheory.Real.Irrational`: `irrational_sqrt_natCast_iff` (used in `SmallTotient24.lean` for irrationality of $\sqrt{3}$).
- `Mathlib.Analysis.SpecialFunctions.Trigonometric.*`, `Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Analysis.SpecialFunctions.Complex.LogBounds`, `Mathlib.Analysis.SpecialFunctions.Pow.*`, `Mathlib.Analysis.Convex.SpecificFunctions.Basic`: real/complex trigonometric, exponential, logarithm, convexity, and real-power inequalities and limits.
- `Mathlib.Data.Fintype.Perm`, `Mathlib.GroupTheory.Perm.Fin`: finite symmetric group cardinality and permutation constructions (used in `OrbitDenom.lean` and `Reconstruction.lean`).
- `Mathlib.NumberTheory.Cyclotomic.Basic`, `Mathlib.NumberTheory.LSeries.Nonvanishing`, `Mathlib.Analysis.Complex.UpperHalfPlane.Manifold`, `Mathlib.NumberTheory.Padics.PadicVal.Basic`: cyclotomic fields and Galois embeddings, nonvanishing of Dirichlet $L$-functions at $s = 1$ (`DirichletCharacter.LFunction_apply_one_ne_zero`), partial-fraction series for $\cot(\pi z)$ (`cot_series_rep'`), and $p$-adic valuations (used in `Dim3Cotangent.lean`, `Dim3YamamotoSetup.lean`, and `Dim3Yamamoto.lean`).

### Kernel-Checked `decide` Finite Enumerations (No `native_decide`)

Every finite verification in the library uses Lean's kernel `decide` tactic (never `native_decide`):
- `SmallTotientBase.lean`: enumeration of $\varphi(q) \le 8$ for $1 \le q \le 30$ (combined with a symbolic proof that $\varphi(q) > 8$ for all $q > 30$), finite unit-group cover checks on $(\mathbb{Z}/q\mathbb{Z})^\times$ for the 13 orders with $\varphi(q) \le 6$, and finite non-isometry checks for the explicit $n = 5$ counterexample pairs at $q = 16$ and $q = 20$ (with isospectrality proved symbolically via the 3-line cubic factorizations).
- `SmallTotient24.lean`: finite unit-group cover and multiplication-table checks on the 8-element group $(\mathbb{Z}/24\mathbb{Z})^\times$ and residue checks in $\mathbb{Z}/24\mathbb{Z}$.
- `SmallTotient1530.lean`: finite unit-group cover and multiplication-table checks on the 8-element groups $(\mathbb{Z}/15\mathbb{Z})^\times$ and $(\mathbb{Z}/30\mathbb{Z})^\times$, the 16-element $(\mathbb{Z}/2\mathbb{Z})^4$ norm check for the mod-2 descent proving injectivity of `R15.eval`, the 81-pair integral-domain check on `F9` (`F9.mul_ne_zero`), and the `R15.toF9` image checks on the three explicit representatives `rD1`, `rD2`, `rD3`.
- `OrbitDenom.lean`, `Mod16Quadratic.lean`, `BadDensity.lean`, `MainDensity.lean`, `Dim3YamamotoSetup.lean`: small constant arithmetic checks (`decide` on small integer inequalities, prime checks, finite mod-16 / `Fin 3` / `Bool` case checks, and $u^2 = 1$ on $(\mathbb{Z}/12\mathbb{Z})^\times$).

## 5. Build and Comparison Commands

1. **Full build, source scan, and mapped declaration axiom report:**
   ```sh
   cd lean
   bash scripts/check.sh
   ```
2. **Statement comparison (`comparator.json`):**
   ```sh
   cd lean
   lake comparator --config comparator.json
   ```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
