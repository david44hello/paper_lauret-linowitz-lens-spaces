# Reading Guide for the Lean 4 Formalization

This guide explains the module layout, trust surface, mathematical scope, proof routes, Mathlib dependencies, kernel-checked finite enumerations, and verification commands for the Lean 4 (`v4.35.0`, `module` mode) formalization of *The Lauret--Linowitz (2024) Spectral Uniqueness Conjecture for Lens Spaces Is True*.

## 1. Summary of Verified Scope

All 32 mapped mathematical claims of the paper stand in `LauretLinowitz/Paper/Statements.lean` (matched one-for-one in `CLAIM_MAP.tsv` and `comparator/Challenge.lean`). Every proof module lives under `LauretLinowitz/Proofs/`. There are zero custom Lean axioms and zero `sorry` placeholders in `lean/LauretLinowitz/`:

- **31 of 32 mapped declarations** are proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone:
  - **Theorem 1.1 (`n ≥ 3` and `n = 1`):** `thm_1_1_power_saving` ($1 - \mathcal{U}_n(x) \le C x^{-1/6+\delta}$ for all $n \ge 3$, $\delta > 0$, $x \ge 2$), `thm_1_1_one_seventh` ($1 - \mathcal{U}_n(x) \le C x^{-1/7}$), `thm_1_1_tendsto_one` ($\lim_{x \to \infty} \mathcal{U}_n(x) = 1$ for $n \ge 3$), and `thm_1_1_dim1` ($\mathcal{U}_1(x) = 1$ for $x \ge 1$).
  - **Theorem 1.2 ($\varphi(q) \le 8$ sharp all-dimension classification):** `thm_1_2_classification` (all-dimension spectral rigidity among the 18 orders with $\varphi(q) \le 8$ holds if and only if $q \in \{1,2,3,4,5,6,7,8,9,10,12,14,15,18,24,30\}$), `thm_1_2_sharp_q16`, and `thm_1_2_sharp_q20`.
  - **Section 2:** `lem_2_1_pole_order`, `lem_2_1_invariants`, `lem_2_1_simple_pole_residue`, `lem_2_1_phi_eq`, and `eq_2_6_modulus_identity`.
  - **Section 3:** `sec_3_totient_le_8_enum`, `sec_3_1_totient_le_6`, `sec_3_2_q15_q30`, and `sec_3_3_q24`.
  - **Section 4:** `lem_4_1_crt_lift`, `lem_4_2_fejer_general`, `lem_4_2_fejer_clean`, `thm_4_3_bad_band_claim`, `thm_4_3_band_ladder`, and `thm_4_4_inverse_kill`.
  - **Section 5:** `thm_5_1_step1_bijection`, `thm_5_1_step2_ratio_eq`, `thm_5_1_step3_classif`, and `thm_5_1_reconstruction`.
  - **Section 6:** `lem_6_1_orbit_bounds`, `lem_6_1_denom_lower`, `lem_6_2_mod16_quadratic`, `thm_6_3_bad_density`, and `rem_6_4_lmr_family`.
- **1 of 32 mapped declarations** (`thm_1_1_all_dim_given_dim3`) establishes the parenthetical all-dimension limit $\lim_{x \to \infty} \mathcal{U}_n(x) = 1$ for every $n \ge 1$ by combining the unconditionally proved $n = 1$ and $n \ge 3$ cases with 3-dimensional spectral uniqueness ($n = 2$, Ikeda--Yamamoto 1979 and Yamamoto 1980), passed explicitly as a named `Prop` hypothesis `h_dim3`.
- **Not counted (open conjectures):** Conjectures 7.1 and 7.2 are open research conjectures and are recorded as `NOT_COUNTED` in `CLAIM_MAP.tsv`.

## 2. Trust Surface: Definitions to Audit First

An independent reader checking mathematical fidelity only needs to read the two definition modules and the statement file:

1. `LauretLinowitz/Defs/LensSpace.lean` — Core lens-space definitions:
   - `Omega n q := Fin n → (ZMod q)ˣ` representing $\Omega(n, q) = ((\mathbb{Z}/q\mathbb{Z})^\times)^n$.
   - `Isometric s t` implementing the classical isometry criterion eq. (1.1) (Lauret--Linowitz 2024, Prop. 2.3): existence of a coordinate permutation $\sigma \in S_n$, signs $\varepsilon \in \{\pm 1\}^n$, and a common unit $c \in (\mathbb{Z}/q\mathbb{Z})^\times$ with $t_{\sigma(j)} = \varepsilon_j c s_j$.
   - `LensClass n q := Quotient (isometricSetoid n q)` representing $\mathfrak{L}(n, q) = \Omega(n, q)/\!\sim$.
   - `spectralGenFun q s z` implementing the Ikeda--Yamamoto spectral generating function eq. (2.1) (Ikeda--Yamamoto 1979, Thm. 3.2) via `xi q k = Complex.exp (2 * π * I * k / q)`.
   - `Isospectral s t := ∀ z : ℂ, z ^ q ≠ 1 → spectralGenFun q s z = spectralGenFun q t z`. Since every pole of the rational generating function $F_{L(q; s)}(z)$ is a $q$-th root of unity, pointwise equality away from $\{z : z^q = 1\}$ is equivalent to equality as rational functions of $z \in \mathbb{C}$, matching the paper's setup directly.
   - `IsSpectrallyUnique`, `IsSpectrallyUniqueClass`, `lensCount`, `uniqueCount`, and `cumulativeUniqueness` ($\mathcal{U}_n(x)$, eq. (1.2)).
   - `coordMult`, `maxMult`, `OffDiagonal`, `leadingLaurentCoeff`, `leadingLaurentComplex`, `Phi_term`, `Phi`, `distToInt` ($\|\cdot\|_{\mathbb{T}}$), and `eExp` ($e(\cdot)$).
   - Explicit sets `totientLeSixSet`, `totientLeEightSet`, `rigidTotientLeEightSet`, and the $n = 5$ sharpness tuples `sharpS16`, `sharpT16`, `sharpS20`, `sharpT20`.
2. `LauretLinowitz/Defs/Genericity.lean` — Genericity parameters and sets from Sections 4--6:
   - `IndexTriple n`, `ratioGcd`, `pairGcd`, `crtMultiplierPos`, `crtMultiplier`.
   - Parameters `bandCount` ($B = 2n(n-1)+1$), `gcdBound` ($D = q^\alpha$), `fejerParam` ($M = \lceil 200 \pi^2 n^2 \log q \rceil$), `bandLen` ($L_r$), `spikeBound` ($U = M q^{\alpha + 2\kappa}$), and `mobiusSplit` ($E = q^{\kappa/2}$).
   - Conditions `CondG1`, `CondG2`, `CondG3a`, `CondG3b`, `CondG3c`, `GenericSet` ($\mathcal{G}_n(q; \alpha, \kappa)$), `SignedRatioSet` ($\mathcal{R}(s)$), and `primeBand` ($\mathcal{P}(L; q)$).
3. `LauretLinowitz/Paper/Statements.lean` — Frozen statement signatures for all 32 mapped claims (byte-identical in statement signatures to `comparator/Challenge.lean`). Proof modules are imported privately in `module` mode so the public interface depends only on `Defs/` and five targeted Mathlib modules.

**Scope note on classical geometric equivalence:** Just as in the paper, the formalization begins from the classical algebraic characterization of isometry (eq. (1.1)) and the Ikeda--Yamamoto rational generating function characterization of Laplace isospectrality on spherical space forms (eq. (2.1)), rather than formalizing Riemannian Laplace--Beltrami spectral theory on $S^{2n-1}/\Gamma$.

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
| `MainDensity.lean` | `thm_1_1_power_saving`, `thm_1_1_one_seventh`, `thm_1_1_tendsto_one`, `thm_1_1_dim1`, `thm_1_1_all_dim_given_dim3` | Parameter optimization $\alpha = 1/6$, $\kappa = \min(\delta/12, 1/100)$, cumulative summation, $n = 1$ and conditional $n \ge 1$ assembly |
| `Assembly.lean` | Instantiates `thm_4_3_*`, `thm_4_4_*`, `thm_5_1_*`, `thm_1_1_*` | Wires `Residues`, `BandLadder`, `InverseKill`, `Reconstruction`, `BadDensity`, and `MainDensity` plus the $6 D U < q$ threshold |

### Route Differences vs. Printed Proofs

To keep all 31 unconditional claims free of external analytic-number-theory hypotheses, three proofs use elementary unconditional upgrades that yield the exact same theorem statements:

1. **Theorem 4.3 (`BandLadder.lean` + `FejerAndPrimes.lean`):** Instead of citing Rosser--Schoenfeld (1962, Cor. 1) for prime counts in $(L_r/2, L_r]$, the formalization proves an unconditional quarter-band prime lower bound directly from Mathlib's elementary Chebyshev bounds (`Mathlib.NumberTheory.Chebyshev`), yielding $\#\mathcal{P}(L_r; q) \ge c L_r / \log q$ for large $q$ with zero external assumptions.
2. **Theorem 4.4 (`InverseKill.lean` + `FejerAndPrimes.lean`):** Instead of citing Rosser--Schoenfeld (1962, Thm. 15) for $\varphi(q)/q \gg (\log\log q)^{-1}$, the formalization proves the unconditional elementary telescoping inequality $q/\varphi(q) \le \omega(q) + 1$ together with an elementary Bernoulli-inequality proof of Wigert's bound $\tau(q) \ll_\varepsilon q^\varepsilon$ and $B^{\omega(q)} \ll_\varepsilon q^\varepsilon$, which gives $\varphi(q)/q \ge 10^n / \log q$ for large $q$ and suffices verbatim for the cofactor tail bound.
3. **Section 3.2 (`SmallTotient1530.lean`):** Instead of constructing the full cyclotomic ring $\mathbb{Z}[\xi_{15}]$ and quotienting by $(1 - \xi_3)$ to obtain $\mathbb{F}_{81}$, the formalization works directly inside the explicit degree-4 maximal real subring $R_{15} \cong \mathbb{Z}[X]/(X^4 - X^3 - 4X^2 + 4X + 1) \cong \mathbb{Z}[2\cos(2\pi/15)]$, proving injectivity of evaluation at $t_1 = 2\cos(2\pi/15)$ by mod-2 infinite descent on the integer regular-representation norm, mapping $R_{15} \to \mathbb{F}_9 = \mathbb{F}_3[X]/(X^2 + X + 2)$ to isolate $v_3(2 D_2) > 0$ while $v_3(2 D_1) = v_3(2 D_3) = 0$, and applying the reversed-order Galois embeddings $t_7 = 2\cos(14\pi/15)$ (for $q = 15$) and $t_2 = 2\cos(4\pi/15)$ (for $q = 30$).

## 4. Imported Mathlib Results and Kernel-Checked Finite Checks

### Imported Mathlib Theorems Used Substantively

The proofs are built on Lean 4 (`v4.35.0`) and targeted Mathlib imports (zero bare `import Mathlib`), substantively using:
- `Mathlib.NumberTheory.Chebyshev`: elementary Chebyshev bounds on $\psi(x)$ and $\vartheta(x)$ (used in `FejerAndPrimes.lean` for the prime-band lower bound).
- `Mathlib.NumberTheory.ArithmeticFunction.Moebius`: Möbius inversion `ArithmeticFunction.sum_moebius_mul_eq_ite` (used in `InverseKill.lean` to sieve coprime integers).
- `Mathlib.Data.Nat.ChineseRemainder`: Chinese Remainder Theorem `Nat.chineseRemainder` (used in `CRTLift.lean` and `Mod16Quadratic.lean`).
- `Mathlib.Data.Nat.Totient`, `Mathlib.Data.Nat.Factorization.Basic`, `Mathlib.NumberTheory.Divisors`: Euler's totient multiplicativity and prime-power formulas, prime factorizations, and divisor finsets.
- `Mathlib.Algebra.Polynomial.Roots`: root-count bound `Polynomial.card_roots'` (used in `SmallTotient1530.lean` to prove the factorization of $X^4 - X^3 - 4X^2 + 4X + 1$).
- `Mathlib.NumberTheory.Real.Irrational`: `irrational_sqrt_two`, `irrational_sqrt_three`, and `irrational_sqrt_five` (used in `SmallTotientBase.lean` and `SmallTotient24.lean`).
- `Mathlib.Analysis.SpecialFunctions.Trigonometric.*`, `Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Analysis.SpecialFunctions.Complex.LogBounds`, `Mathlib.Analysis.SpecialFunctions.Pow.*`, `Mathlib.Analysis.Convex.SpecificFunctions.Basic`: real/complex trigonometric, exponential, logarithm, convexity, and real-power inequalities and limits.
- `Mathlib.Data.Fintype.Perm`, `Mathlib.GroupTheory.Perm.Fin`: finite symmetric group cardinality and permutation constructions (used in `OrbitDenom.lean` and `Reconstruction.lean`).

### Kernel-Checked `decide` Finite Enumerations (Zero `native_decide`)

Every finite verification in the library uses Lean's kernel `decide` tactic (never `native_decide`):
- `SmallTotientBase.lean`: enumeration of $\varphi(q) \le 8$ for $1 \le q \le 30$ (combined with a symbolic proof that $\varphi(q) > 8$ for all $q > 30$), finite unit-group cover checks on $(\mathbb{Z}/q\mathbb{Z})^\times$ for the 13 orders with $\varphi(q) \le 6$, and finite non-isometry checks for the explicit $n = 5$ counterexample pairs at $q = 16$ and $q = 20$ (with isospectrality proved symbolically via the 3-line cubic factorizations).
- `SmallTotient24.lean`: finite unit-group cover and multiplication-table checks on the 8-element group $(\mathbb{Z}/24\mathbb{Z})^\times$ and residue checks in $\mathbb{Z}/24\mathbb{Z}$.
- `SmallTotient1530.lean`: finite unit-group cover and multiplication-table checks on the 8-element groups $(\mathbb{Z}/15\mathbb{Z})^\times$ and $(\mathbb{Z}/30\mathbb{Z})^\times$, the 16-element $(\mathbb{Z}/2\mathbb{Z})^4$ norm check for the mod-2 descent proving injectivity of `R15.eval`, the 81-pair integral-domain check on `F9` (`F9.mul_ne_zero`), and the `R15.toF9` image checks on the three explicit representatives `rD1`, `rD2`, `rD3`.
- `OrbitDenom.lean`, `Mod16Quadratic.lean`, `BadDensity.lean`, `MainDensity.lean`: small constant arithmetic checks (`decide` on small integer inequalities, prime checks, and finite mod-16 / `Fin 3` / `Bool` case checks).

## 5. Verification Commands

1. **Full build, source scan, and mapped declaration axiom audit:**
   ```sh
   cd lean
   bash scripts/check.sh
   ```
2. **Independent kernel replay and six export checkers** (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda 0.4.32`, `con-leche`, `con-ron`):
   ```sh
   cd lean
   bash scripts/kernel_replay.sh
   ```
3. **Statement comparison with `lake comparator`** (standard, `--paranoid`, and `nanoda 0.4.32`): see [../comparator/README.md](../comparator/README.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
