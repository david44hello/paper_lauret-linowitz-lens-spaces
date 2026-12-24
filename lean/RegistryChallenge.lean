module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

@[expose] public section

/-!
# Main Statements: Theorems 1.1 and 1.2 (Lauret--Linowitz Spectral Uniqueness for Lens Spaces)

Standalone statement file defining the lens-space parameter space `Ω(n, q)`, the algebraic
isometry relation `Isometric`, the orbit space `𝔏(n, q)`, the Ikeda--Yamamoto rational
spectral generating function `F_{L(q; s)}(z)`, the spectral equivalence `Isospectral`, the
cumulative spectral-uniqueness density `U_n(x)`, and the eight main statements of Theorems 1.1
(including all odd dimensions `2n - 1 ≥ 1`) and 1.2. Two published theorems enter as definitions
and are not proved here: `Isometric` (Lauret and Linowitz 2024, Proposition 2.3) and
`Isospectral` (Ikeda and Yamamoto 1979, Theorem 3.2); from there on nothing is assumed.
-/

namespace LauretLinowitzRegistry

open Filter

/-- Parameter tuple space `Ω(n, q) := ((ℤ / qℤ)ˣ)^n`. -/
abbrev Omega (n q : ℕ) : Type := Fin n → (ZMod q)ˣ

/-- Sign unit in `(ℤ / qℤ)ˣ`: `true ↦ +1`, `false ↦ -1`. -/
def signUnit {q : ℕ} (b : Bool) : (ZMod q)ˣ :=
  if b then 1 else -1

/-- Classical isometry relation `s ~ t` on `Ω(n, q)`:
`t_{σ(j)} = ε_j · c · s_j` for some permutation `σ ∈ S_n`, signs `ε_j ∈ {±1}`,
and unit `c ∈ (ℤ / qℤ)ˣ`. By the classification of lens spaces
(Lauret and Linowitz 2024, Proposition 2.3) this means that `L(q; s)` and `L(q; t)` are
isometric. That theorem is not proved here. -/
def Isometric {n q : ℕ} (s t : Omega n q) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (c : (ZMod q)ˣ),
    ∀ j : Fin n, t (σ j) = signUnit (ε j) * c * s j

lemma signUnit_mul_self {q : ℕ} (b : Bool) :
    (signUnit b : (ZMod q)ˣ) * signUnit b = 1 := by
  cases b
  · change (-1 : (ZMod q)ˣ) * (-1) = 1
    exact (neg_mul_neg (1 : (ZMod q)ˣ) 1).trans (one_mul 1)
  · change (1 : (ZMod q)ˣ) * 1 = 1
    exact one_mul 1

lemma signUnit_xor {q : ℕ} (b₁ b₂ : Bool) :
    (signUnit (b₁ == b₂) : (ZMod q)ˣ) = signUnit b₁ * signUnit b₂ := by
  cases b₁ <;> cases b₂
  · change (1 : (ZMod q)ˣ) = (-1) * (-1)
    exact ((neg_mul_neg (1 : (ZMod q)ˣ) 1).trans (one_mul 1)).symm
  · change (-1 : (ZMod q)ˣ) = (-1) * 1
    exact (mul_one (-1 : (ZMod q)ˣ)).symm
  · change (-1 : (ZMod q)ˣ) = 1 * (-1)
    exact (one_mul (-1 : (ZMod q)ˣ)).symm
  · change (1 : (ZMod q)ˣ) = 1 * 1
    exact (one_mul (1 : (ZMod q)ˣ)).symm

/-- `Isometric` is an equivalence relation on `Ω(n, q)`. -/
theorem isometric_equivalence (n q : ℕ) : Equivalence (@Isometric n q) where
  refl s := ⟨1, fun _ => true, 1, fun j => by
    change s j = (1 : (ZMod q)ˣ) * 1 * s j
    rw [one_mul, one_mul]⟩
  symm := by
    rintro s t ⟨σ, ε, c, h⟩
    refine ⟨σ⁻¹, fun j => ε (σ⁻¹ j), c⁻¹, fun j => ?_⟩
    have hj := h (σ⁻¹ j)
    rw [show σ (σ⁻¹ j) = j from Equiv.apply_symm_apply σ j] at hj
    have hmul : signUnit (ε (σ⁻¹ j)) * c⁻¹ * t j = s (σ⁻¹ j) := by
      rw [hj, ← mul_assoc, ← mul_assoc,
          mul_assoc (signUnit (ε (σ⁻¹ j))) c⁻¹ (signUnit (ε (σ⁻¹ j))),
          mul_comm c⁻¹ (signUnit (ε (σ⁻¹ j))),
          ← mul_assoc (signUnit (ε (σ⁻¹ j))) (signUnit (ε (σ⁻¹ j))) c⁻¹,
          signUnit_mul_self, one_mul, inv_mul_cancel, one_mul]
    exact hmul.symm
  trans := by
    rintro s t u ⟨σ₁, ε₁, c₁, h₁⟩ ⟨σ₂, ε₂, c₂, h₂⟩
    refine ⟨σ₁.trans σ₂, fun j => (ε₂ (σ₁ j) == ε₁ j), c₂ * c₁, fun j => ?_⟩
    change u (σ₂ (σ₁ j)) = _
    rw [h₂ (σ₁ j), h₁ j, signUnit_xor,
        ← mul_assoc, ← mul_assoc,
        mul_assoc (signUnit (ε₂ (σ₁ j))) c₂ (signUnit (ε₁ j)),
        mul_comm c₂ (signUnit (ε₁ j)),
        ← mul_assoc (signUnit (ε₂ (σ₁ j))) (signUnit (ε₁ j)) c₂,
        mul_assoc (signUnit (ε₂ (σ₁ j)) * signUnit (ε₁ j)) c₂ c₁]

/-- Setoid on `Ω(n, q)` induced by lens-space isometry. -/
def isometricSetoid (n q : ℕ) : Setoid (Omega n q) where
  r := Isometric
  iseqv := isometric_equivalence n q

/-- Isometry classes `𝔏(n, q) := Ω(n, q) / ~` of `(2n - 1)`-dimensional lens spaces of order `q`. -/
abbrev LensClass (n q : ℕ) : Type := Quotient (isometricSetoid n q)

/-- Primitive root exponential `ξ_q^k := exp(2π i k / q)`. -/
noncomputable def xi (q : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))

/-- Summand `T_{h, s}(z) := ∏_{j=1}^n ((z - ξ_q^{h s_j})(z - ξ_q^{-h s_j}))⁻¹`. -/
noncomputable def spectralTerm {n : ℕ} (q : ℕ) (h : ℕ) (s : Omega n q) (z : ℂ) : ℂ :=
  ∏ j : Fin n,
    ((z - xi q ((h : ℤ) * (((s j : ZMod q).val : ℕ) : ℤ))) *
     (z - xi q (-((h : ℤ) * (((s j : ZMod q).val : ℕ) : ℤ)))))⁻¹

/-- Ikeda--Yamamoto rational spectral generating function `F_{L(q; s)}(z)`. -/
noncomputable def spectralGenFun {n : ℕ} (q : ℕ) (s : Omega n q) (z : ℂ) : ℂ :=
  ((1 - z ^ 2) / (q : ℂ)) * ∑ h ∈ Finset.range q, spectralTerm q h s z

/-- Equality of the generating functions of `L(q; s)` and `L(q; t)` for all `z` with
`z ^ q ≠ 1`. By a theorem of Ikeda and Yamamoto (1979, Theorem 3.2) this means that the
Laplace spectra on functions are equal. That theorem is not proved here. -/
def Isospectral {n q : ℕ} (s t : Omega n q) : Prop :=
  ∀ z : ℂ, z ^ q ≠ 1 → spectralGenFun q s z = spectralGenFun q t z

/-- Spectral uniqueness of an isometry class `L ∈ 𝔏(n, q)`. -/
def IsSpectrallyUniqueClass {n q : ℕ} (L : LensClass n q) : Prop :=
  ∀ s t : Omega n q, Quotient.mk (isometricSetoid n q) s = L → Isospectral s t → Isometric s t

/-- Number of isometry classes `#𝔏(n, q)`. -/
noncomputable def lensCount (n q : ℕ) : ℕ :=
  Nat.card (LensClass n q)

/-- Number of spectrally unique isometry classes `#𝔏•(n, q)`. -/
noncomputable def uniqueCount (n q : ℕ) : ℕ :=
  Nat.card {L : LensClass n q // IsSpectrallyUniqueClass L}

/-- Cumulative spectral-uniqueness density `U_n(x)` for quotient orders `1 ≤ q ≤ ⌊x⌋₊`. -/
noncomputable def cumulativeUniqueness (n : ℕ) (x : ℝ) : ℝ :=
  (∑ q ∈ Finset.Icc 1 (Nat.floor x), (uniqueCount n q : ℝ)) /
  (∑ q ∈ Finset.Icc 1 (Nat.floor x), (lensCount n q : ℝ))

/-- The 16 all-dimension rigid orders among `φ(q) ≤ 8`. -/
def rigidTotientLeEightSet : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 24, 30}

/-- Explicit unit constructor in `(ZMod q)ˣ` from a pair of residues multiplying to `1`. -/
def mkZModUnit {q : ℕ} (a b : ZMod q) (h₁ : a * b = 1) (h₂ : b * a = 1) : (ZMod q)ˣ :=
  ⟨a, b, h₁, h₂⟩

/-- Explicit `q = 16`, `n = 5` witness tuple `s = (1, 1, 3, 3, 5)`. -/
def sharpS16 : Omega 5 16 :=
  ![mkZModUnit 1 1 rfl rfl,
    mkZModUnit 1 1 rfl rfl,
    mkZModUnit 3 11 rfl rfl,
    mkZModUnit 3 11 rfl rfl,
    mkZModUnit 5 13 rfl rfl]

/-- Explicit `q = 16`, `n = 5` witness tuple `t = (1, 1, 3, 3, 7)`. -/
def sharpT16 : Omega 5 16 :=
  ![mkZModUnit 1 1 rfl rfl,
    mkZModUnit 1 1 rfl rfl,
    mkZModUnit 3 11 rfl rfl,
    mkZModUnit 3 11 rfl rfl,
    mkZModUnit 7 7 rfl rfl]

/-- Explicit `q = 20`, `n = 5` witness tuple `s = (1, 1, 3, 3, 7)`. -/
def sharpS20 : Omega 5 20 :=
  ![mkZModUnit 1 1 rfl rfl,
    mkZModUnit 1 1 rfl rfl,
    mkZModUnit 3 7 rfl rfl,
    mkZModUnit 3 7 rfl rfl,
    mkZModUnit 7 3 rfl rfl]

/-- Explicit `q = 20`, `n = 5` witness tuple `t = (1, 1, 3, 3, 9)`. -/
def sharpT20 : Omega 5 20 :=
  ![mkZModUnit 1 1 rfl rfl,
    mkZModUnit 1 1 rfl rfl,
    mkZModUnit 3 7 rfl rfl,
    mkZModUnit 3 7 rfl rfl,
    mkZModUnit 9 9 rfl rfl]

/-! ### Main Theorems (Theorems 1.1 and 1.2) -/

/-- Theorem 1.1 (power-saving bound): for every natural number `n ≥ 3` (odd dimension `2n - 1 ≥ 5`)
and every real number `δ > 0`, there exists a positive real constant `C > 0` such that for all
real `x ≥ 2`, `1 - U_n(x) ≤ C * x ^ (-1/6 + δ)`, where `U_n(x) = cumulativeUniqueness n x` is the
ratio of spectrally unique lens-space isometry classes to all lens-space isometry classes summed
over positive integer orders `1 ≤ q ≤ ⌊x⌋₊`. -/
theorem thm_1_1_power_saving (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      1 - cumulativeUniqueness n x ≤ C * x ^ (-(1 / 6 : ℝ) + δ) := by
  sorry

/-- Theorem 1.1 (explicit `x^{-1/7}` bound): for every natural number `n ≥ 3`
(odd dimension `2n - 1 ≥ 5`), there exists a positive real constant `C > 0` such that for all
real `x ≥ 2`, `1 - U_n(x) ≤ C * x ^ (-1/7)`. -/
theorem thm_1_1_one_seventh (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      1 - cumulativeUniqueness n x ≤ C * x ^ (-(1 / 7 : ℝ)) := by
  sorry

/-- Theorem 1.1 (Lauret--Linowitz Conjecture 8.6 for `n ≥ 3`): for every natural number `n ≥ 3`
(odd dimension `2n - 1 ≥ 5`), `cumulativeUniqueness n x` tends to `1` as real `x → +∞`. -/
theorem thm_1_1_tendsto_one (n : ℕ) (hn : 3 ≤ n) :
    Tendsto (cumulativeUniqueness n) atTop (nhds 1) := by
  sorry

/-- Theorem 1.1 (dimension 1 case `n = 1`): for every real `x ≥ 1`,
`cumulativeUniqueness 1 x = 1`. -/
theorem thm_1_1_dim1 :
    ∀ x : ℝ, 1 ≤ x → cumulativeUniqueness 1 x = 1 := by
  sorry

/-- Theorem 1.1 (all-dimension conclusion `n ≥ 1`): for every natural number `n ≥ 1`
(every odd dimension `2n - 1 ≥ 1`, including `n = 1`, `n = 2`, and `n ≥ 3`),
`cumulativeUniqueness n x` tends to `1` as real `x → +∞`. -/
theorem thm_1_1_all_dim (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (cumulativeUniqueness n) atTop (nhds 1) := by
  sorry

/-- Theorem 1.2 (sharp all-dimension rigidity classification for `φ(q) ≤ 8`): let `q ≥ 1` be a
natural number with Euler totient `Nat.totient q ≤ 8`. The following two are equivalent.
(a) For every `n ≥ 1` every lens-space isometry class `L : LensClass n q` is spectrally unique
(`IsSpectrallyUniqueClass L`: any tuple `t ∈ Ω(n, q)` isospectral to a representative `s` of `L`
is isometric to `s`).
(b) `q ∈ rigidTotientLeEightSet = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 24, 30}`. -/
theorem thm_1_2_classification (q : ℕ) (hq : 1 ≤ q) (hphi : Nat.totient q ≤ 8) :
    (∀ n : ℕ, 1 ≤ n → ∀ L : LensClass n q, IsSpectrallyUniqueClass L) ↔
      q ∈ rigidTotientLeEightSet := by
  sorry

/-- Theorem 1.2 (sharpness at `q = 16`, `n = 5`, dimension `9`): the explicit unit tuples
`sharpS16 = (1, 1, 3, 3, 5)` and `sharpT16 = (1, 1, 3, 3, 7)` in `Omega 5 16` are isospectral
(equal Ikeda--Yamamoto rational generating functions at every `z : ℂ` with `z ^ 16 ≠ 1`) and
non-isometric (`¬ Isometric sharpS16 sharpT16`). -/
theorem thm_1_2_sharp_q16 :
    Isospectral sharpS16 sharpT16 ∧ ¬ Isometric sharpS16 sharpT16 := by
  sorry

/-- Theorem 1.2 (sharpness at `q = 20`, `n = 5`, dimension `9`): the explicit unit tuples
`sharpS20 = (1, 1, 3, 3, 7)` and `sharpT20 = (1, 1, 3, 3, 9)` in `Omega 5 20` are isospectral
(equal Ikeda--Yamamoto rational generating functions at every `z : ℂ` with `z ^ 20 ≠ 1`) and
non-isometric (`¬ Isometric sharpS20 sharpT20`). -/
theorem thm_1_2_sharp_q20 :
    Isospectral sharpS20 sharpT20 ∧ ¬ Isometric sharpS20 sharpT20 := by
  sorry

end LauretLinowitzRegistry
