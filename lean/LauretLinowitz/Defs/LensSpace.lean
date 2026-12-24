module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Core Definitions for Lens Spaces and Spectral Generating Functions

Definitions matching Sections 1--3 of the paper:
- `Omega n q`: parameter space `((ℤ / qℤ)ˣ)^n` of `(2n - 1)`-dimensional lens spaces of order `q`.
- `Isometric`, `LensClass n q`: classical isometry equivalence and orbit space `𝔏(n, q)`.
- `xi`, `spectralTerm`, `spectralGenFun`, `Isospectral`: Ikeda--Yamamoto rational generating function
  `F_{L(q; s)}(z)` evaluated off the finite pole locus `{z : ℂ | z ^ q = 1}`.
- `IsSpectrallyUnique`, `lensCount`, `uniqueCount`, `cumulativeUniqueness`: spectral uniqueness
  and cumulative density `U_n(x)`.
- `coordMult`, `maxMult`, `OffDiagonal`, `leadingLaurentCoeff`, `Phi_term`, `Phi`, `distToInt`,
  `eExp`: pole-order, leading Laurent coefficient, simple-pole residue, and circle distance invariants.
-/

namespace LauretLinowitz

/-- Parameter tuple space `Ω(n, q) := ((ℤ / qℤ)ˣ)^n`. -/
abbrev Omega (n q : ℕ) : Type := Fin n → (ZMod q)ˣ

/-- Sign unit in `(ℤ / qℤ)ˣ`: `true ↦ +1`, `false ↦ -1`. -/
def signUnit {q : ℕ} (b : Bool) : (ZMod q)ˣ :=
  if b then 1 else -1

/-- Sign element in `ℤ`: `true ↦ 1`, `false ↦ -1`. -/
def signInt (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Sign element in `ZMod q`: `true ↦ 1`, `false ↦ -1`. -/
def signZMod {q : ℕ} (b : Bool) : ZMod q :=
  if b then 1 else -1

/-- Classical isometry relation `s ~ t` on `Ω(n, q)`:
`t_{σ(j)} = ε_j · c · s_j` for some permutation `σ ∈ S_n`, signs `ε_j ∈ {±1}`,
and unit `c ∈ (ℤ / qℤ)ˣ`. By the classification of lens spaces
(Lauret and Linowitz 2024, Proposition 2.3) this means that `L(q; s)` and `L(q; t)` are
isometric. That theorem is not proved here. -/
def Isometric {n q : ℕ} (s t : Omega n q) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (c : (ZMod q)ˣ),
    ∀ j : Fin n, t (σ j) = signUnit (ε j) * c * s j

private lemma signUnit_mul_self {q : ℕ} (b : Bool) :
    (signUnit b : (ZMod q)ˣ) * signUnit b = 1 := by
  cases b <;> simp [signUnit]

private lemma signUnit_xor {q : ℕ} (b₁ b₂ : Bool) :
    (signUnit (b₁ == b₂) : (ZMod q)ˣ) = signUnit b₁ * signUnit b₂ := by
  cases b₁ <;> cases b₂ <;> simp [signUnit]

/-- `Isometric` is an equivalence relation on `Ω(n, q)`. -/
theorem isometric_equivalence (n q : ℕ) : Equivalence (@Isometric n q) where
  refl s := ⟨1, fun _ => true, 1, fun j => by simp [signUnit]⟩
  symm := by
    rintro s t ⟨σ, ε, c, h⟩
    refine ⟨σ⁻¹, fun j => ε (σ⁻¹ j), c⁻¹, fun j => ?_⟩
    have hj := h (σ⁻¹ j)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hj
    have hmul : signUnit (ε (σ⁻¹ j)) * c⁻¹ * t j =
        (signUnit (ε (σ⁻¹ j)) * signUnit (ε (σ⁻¹ j))) * (c⁻¹ * c) * s (σ⁻¹ j) := by
      rw [hj]; ac_rfl
    rw [signUnit_mul_self, inv_mul_cancel, one_mul, one_mul] at hmul
    exact hmul.symm
  trans := by
    rintro s t u ⟨σ₁, ε₁, c₁, h₁⟩ ⟨σ₂, ε₂, c₂, h₂⟩
    refine ⟨σ₁.trans σ₂, fun j => (ε₂ (σ₁ j) == ε₁ j), c₂ * c₁, fun j => ?_⟩
    change u (σ₂ (σ₁ j)) = _
    rw [h₂ (σ₁ j), h₁ j, signUnit_xor]
    ac_rfl

/-- Setoid on `Ω(n, q)` induced by lens-space isometry. -/
def isometricSetoid (n q : ℕ) : Setoid (Omega n q) where
  r := Isometric
  iseqv := isometric_equivalence n q

/-- Isometry classes `𝔏(n, q) := Ω(n, q) / ~` of `(2n - 1)`-dimensional lens spaces of order `q`. -/
abbrev LensClass (n q : ℕ) : Type := Quotient (isometricSetoid n q)

/-- Predicate that `s ∈ Ω(n, q)` has a nontrivial stabilizer in the quotient group
`H̄_{n, q} := H_{n, q} / ⟨(id, (-1, ..., -1), -1)⟩`. -/
def hasNontrivialBarStab {n q : ℕ} (s : Omega n q) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (c : (ZMod q)ˣ),
    (∀ j : Fin n, s (σ j) = signUnit (ε j) * c * s j) ∧
    ¬ (σ = 1 ∧ (((∀ j : Fin n, ε j = true) ∧ c = 1) ∨
                ((∀ j : Fin n, ε j = false) ∧ c = -1)))

/-- `H_{n, q}`-invariance of a subset of `Ω(n, q)`. -/
def IsIsometryInvariant {n q : ℕ} (B : Set (Omega n q)) : Prop :=
  ∀ s t : Omega n q, Isometric s t → s ∈ B → t ∈ B

/-- Primitive root exponential `ξ_q^k := exp(2π i k / q)`. -/
noncomputable def xi (q : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))

/-- Complex exponential `e(x) := exp(2π i x)`. -/
noncomputable def eExp (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Distance to the nearest integer `‖x‖_𝕋 := dist(x, ℤ) ∈ [0, 1/2]`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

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

/-- Spectral uniqueness of a parameter tuple `s ∈ Ω(n, q)`:
every isospectral tuple `t ∈ Ω(n, q)` is isometric to `s`. -/
def IsSpectrallyUnique {n q : ℕ} (s : Omega n q) : Prop :=
  ∀ t : Omega n q, Isospectral s t → Isometric s t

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

/-- Unsigned coordinate multiplicity `m_s(a) := #{j : s_j = ±a}`. -/
def coordMult {n q : ℕ} (s : Omega n q) (a : (ZMod q)ˣ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => s j = a ∨ s j = -a).card

/-- Maximal unsigned coordinate multiplicity `M(s) := max_a m_s(a)`. -/
def maxMult {n q : ℕ} (s : Omega n q) : ℕ :=
  Finset.univ.sup fun j : Fin n => coordMult s (s j)

/-- Off-diagonal tuple (`M(s) = 1`): `s_i ≠ ±s_j` for all `i ≠ j`. -/
def OffDiagonal {n q : ℕ} (s : Omega n q) : Prop :=
  ∀ i j : Fin n, i ≠ j → s i ≠ s j ∧ s i ≠ -s j

/-- Normalized strictly positive leading Laurent coefficient `C(s)` at `z = ξ_q`. -/
noncomputable def leadingLaurentCoeff {n : ℕ} (q : ℕ) [NeZero q] (s : Omega n q) : ℝ :=
  let M := maxMult s
  let Hmax : Finset (ZMod q)ˣ :=
    Finset.univ.filter fun h : (ZMod q)ˣ => coordMult s h⁻¹ = M
  (1 / 2 : ℝ) * ∑ h ∈ Hmax,
    ∏ i ∈ Finset.univ.filter (fun j : Fin n => h * s j ≠ 1 ∧ h * s j ≠ -1),
      (Real.cos (2 * Real.pi / (q : ℝ)) -
       Real.cos (2 * Real.pi * (((h * s i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹

/-- Complex leading Laurent limit `lim_{z → ξ_q} (z - ξ_q)^{M(s)} F_{L(q; s)}(z)`. -/
noncomputable def leadingLaurentComplex {n : ℕ} (q : ℕ) [NeZero q] (s : Omega n q) : ℂ :=
  let M := maxMult s
  ((1 - (xi q 1) ^ 2) /
    ((q : ℂ) * (xi q 1 - xi q (-1)) ^ M * (2 * xi q 1) ^ (n - M))) *
  (2 * (leadingLaurentCoeff q s : ℂ))

/-- Simple-pole residue summand `T_{s, j}(m)`. -/
noncomputable def Phi_term {n : ℕ} (q : ℕ) (s : Omega n q) (j : Fin n) (m : (ZMod q)ˣ) : ℝ :=
  ∏ i ∈ Finset.univ.erase j,
    (Real.cos (2 * Real.pi * ((m : ZMod q).val : ℝ) / (q : ℝ)) -
     Real.cos (2 * Real.pi *
       (((m * s i * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹

/-- Simple-pole trigonometric sum `Φ_s(m) := ∑_{j=1}^n T_{s, j}(m)`. -/
noncomputable def Phi {n : ℕ} (q : ℕ) (s : Omega n q) (m : (ZMod q)ˣ) : ℝ :=
  ∑ j : Fin n, Phi_term q s j m

/-- The 18 positive integers with `φ(q) ≤ 8`. -/
def totientLeEightSet : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30}

/-- The 16 all-dimension rigid orders among `φ(q) ≤ 8`. -/
def rigidTotientLeEightSet : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 24, 30}

/-- The 13 orders with `φ(q) ≤ 6`. -/
def totientLeSixSet : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18}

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

end LauretLinowitz
