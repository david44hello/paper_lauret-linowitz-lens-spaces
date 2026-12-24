module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import LauretLinowitz.Proofs.Residues
public import LauretLinowitz.Proofs.SmallTotientBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Section 3.3 Proof: All-Dimension Spectral Uniqueness for `q = 24`

Proves `sec_3_3_q24_proved`: every lens space of quotient order `q = 24` is spectrally unique
in every odd dimension `2n - 1` (`n ≥ 1`), using:
1. Pole orders at `z = ξ_8 = ξ_{24}^3` (`max(a + c, b + d)`) and `z = ξ_{12} = ξ_{24}^2`
   (`max(a + d, b + c)`).
2. Closed-form cosine gaps `D_5 = 1/√2`, `D_7 = √3/√2`, `D_{11} = (1 + √3)/√2`.
3. Elementary `3`-adic and `2`-adic residue homomorphisms `ℤ[√3] → 𝔽_3` (`u + v√3 ↦ u mod 3`)
   and `ℤ[√3] → 𝔽_2` (`u + v√3 ↦ u + v mod 2`).
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz

/-! ### 1. Elementary `ℤ[√3]` ring with canonical mod-3 and mod-2 residue homomorphisms -/

private structure ZSqrt3 where
  re : ℤ
  im : ℤ
deriving DecidableEq

private def ZSqrt3.add (x y : ZSqrt3) : ZSqrt3 := ⟨x.re + y.re, x.im + y.im⟩
private def ZSqrt3.mul (x y : ZSqrt3) : ZSqrt3 :=
  ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩
private def ZSqrt3.one : ZSqrt3 := ⟨1, 0⟩
private def ZSqrt3.two : ZSqrt3 := ⟨2, 0⟩
private def ZSqrt3.s3 : ZSqrt3 := ⟨0, 1⟩
private def ZSqrt3.oneAddS3 : ZSqrt3 := ⟨1, 1⟩
private def ZSqrt3.twoSubS3 : ZSqrt3 := ⟨2, -1⟩
private def ZSqrt3.pow (x : ZSqrt3) : ℕ → ZSqrt3
  | 0 => ZSqrt3.one
  | k + 1 => ZSqrt3.mul (ZSqrt3.pow x k) x

private noncomputable def ZSqrt3.toReal (x : ZSqrt3) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 3

private lemma ZSqrt3.toReal_add (x y : ZSqrt3) :
    (ZSqrt3.add x y).toReal = x.toReal + y.toReal := by
  unfold ZSqrt3.toReal ZSqrt3.add; push_cast; ring

private lemma ZSqrt3.toReal_mul (x y : ZSqrt3) :
    (ZSqrt3.mul x y).toReal = x.toReal * y.toReal := by
  unfold ZSqrt3.toReal ZSqrt3.mul
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination (x.im : ℝ) * (y.im : ℝ) * hsq.symm

private lemma ZSqrt3.toReal_one : ZSqrt3.one.toReal = 1 := by
  simp [ZSqrt3.toReal, ZSqrt3.one]

private lemma ZSqrt3.toReal_pow (x : ZSqrt3) (k : ℕ) :
    (ZSqrt3.pow x k).toReal = x.toReal ^ k := by
  induction k with
  | zero => simp [ZSqrt3.pow, ZSqrt3.toReal_one]
  | succ k ih => rw [ZSqrt3.pow, ZSqrt3.toReal_mul, ih, pow_succ]

private lemma ZSqrt3.toReal_injective : Function.Injective ZSqrt3.toReal := by
  intro x y h
  unfold ZSqrt3.toReal at h
  have hirr : Irrational (Real.sqrt 3) := irrational_sqrt_natCast_iff.mpr (by
    intro ⟨k, hk⟩
    have hk2 : k ≤ 2 := by nlinarith
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num at hk)
  have him : x.im = y.im := by
    by_contra hne
    have hneR : (x.im : ℝ) - (y.im : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    have heq : Real.sqrt 3 = (((y.re - x.re : ℤ) : ℚ) / ((x.im - y.im : ℤ) : ℚ) : ℚ) := by
      push_cast
      have h1 : ((x.im : ℝ) - (y.im : ℝ)) * Real.sqrt 3 = (y.re : ℝ) - (x.re : ℝ) := by linarith
      field_simp [hneR]
      linarith
    exact hirr ⟨_, heq.symm⟩
  have hre : x.re = y.re := by
    have : (x.re : ℝ) = (y.re : ℝ) := by rw [him] at h; linarith
    exact_mod_cast this
  cases x; cases y; simp_all

private def ZSqrt3.mod3 (x : ZSqrt3) : ZMod 3 := (x.re : ZMod 3)
private def ZSqrt3.mod2 (x : ZSqrt3) : ZMod 2 := ((x.re + x.im : ℤ) : ZMod 2)

private lemma ZSqrt3.mod3_add (x y : ZSqrt3) : (ZSqrt3.add x y).mod3 = x.mod3 + y.mod3 := by
  simp [ZSqrt3.mod3, ZSqrt3.add]

private lemma ZSqrt3.mod3_mul (x y : ZSqrt3) : (ZSqrt3.mul x y).mod3 = x.mod3 * y.mod3 := by
  unfold ZSqrt3.mod3 ZSqrt3.mul
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3]; ring

private lemma ZSqrt3.mod3_pow (x : ZSqrt3) (k : ℕ) : (ZSqrt3.pow x k).mod3 = x.mod3 ^ k := by
  induction k with
  | zero => simp [ZSqrt3.pow, ZSqrt3.mod3, ZSqrt3.one]
  | succ k ih => rw [ZSqrt3.pow, ZSqrt3.mod3_mul, ih, pow_succ]

private lemma ZSqrt3.mod2_add (x y : ZSqrt3) : (ZSqrt3.add x y).mod2 = x.mod2 + y.mod2 := by
  unfold ZSqrt3.mod2 ZSqrt3.add; push_cast; ring

private lemma ZSqrt3.mod2_mul (x y : ZSqrt3) : (ZSqrt3.mul x y).mod2 = x.mod2 * y.mod2 := by
  unfold ZSqrt3.mod2 ZSqrt3.mul
  push_cast
  have h3 : (3 : ZMod 2) = 1 := by decide
  rw [h3]; ring

private lemma ZSqrt3.mod2_pow (x : ZSqrt3) (k : ℕ) : (ZSqrt3.pow x k).mod2 = x.mod2 ^ k := by
  induction k with
  | zero => simp [ZSqrt3.pow, ZSqrt3.mod2, ZSqrt3.one]
  | succ k ih => rw [ZSqrt3.pow, ZSqrt3.mod2_mul, ih, pow_succ]

private lemma pow_mul_inv_pow {a : ℝ} (ha : a ≠ 0) {k m : ℕ} (hkm : k ≤ m) :
    a ^ m * (a ^ k)⁻¹ = a ^ (m - k) := by
  have hm : m = (m - k) + k := (Nat.sub_add_cancel hkm).symm
  conv_lhs => rw [hm, pow_add]
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero k ha), mul_one]

/-- Core `v_3`/`v_2` uniqueness: `√3^{-c} (1 + √3)^{-d} = √3^{-c'} (1 + √3)^{-d'}` forces `c = c' ∧ d = d'`. -/
private lemma q24_type1_unique {c d c' d' : ℕ}
    (h : (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹ =
         (Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹) :
    c = c' ∧ d = d' := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1s3 : (1 : ℝ) < 1 + Real.sqrt 3 := by linarith
  have h1s3p : (0 : ℝ) < 1 + Real.sqrt 3 := by linarith
  have hs3r : ZSqrt3.s3.toReal = Real.sqrt 3 := by simp [ZSqrt3.toReal, ZSqrt3.s3]
  have h1r : ZSqrt3.oneAddS3.toReal = 1 + Real.sqrt 3 := by simp [ZSqrt3.toReal, ZSqrt3.oneAddS3]
  have hcross : Real.sqrt 3 ^ c' * (1 + Real.sqrt 3) ^ d' =
      Real.sqrt 3 ^ c * (1 + Real.sqrt 3) ^ d := by
    have hmul := congrArg (fun x =>
      Real.sqrt 3 ^ c * (1 + Real.sqrt 3) ^ d * (Real.sqrt 3 ^ c' * (1 + Real.sqrt 3) ^ d') * x) h
    have hsne : ∀ m, Real.sqrt 3 ^ m ≠ 0 := fun m => pow_ne_zero m (ne_of_gt hs3)
    have h1ne : ∀ m, (1 + Real.sqrt 3) ^ m ≠ 0 := fun m => pow_ne_zero m (ne_of_gt h1s3p)
    have hL : Real.sqrt 3 ^ c * (1 + Real.sqrt 3) ^ d * (Real.sqrt 3 ^ c' * (1 + Real.sqrt 3) ^ d') *
        ((Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹) =
        Real.sqrt 3 ^ c' * (1 + Real.sqrt 3) ^ d' := by
      field_simp [hsne c, h1ne d]
    have hR : Real.sqrt 3 ^ c * (1 + Real.sqrt 3) ^ d * (Real.sqrt 3 ^ c' * (1 + Real.sqrt 3) ^ d') *
        ((Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹) =
        Real.sqrt 3 ^ c * (1 + Real.sqrt 3) ^ d := by
      field_simp [hsne c', h1ne d']
    rw [hL, hR] at hmul
    exact hmul
  have hc : c = c' := by
    by_contra hne
    have hcontra : ∀ {a b e : ℕ}, 0 < a →
        Real.sqrt 3 ^ a * (1 + Real.sqrt 3) ^ b = (1 + Real.sqrt 3) ^ e → False := by
      intro a b e ha heq
      let lhs := ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 a) (ZSqrt3.pow ZSqrt3.oneAddS3 b)
      let rhs := ZSqrt3.pow ZSqrt3.oneAddS3 e
      have hreal : lhs.toReal = rhs.toReal := by
        simp only [lhs, rhs, ZSqrt3.toReal_mul, ZSqrt3.toReal_pow, hs3r, h1r]
        exact heq
      have hmod := congrArg ZSqrt3.mod3 (ZSqrt3.toReal_injective hreal)
      simp only [lhs, rhs, ZSqrt3.mod3_mul, ZSqrt3.mod3_pow] at hmod
      have hm0 : ZSqrt3.s3.mod3 = 0 := by decide
      have hm1 : ZSqrt3.oneAddS3.mod3 = 1 := by decide
      rw [hm0, hm1, zero_pow (Nat.ne_of_gt ha), zero_mul, one_pow] at hmod
      exact (by decide : (0 : ZMod 3) ≠ 1) hmod
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hcontra (a := c' - c) (b := d') (e := d) (Nat.sub_pos_of_lt hlt)
      apply mul_left_cancel₀ (pow_ne_zero c (ne_of_gt hs3))
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact hcross
    · apply hcontra (a := c - c') (b := d) (e := d') (Nat.sub_pos_of_lt hgt)
      apply mul_left_cancel₀ (pow_ne_zero c' (ne_of_gt hs3))
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
      exact hcross.symm
  subst hc
  have hd_eq : (1 + Real.sqrt 3) ^ d' = (1 + Real.sqrt 3) ^ d :=
    mul_left_cancel₀ (pow_ne_zero c (ne_of_gt hs3)) hcross
  have hd : d = d' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_gt (pow_lt_pow_right₀ h1s3 hlt) hd_eq
    · exact ne_of_lt (pow_lt_pow_right₀ h1s3 hgt) hd_eq
  exact ⟨rfl, hd⟩

/-- Impossibility of `Type 2-5` matching `Type 1` when `c > d`. -/
private lemma q24_type25_vs_type1_gt {c d c' d' : ℕ} (hcd : d < c)
    (heq : (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹ +
           (Real.sqrt 3 ^ d)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹ =
           (Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹) : False := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1s3 : (1 : ℝ) < 1 + Real.sqrt 3 := by linarith
  have h1s3p : (0 : ℝ) < 1 + Real.sqrt 3 := by linarith
  have hs3ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
  have h1ne : 1 + Real.sqrt 3 ≠ 0 := ne_of_gt h1s3p
  have hs3r : ZSqrt3.s3.toReal = Real.sqrt 3 := by simp [ZSqrt3.toReal, ZSqrt3.s3]
  have h1r : ZSqrt3.oneAddS3.toReal = 1 + Real.sqrt 3 := by simp [ZSqrt3.toReal, ZSqrt3.oneAddS3]
  -- Helper: multiply `heq` by `√3^C * (1 + √3)^D` when `C ≥ c, c'` and `D ≥ c, d'`
  have hclear : ∀ C D : ℕ, c ≤ C → c' ≤ C → c ≤ D → d' ≤ D →
      Real.sqrt 3 ^ (C - c) * (1 + Real.sqrt 3) ^ (D - d) +
      Real.sqrt 3 ^ (C - d) * (1 + Real.sqrt 3) ^ (D - c) =
      Real.sqrt 3 ^ (C - c') * (1 + Real.sqrt 3) ^ (D - d') := by
    intro C D hcC hc'C hcD hd'D
    have hdC : d ≤ C := le_trans (le_of_lt hcd) hcC
    have hdD : d ≤ D := le_trans (le_of_lt hcd) hcD
    have hmul := congrArg (fun x => Real.sqrt 3 ^ C * (1 + Real.sqrt 3) ^ D * x) heq
    have hterm : ∀ k l : ℕ, k ≤ C → l ≤ D →
        Real.sqrt 3 ^ C * (1 + Real.sqrt 3) ^ D *
          ((Real.sqrt 3 ^ k)⁻¹ * ((1 + Real.sqrt 3) ^ l)⁻¹) =
        Real.sqrt 3 ^ (C - k) * (1 + Real.sqrt 3) ^ (D - l) := by
      intro k l hk hl
      calc Real.sqrt 3 ^ C * (1 + Real.sqrt 3) ^ D *
            ((Real.sqrt 3 ^ k)⁻¹ * ((1 + Real.sqrt 3) ^ l)⁻¹)
          = (Real.sqrt 3 ^ C * (Real.sqrt 3 ^ k)⁻¹) *
            ((1 + Real.sqrt 3) ^ D * ((1 + Real.sqrt 3) ^ l)⁻¹) := by ring
        _ = Real.sqrt 3 ^ (C - k) * (1 + Real.sqrt 3) ^ (D - l) := by
            rw [pow_mul_inv_pow hs3ne hk, pow_mul_inv_pow h1ne hl]
    rw [mul_add, hterm c d hcC hdD, hterm d c hdC hcD, hterm c' d' hc'C hd'D] at hmul
    exact hmul
  -- Step 1: `c' = c` via `mod3`
  have hcc' : c' = c := by
    by_contra hne
    set C := max c c'
    set D := max c d'
    have hcl := hclear C D (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
    let lhs := ZSqrt3.add
      (ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 (C - c)) (ZSqrt3.pow ZSqrt3.oneAddS3 (D - d)))
      (ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 (C - d)) (ZSqrt3.pow ZSqrt3.oneAddS3 (D - c)))
    let rhs := ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 (C - c')) (ZSqrt3.pow ZSqrt3.oneAddS3 (D - d'))
    have hreal : lhs.toReal = rhs.toReal := by
      simp only [lhs, rhs, ZSqrt3.toReal_add, ZSqrt3.toReal_mul, ZSqrt3.toReal_pow, hs3r, h1r]
      exact hcl
    have hmod := congrArg ZSqrt3.mod3 (ZSqrt3.toReal_injective hreal)
    simp only [lhs, rhs, ZSqrt3.mod3_add, ZSqrt3.mod3_mul, ZSqrt3.mod3_pow] at hmod
    have hm0 : ZSqrt3.s3.mod3 = 0 := by decide
    have hm1 : ZSqrt3.oneAddS3.mod3 = 1 := by decide
    rw [hm0, hm1, one_pow, one_pow, one_pow, mul_one, mul_one, mul_one] at hmod
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `c' < c`: `C = c`, so `C - c = 0`, `C - d > 0`, `C - c' > 0` → `1 + 0 = 0`
      have hC : C = c := max_eq_left (le_of_lt hlt)
      rw [hC, Nat.sub_self, pow_zero, zero_pow (by omega), zero_pow (by omega), add_zero] at hmod
      exact (by decide : (1 : ZMod 3) ≠ 0) hmod
    · -- `c < c'`: `C = c'`, so `C - c > 0`, `C - d > 0`, `C - c' = 0` → `0 + 0 = 1`
      have hC : C = c' := max_eq_right (le_of_lt hgt)
      rw [hC, Nat.sub_self, pow_zero, zero_pow (by omega), zero_pow (by omega), add_zero] at hmod
      exact (by decide : (0 : ZMod 3) ≠ 1) hmod
  -- Step 2: `d' = c` via `mod2`
  have hdc' : d' = c := by
    by_contra hne
    set D := max c d'
    have hcl := hclear c D le_rfl (le_of_eq hcc') (le_max_left _ _) (le_max_right _ _)
    let lhs := ZSqrt3.add
      (ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 (c - c)) (ZSqrt3.pow ZSqrt3.oneAddS3 (D - d)))
      (ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 (c - d)) (ZSqrt3.pow ZSqrt3.oneAddS3 (D - c)))
    let rhs := ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 (c - c')) (ZSqrt3.pow ZSqrt3.oneAddS3 (D - d'))
    have hreal : lhs.toReal = rhs.toReal := by
      simp only [lhs, rhs, ZSqrt3.toReal_add, ZSqrt3.toReal_mul, ZSqrt3.toReal_pow, hs3r, h1r]
      exact hcl
    have hmod := congrArg ZSqrt3.mod2 (ZSqrt3.toReal_injective hreal)
    simp only [lhs, rhs, ZSqrt3.mod2_add, ZSqrt3.mod2_mul, ZSqrt3.mod2_pow] at hmod
    have hm1 : ZSqrt3.s3.mod2 = 1 := by decide
    have hm0 : ZSqrt3.oneAddS3.mod2 = 0 := by decide
    rw [hm1, hm0, one_pow, one_pow, one_pow, one_mul, one_mul, one_mul] at hmod
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `d' < c`: `D = c`, so `D - d > 0`, `D - c = 0`, `D - d' > 0` → `0 + 1 = 0`
      have hD : D = c := max_eq_left (le_of_lt hlt)
      rw [hD, Nat.sub_self, pow_zero, zero_pow (by omega), zero_pow (by omega), zero_add] at hmod
      exact (by decide : (1 : ZMod 2) ≠ 0) hmod
    · -- `c < d'`: `D = d'`, so `D - d > 0`, `D - c > 0`, `D - d' = 0` → `0 + 0 = 1`
      have hD : D = d' := max_eq_right (le_of_lt hgt)
      rw [hD, Nat.sub_self, pow_zero, zero_pow (by omega), zero_pow (by omega), add_zero] at hmod
      exact (by decide : (0 : ZMod 2) ≠ 1) hmod
  -- Step 3: Now `c' = c` and `d' = c`, giving strict inequality contradiction!
  rw [hcc', hdc'] at heq
  have hpos2 : 0 < (Real.sqrt 3 ^ d)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹ := by positivity
  have hpow_lt : (1 + Real.sqrt 3) ^ d < (1 + Real.sqrt 3) ^ c := pow_lt_pow_right₀ h1s3 hcd
  have hinv_gt : ((1 + Real.sqrt 3) ^ c)⁻¹ < ((1 + Real.sqrt 3) ^ d)⁻¹ :=
    inv_strictAnti₀ (pow_pos h1s3p d) hpow_lt
  have hstrict : (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹ <
      (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹ :=
    mul_lt_mul_of_pos_left hinv_gt (inv_pos.mpr (pow_pos hs3 c))
  linarith

/-- For `Type 2-5` with `c = d` vs `Type 1`, `2 √3^{-c} (1 + √3)^{-c} = √3^{-c'} (1 + √3)^{-d'}`
forces `c' = c` and `d' + 2 = c`. -/
private lemma q24_type25_vs_type1_eq {c c' d' : ℕ}
    (heq : 2 * ((Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹) =
           (Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹) :
    c' = c ∧ d' + 2 = c := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1s3 : (1 : ℝ) < 1 + Real.sqrt 3 := by linarith
  have h1s3p : (0 : ℝ) < 1 + Real.sqrt 3 := by linarith
  have hs3ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
  have h1ne : 1 + Real.sqrt 3 ≠ 0 := ne_of_gt h1s3p
  have hs3r : ZSqrt3.s3.toReal = Real.sqrt 3 := by simp [ZSqrt3.toReal, ZSqrt3.s3]
  have h1r : ZSqrt3.oneAddS3.toReal = 1 + Real.sqrt 3 := by simp [ZSqrt3.toReal, ZSqrt3.oneAddS3]
  have h2r : ZSqrt3.two.toReal = 2 := by simp [ZSqrt3.toReal, ZSqrt3.two]
  have h2sr : ZSqrt3.twoSubS3.toReal = 2 - Real.sqrt 3 := by
    simp [ZSqrt3.toReal, ZSqrt3.twoSubS3]; ring
  -- Clear denominators: `2 * √3^{C - c} * (1 + √3)^{D - c} = √3^{C - c'} * (1 + √3)^{D - d'}`
  have hclear : ∀ C D : ℕ, c ≤ C → c' ≤ C → c ≤ D → d' ≤ D →
      2 * (Real.sqrt 3 ^ (C - c) * (1 + Real.sqrt 3) ^ (D - c)) =
      Real.sqrt 3 ^ (C - c') * (1 + Real.sqrt 3) ^ (D - d') := by
    intro C D hcC hc'C hcD hd'D
    have hmul := congrArg (fun x => Real.sqrt 3 ^ C * (1 + Real.sqrt 3) ^ D * x) heq
    have hterm : ∀ k l : ℕ, k ≤ C → l ≤ D →
        Real.sqrt 3 ^ C * (1 + Real.sqrt 3) ^ D *
          ((Real.sqrt 3 ^ k)⁻¹ * ((1 + Real.sqrt 3) ^ l)⁻¹) =
        Real.sqrt 3 ^ (C - k) * (1 + Real.sqrt 3) ^ (D - l) := by
      intro k l hk hl
      calc Real.sqrt 3 ^ C * (1 + Real.sqrt 3) ^ D *
            ((Real.sqrt 3 ^ k)⁻¹ * ((1 + Real.sqrt 3) ^ l)⁻¹)
          = (Real.sqrt 3 ^ C * (Real.sqrt 3 ^ k)⁻¹) *
            ((1 + Real.sqrt 3) ^ D * ((1 + Real.sqrt 3) ^ l)⁻¹) := by ring
        _ = Real.sqrt 3 ^ (C - k) * (1 + Real.sqrt 3) ^ (D - l) := by
            rw [pow_mul_inv_pow hs3ne hk, pow_mul_inv_pow h1ne hl]
    have hL : Real.sqrt 3 ^ C * (1 + Real.sqrt 3) ^ D *
        (2 * ((Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹)) =
        2 * (Real.sqrt 3 ^ (C - c) * (1 + Real.sqrt 3) ^ (D - c)) := by
      rw [← hterm c c hcC hcD]; ring
    rw [hL, hterm c' d' hc'C hd'D] at hmul
    exact hmul
  -- Step 1: `c' = c` via `mod3` (since `2 ≠ 0 mod 3`)
  have hcc' : c' = c := by
    by_contra hne
    set C := max c c'
    set D := max c d'
    have hcl := hclear C D (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
    let lhs := ZSqrt3.mul ZSqrt3.two
      (ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 (C - c)) (ZSqrt3.pow ZSqrt3.oneAddS3 (D - c)))
    let rhs := ZSqrt3.mul (ZSqrt3.pow ZSqrt3.s3 (C - c')) (ZSqrt3.pow ZSqrt3.oneAddS3 (D - d'))
    have hreal : lhs.toReal = rhs.toReal := by
      simp only [lhs, rhs, ZSqrt3.toReal_mul, ZSqrt3.toReal_pow, hs3r, h1r, h2r]
      exact hcl
    have hmod := congrArg ZSqrt3.mod3 (ZSqrt3.toReal_injective hreal)
    simp only [lhs, rhs, ZSqrt3.mod3_mul, ZSqrt3.mod3_pow] at hmod
    have hm0 : ZSqrt3.s3.mod3 = 0 := by decide
    have hm1 : ZSqrt3.oneAddS3.mod3 = 1 := by decide
    have hm2 : ZSqrt3.two.mod3 = 2 := by decide
    rw [hm0, hm1, hm2, one_pow, one_pow, mul_one, mul_one] at hmod
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hC : C = c := max_eq_left (le_of_lt hlt)
      rw [hC, Nat.sub_self, pow_zero, mul_one, zero_pow (by omega)] at hmod
      exact (by decide : (2 : ZMod 3) ≠ 0) hmod
    · have hC : C = c' := max_eq_right (le_of_lt hgt)
      rw [hC, Nat.sub_self, pow_zero, zero_pow (by omega), mul_zero] at hmod
      exact (by decide : (0 : ZMod 3) ≠ 1) hmod
  -- Step 2: `d' + 2 = c` using `2 = (1 + √3)^2 * (2 - √3)` and `mod2`
  have h2eq : (2 : ℝ) = (1 + Real.sqrt 3) ^ 2 * (2 - Real.sqrt 3) := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination Real.sqrt 3 * hsq
  have hd'2 : d' + 2 = c := by
    by_contra hne
    have hbase : 2 * (1 + Real.sqrt 3) ^ d' = (1 + Real.sqrt 3) ^ c := by
      have hcl := hclear c (c + d') le_rfl (le_of_eq hcc') (Nat.le_add_right c d') (Nat.le_add_left d' c)
      rw [hcc'] at hcl
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel_left, Nat.add_sub_cancel] at hcl
      exact hcl
    rw [h2eq] at hbase
    have hpow : (1 + Real.sqrt 3) ^ (d' + 2) * (2 - Real.sqrt 3) = (1 + Real.sqrt 3) ^ c := by
      rw [pow_add]; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `d' + 2 < c`: cancel `(1 + √3)^(d' + 2)` → `2 - √3 = (1 + √3)^(c - (d' + 2))`
      have hcan : 2 - Real.sqrt 3 = (1 + Real.sqrt 3) ^ (c - (d' + 2)) := by
        apply mul_left_cancel₀ (pow_ne_zero (d' + 2) h1ne)
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hpow
      have hreal : ZSqrt3.twoSubS3.toReal = (ZSqrt3.pow ZSqrt3.oneAddS3 (c - (d' + 2))).toReal := by
        rw [ZSqrt3.toReal_pow, h2sr, h1r]; exact hcan
      have hmod := congrArg ZSqrt3.mod2 (ZSqrt3.toReal_injective hreal)
      rw [ZSqrt3.mod2_pow] at hmod
      have hm2s : ZSqrt3.twoSubS3.mod2 = 1 := by decide
      have hm0 : ZSqrt3.oneAddS3.mod2 = 0 := by decide
      rw [hm2s, hm0, zero_pow (by omega)] at hmod
      exact (by decide : (1 : ZMod 2) ≠ 0) hmod
    · -- `c < d' + 2`: cancel `(1 + √3)^c` → `(1 + √3)^(d' + 2 - c) * (2 - √3) = 1`
      have hcan : (1 + Real.sqrt 3) ^ (d' + 2 - c) * (2 - Real.sqrt 3) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero c h1ne)
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one]
        exact hpow
      let lhs := ZSqrt3.mul (ZSqrt3.pow ZSqrt3.oneAddS3 (d' + 2 - c)) ZSqrt3.twoSubS3
      have hreal : lhs.toReal = ZSqrt3.one.toReal := by
        rw [ZSqrt3.toReal_mul, ZSqrt3.toReal_pow, ZSqrt3.toReal_one, h1r, h2sr]; exact hcan
      have hmod := congrArg ZSqrt3.mod2 (ZSqrt3.toReal_injective hreal)
      rw [ZSqrt3.mod2_mul, ZSqrt3.mod2_pow] at hmod
      have hm1 : ZSqrt3.one.mod2 = 1 := by decide
      have hm0 : ZSqrt3.oneAddS3.mod2 = 0 := by decide
      rw [hm0, hm1, zero_pow (by omega), zero_mul] at hmod
      exact (by decide : (0 : ZMod 2) ≠ 1) hmod
  exact ⟨hcc', hd'2⟩

/-! ### 2. Closed-form cosine values at `q = 24` -/

private lemma cos_pi_div_12 :
    Real.cos (Real.pi / 12) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
  have harg : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
  rw [harg, Real.cos_sub, Real.cos_pi_div_three, Real.cos_pi_div_four,
      Real.sin_pi_div_three, Real.sin_pi_div_four]
  have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  linarith

private lemma cos_5pi_div_12 :
    Real.cos (5 * Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
  have harg : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  rw [harg, Real.cos_add, Real.cos_pi_div_four, Real.cos_pi_div_six,
      Real.sin_pi_div_four, Real.sin_pi_div_six]
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  linarith

private lemma q24_D5 :
    Real.cos (2 * Real.pi / 24) - Real.cos (2 * Real.pi * 5 / 24) = (Real.sqrt 2)⁻¹ := by
  have h1 : 2 * Real.pi / 24 = Real.pi / 12 := by ring
  have h2 : 2 * Real.pi * 5 / 24 = 5 * Real.pi / 12 := by ring
  rw [h1, h2, cos_pi_div_12, cos_5pi_div_12]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  linarith

private lemma q24_D7 :
    Real.cos (2 * Real.pi / 24) - Real.cos (2 * Real.pi * 7 / 24) = Real.sqrt 3 * (Real.sqrt 2)⁻¹ := by
  have h1 : 2 * Real.pi / 24 = Real.pi / 12 := by ring
  have h2 : 2 * Real.pi * 7 / 24 = Real.pi - 5 * Real.pi / 12 := by ring
  rw [h1, h2, Real.cos_pi_sub, cos_pi_div_12, cos_5pi_div_12]
  have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  have h62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    calc Real.sqrt 6 * Real.sqrt 2 = Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 2) := by
          rw [← h6]; ring
      _ = 2 * Real.sqrt 3 := by rw [hsq]; ring
  linarith

private lemma q24_D11 :
    Real.cos (2 * Real.pi / 24) - Real.cos (2 * Real.pi * 11 / 24) =
      (1 + Real.sqrt 3) * (Real.sqrt 2)⁻¹ := by
  have h1 : 2 * Real.pi / 24 = Real.pi / 12 := by ring
  have h2 : 2 * Real.pi * 11 / 24 = Real.pi - Real.pi / 12 := by ring
  rw [h1, h2, Real.cos_pi_sub, cos_pi_div_12]
  have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  have h62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    calc Real.sqrt 6 * Real.sqrt 2 = Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 2) := by
          rw [← h6]; ring
      _ = 2 * Real.sqrt 3 := by rw [hsq]; ring
  linarith

/-! ### 3. Intermediate pole orders at `z = ξ_8 = ξ_{24}^3` and `z = ξ_{12} = ξ_{24}^2` -/

private def u24_1 : (ZMod 24)ˣ := mkZModUnit 1 1 rfl rfl
private def u24_5 : (ZMod 24)ˣ := mkZModUnit 5 5 rfl rfl
private def u24_7 : (ZMod 24)ˣ := mkZModUnit 7 7 rfl rfl
private def u24_11 : (ZMod 24)ˣ := mkZModUnit 11 11 rfl rfl

private lemma u24_cover (u : (ZMod 24)ˣ) :
    u = u24_1 ∨ u = -u24_1 ∨ u = u24_5 ∨ u = -u24_5 ∨
    u = u24_7 ∨ u = -u24_7 ∨ u = u24_11 ∨ u = -u24_11 := by
  revert u; decide

private lemma q24_pole_order_xi8 {n : ℕ} (hn : 1 ≤ n) (s t : Omega n 24) (hiso : Isospectral s t) :
    max (coordMult s u24_1 + coordMult s u24_7) (coordMult s u24_5 + coordMult s u24_11) =
    max (coordMult t u24_1 + coordMult t u24_7) (coordMult t u24_5 + coordMult t u24_11) := by
  have hlim : ∀ u : Omega n 24,
      let M := max (coordMult u u24_1 + coordMult u u24_7) (coordMult u u24_5 + coordMult u u24_11)
      ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun z : ℂ => (z - xi 24 3) ^ M * spectralGenFun 24 u z)
          (nhdsWithin (xi 24 3) {xi 24 3}ᶜ) (nhds L) := by
    intro u
    set a := coordMult u u24_1
    set b := coordMult u u24_5
    set c := coordMult u u24_7
    set d := coordMult u u24_11
    set M := max (a + c) (b + d)
    have hdisj17 : Disjoint (Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1)
        (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact (by decide : ¬ _) (h1.symm.trans h2)
    have hdisj511 : Disjoint (Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5)
        (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact (by decide : ¬ _) (h1.symm.trans h2)
    have hhit_3 : ∀ x : ZMod 24, x = 3 ∨ x = 21 →
        (poleHitSet 24 3 x u).card = a + c := by
      intro x hx
      have heq : poleHitSet 24 3 x u =
          (Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1) ∪
          (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7) := by
        ext j
        simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hdec : ∀ (xv : ZMod 24) (uv : (ZMod 24)ˣ), (xv = 3 ∨ xv = 21) →
            ((xv * (uv : ZMod 24) = 3 ∨ xv * (uv : ZMod 24) = -3) ↔
             (uv = u24_1 ∨ uv = -u24_1) ∨ (uv = u24_7 ∨ uv = -u24_7)) := by decide
        exact hdec x (u j) hx
      rw [heq, Finset.card_union_of_disjoint hdisj17]; rfl
    have hhit_9 : ∀ x : ZMod 24, x = 9 ∨ x = 15 →
        (poleHitSet 24 3 x u).card = b + d := by
      intro x hx
      have heq : poleHitSet 24 3 x u =
          (Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5) ∪
          (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11) := by
        ext j
        simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hdec : ∀ (xv : ZMod 24) (uv : (ZMod 24)ˣ), (xv = 9 ∨ xv = 15) →
            ((xv * (uv : ZMod 24) = 3 ∨ xv * (uv : ZMod 24) = -3) ↔
             (uv = u24_5 ∨ uv = -u24_5) ∨ (uv = u24_11 ∨ uv = -u24_11)) := by decide
        exact hdec x (u j) hx
      rw [heq, Finset.card_union_of_disjoint hdisj511]; rfl
    have hhit_other : ∀ x : ZMod 24, x ≠ 3 → x ≠ 21 → x ≠ 9 → x ≠ 15 →
        poleHitSet 24 3 x u = ∅ := by
      intro x h1 h2 h3 h4
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdec : ∀ (xv : ZMod 24) (uv : (ZMod 24)ˣ),
          xv ≠ 3 → xv ≠ 21 → xv ≠ 9 → xv ≠ 15 →
          ¬ (xv * (uv : ZMod 24) = 3 ∨ xv * (uv : ZMod 24) = -3) := by decide
      exact hdec x (u j) h1 h2 h3 h4 hj
    have hMle : ∀ x : ZMod 24, (poleHitSet 24 3 x u).card ≤ M := by
      intro x
      by_cases h1 : x = 3 ∨ x = 21
      · rw [hhit_3 x h1]; exact le_max_left _ _
      · by_cases h2 : x = 9 ∨ x = 15
        · rw [hhit_9 x h2]; exact le_max_right _ _
        · push Not at h1 h2
          rw [hhit_other x h1.1 h1.2 h2.1 h2.2]; simp
    have hbase := tendsto_laurent_at_xi 24 (by decide) u 3 (by decide) M hMle
    have h3v : ((3 : ZMod 24).val : ℤ) = 3 := by decide
    rw [h3v] at hbase
    refine ⟨_, ?_, hbase⟩
    -- Nonzero limit: prefactor ≠ 0 and every summand is strictly positive real times common nonzero factor
    have h1xi : 1 - (xi 24 3) ^ 2 ≠ 0 := by
      intro h0
      have hsq : xi 24 3 = xi 24 (-3) := by
        have hsq1 : (xi 24 3) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        calc xi 24 3 = (xi 24 3) ^ 2 * (xi 24 3)⁻¹ := by
              rw [sq, mul_assoc, mul_inv_cancel₀ (xi_ne_zero 24 3), mul_one]
          _ = xi 24 (-3) := by rw [hsq1, one_mul, xi_neg]
      have hz := (xi_eq_xi_iff 24 (by decide) 3 (-3)).mp hsq
      exact (by decide : ((3 : ℤ) : ZMod 24) ≠ ((-3 : ℤ) : ZMod 24)) hz
    have hsub : xi 24 3 - xi 24 (-3) ≠ 0 := by
      intro h0
      have hz := (xi_eq_xi_iff 24 (by decide) 3 (-3)).mp (sub_eq_zero.mp h0)
      exact (by decide : ((3 : ℤ) : ZMod 24) ≠ ((-3 : ℤ) : ZMod 24)) hz
    have h2xi : 2 * xi 24 3 ≠ 0 := mul_ne_zero two_ne_zero (xi_ne_zero 24 3)
    have hMpos : 1 ≤ M := by
      have hsum : a + b + c + d = n := by
        have hdisj : Disjoint
            ((Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1) ∪
             (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7))
            ((Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5) ∪
             (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          have hdec : ∀ uv : (ZMod 24)ˣ,
              ¬ (((uv = u24_1 ∨ uv = -u24_1) ∨ (uv = u24_7 ∨ uv = -u24_7)) ∧
                 ((uv = u24_5 ∨ uv = -u24_5) ∨ (uv = u24_11 ∨ uv = -u24_11))) := by decide
          exact hdec (u j) ⟨hj1, hj2⟩
        have hun : ((Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1) ∪
             (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7)) ∪
            ((Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5) ∪
             (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11)) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases u24_cover (u j) with h | h | h | h | h | h | h | h <;> simp [h]
        have hcard := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj17,
            Finset.card_union_of_disjoint hdisj511, Finset.card_univ, Fintype.card_fin] at hcard
        change (a + c) + (b + d) = n at hcard
        omega
      omega
    -- Factor out common nonzero complex constant and show the remaining real sum is > 0
    have hfactor_pos : ∀ x : ZMod 24, (poleHitSet 24 3 x u).card = M →
        ∀ i ∈ Finset.univ \ poleHitSet 24 3 x u,
          0 < Real.cos (2 * Real.pi * ((3 : ZMod 24).val : ℝ) / 24) -
              Real.cos (2 * Real.pi * ((x * (u i : ZMod 24)).val : ℝ) / 24) := by
      intro x hx i hi
      have hx_mem : x = 3 ∨ x = 21 ∨ x = 9 ∨ x = 15 := by
        by_contra hnot; push Not at hnot
        rw [hhit_other x hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2] at hx
        simp at hx; omega
      simp only [Finset.mem_sdiff, Finset.mem_univ, poleHitSet, Finset.mem_filter, true_and] at hi
      have hval9 : (x * (u i : ZMod 24)).val = 9 ∨ (x * (u i : ZMod 24)).val = 15 := by
        have hdec : ∀ (xv : ZMod 24) (uv : (ZMod 24)ˣ),
            (xv = 3 ∨ xv = 21 ∨ xv = 9 ∨ xv = 15) →
            ¬ (xv * (uv : ZMod 24) = 3 ∨ xv * (uv : ZMod 24) = -3) →
            (xv * (uv : ZMod 24)).val = 9 ∨ (xv * (uv : ZMod 24)).val = 15 := by decide
        exact hdec x (u i) hx_mem hi
      have h3v : (3 : ZMod 24).val = 3 := by decide
      rw [h3v]; push_cast
      have hpi4 : 2 * Real.pi * 3 / 24 = Real.pi / 4 := by ring
      rw [hpi4, Real.cos_pi_div_four]
      rcases hval9 with hv | hv <;> rw [hv]
      · have h34 : 2 * Real.pi * ((9 : ℕ) : ℝ) / 24 = Real.pi - Real.pi / 4 := by push_cast; ring
        rw [h34, Real.cos_pi_sub, Real.cos_pi_div_four, sub_neg_eq_add]; positivity
      · have h54 : 2 * Real.pi * ((15 : ℕ) : ℝ) / 24 = Real.pi / 4 + Real.pi := by push_cast; ring
        rw [h54, Real.cos_add_pi, Real.cos_pi_div_four, sub_neg_eq_add]; positivity
    have hnonempty : (Finset.univ.filter fun x : ZMod 24 => (poleHitSet 24 3 x u).card = M).Nonempty := by
      by_cases hge : b + d ≤ a + c
      · exact ⟨3, by simp [hhit_3 3 (Or.inl rfl), M, max_eq_left hge]⟩
      · exact ⟨9, by simp [hhit_9 9 (Or.inl rfl), M, max_eq_right (le_of_not_ge hge)]⟩
    have hsum_eq :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 24 => (poleHitSet 24 3 x u).card = M),
          (((xi 24 3 - xi 24 (-3)) ^ M)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet 24 3 x u,
             (2 * xi 24 3 *
               ((Real.cos (2 * Real.pi * ((3 : ZMod 24).val : ℝ) / ((24 : ℕ) : ℝ)) -
                 Real.cos (2 * Real.pi * ((x * (u i : ZMod 24)).val : ℝ) / ((24 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹) =
        (((xi 24 3 - xi 24 (-3)) ^ M)⁻¹ * (2 * xi 24 3)⁻¹ ^ (n - M)) *
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod 24 => (poleHitSet 24 3 x u).card = M),
            ∏ i ∈ Finset.univ \ poleHitSet 24 3 x u,
              (Real.cos (2 * Real.pi * ((3 : ZMod 24).val : ℝ) / 24) -
               Real.cos (2 * Real.pi * ((x * (u i : ZMod 24)).val : ℝ) / 24))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hcard : (Finset.univ \ poleHitSet 24 3 x u).card = n - M := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hx]
      simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      ring
    rw [hsum_eq]
    have hreal_pos : (0 : ℝ) <
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 24 => (poleHitSet 24 3 x u).card = M),
          ∏ i ∈ Finset.univ \ poleHitSet 24 3 x u,
            (Real.cos (2 * Real.pi * ((3 : ZMod 24).val : ℝ) / 24) -
             Real.cos (2 * Real.pi * ((x * (u i : ZMod 24)).val : ℝ) / 24))⁻¹ := by
      refine Finset.sum_pos (fun x hx => Finset.prod_pos fun i hi => inv_pos.mpr ?_) hnonempty
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hfactor_pos x hx i hi
    refine mul_ne_zero (div_ne_zero h1xi (by norm_num))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero M hsub)) (pow_ne_zero _ (inv_ne_zero h2xi)))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hreal_pos)))
  obtain ⟨Ls, hLs, hts⟩ := hlim s
  obtain ⟨Lt, hLt, htt⟩ := hlim t
  exact (isospectral_pole_limit_eq (by decide) s t hiso (xi 24 3) _ _ Ls Lt hLs hLt hts htt).1

private lemma q24_pole_order_xi12 {n : ℕ} (hn : 1 ≤ n) (s t : Omega n 24) (hiso : Isospectral s t) :
    max (coordMult s u24_1 + coordMult s u24_11) (coordMult s u24_5 + coordMult s u24_7) =
    max (coordMult t u24_1 + coordMult t u24_11) (coordMult t u24_5 + coordMult t u24_7) := by
  have hlim : ∀ u : Omega n 24,
      let M := max (coordMult u u24_1 + coordMult u u24_11) (coordMult u u24_5 + coordMult u u24_7)
      ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun z : ℂ => (z - xi 24 2) ^ M * spectralGenFun 24 u z)
          (nhdsWithin (xi 24 2) {xi 24 2}ᶜ) (nhds L) := by
    intro u
    set a := coordMult u u24_1
    set b := coordMult u u24_5
    set c := coordMult u u24_7
    set d := coordMult u u24_11
    set M := max (a + d) (b + c)
    have hdisj111 : Disjoint (Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1)
        (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact (by decide : ¬ _) (h1.symm.trans h2)
    have hdisj57 : Disjoint (Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5)
        (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact (by decide : ¬ _) (h1.symm.trans h2)
    have hhit_2 : ∀ x : ZMod 24, x = 2 ∨ x = 22 →
        (poleHitSet 24 2 x u).card = a + d := by
      intro x hx
      have heq : poleHitSet 24 2 x u =
          (Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1) ∪
          (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11) := by
        ext j
        simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hdec : ∀ (xv : ZMod 24) (uv : (ZMod 24)ˣ), (xv = 2 ∨ xv = 22) →
            ((xv * (uv : ZMod 24) = 2 ∨ xv * (uv : ZMod 24) = -2) ↔
             (uv = u24_1 ∨ uv = -u24_1) ∨ (uv = u24_11 ∨ uv = -u24_11)) := by decide
        exact hdec x (u j) hx
      rw [heq, Finset.card_union_of_disjoint hdisj111]; rfl
    have hhit_10 : ∀ x : ZMod 24, x = 10 ∨ x = 14 →
        (poleHitSet 24 2 x u).card = b + c := by
      intro x hx
      have heq : poleHitSet 24 2 x u =
          (Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5) ∪
          (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7) := by
        ext j
        simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hdec : ∀ (xv : ZMod 24) (uv : (ZMod 24)ˣ), (xv = 10 ∨ xv = 14) →
            ((xv * (uv : ZMod 24) = 2 ∨ xv * (uv : ZMod 24) = -2) ↔
             (uv = u24_5 ∨ uv = -u24_5) ∨ (uv = u24_7 ∨ uv = -u24_7)) := by decide
        exact hdec x (u j) hx
      rw [heq, Finset.card_union_of_disjoint hdisj57]; rfl
    have hhit_other : ∀ x : ZMod 24, x ≠ 2 → x ≠ 22 → x ≠ 10 → x ≠ 14 →
        poleHitSet 24 2 x u = ∅ := by
      intro x h1 h2 h3 h4
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdec : ∀ (xv : ZMod 24) (uv : (ZMod 24)ˣ),
          xv ≠ 2 → xv ≠ 22 → xv ≠ 10 → xv ≠ 14 →
          ¬ (xv * (uv : ZMod 24) = 2 ∨ xv * (uv : ZMod 24) = -2) := by decide
      exact hdec x (u j) h1 h2 h3 h4 hj
    have hMle : ∀ x : ZMod 24, (poleHitSet 24 2 x u).card ≤ M := by
      intro x
      by_cases h1 : x = 2 ∨ x = 22
      · rw [hhit_2 x h1]; exact le_max_left _ _
      · by_cases h2 : x = 10 ∨ x = 14
        · rw [hhit_10 x h2]; exact le_max_right _ _
        · push Not at h1 h2
          rw [hhit_other x h1.1 h1.2 h2.1 h2.2]; simp
    have hbase := tendsto_laurent_at_xi 24 (by decide) u 2 (by decide) M hMle
    have h2v : ((2 : ZMod 24).val : ℤ) = 2 := by decide
    rw [h2v] at hbase
    refine ⟨_, ?_, hbase⟩
    have h1xi : 1 - (xi 24 2) ^ 2 ≠ 0 := by
      intro h0
      have hsq : xi 24 2 = xi 24 (-2) := by
        have hsq1 : (xi 24 2) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        calc xi 24 2 = (xi 24 2) ^ 2 * (xi 24 2)⁻¹ := by
              rw [sq, mul_assoc, mul_inv_cancel₀ (xi_ne_zero 24 2), mul_one]
          _ = xi 24 (-2) := by rw [hsq1, one_mul, xi_neg]
      have hz := (xi_eq_xi_iff 24 (by decide) 2 (-2)).mp hsq
      exact (by decide : ((2 : ℤ) : ZMod 24) ≠ ((-2 : ℤ) : ZMod 24)) hz
    have hsub : xi 24 2 - xi 24 (-2) ≠ 0 := by
      intro h0
      have hz := (xi_eq_xi_iff 24 (by decide) 2 (-2)).mp (sub_eq_zero.mp h0)
      exact (by decide : ((2 : ℤ) : ZMod 24) ≠ ((-2 : ℤ) : ZMod 24)) hz
    have h2xi : 2 * xi 24 2 ≠ 0 := mul_ne_zero two_ne_zero (xi_ne_zero 24 2)
    have hMpos : 1 ≤ M := by
      have hsum : (a + d) + (b + c) = n := by
        have hdisj : Disjoint
            ((Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1) ∪
             (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11))
            ((Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5) ∪
             (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          have hdec : ∀ uv : (ZMod 24)ˣ,
              ¬ (((uv = u24_1 ∨ uv = -u24_1) ∨ (uv = u24_11 ∨ uv = -u24_11)) ∧
                 ((uv = u24_5 ∨ uv = -u24_5) ∨ (uv = u24_7 ∨ uv = -u24_7))) := by decide
          exact hdec (u j) ⟨hj1, hj2⟩
        have hun : ((Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1) ∪
             (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11)) ∪
            ((Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5) ∪
             (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7)) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases u24_cover (u j) with h | h | h | h | h | h | h | h <;> simp [h]
        have hcard := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj111,
            Finset.card_union_of_disjoint hdisj57, Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard
      omega
    have hfactor_pos : ∀ x : ZMod 24, (poleHitSet 24 2 x u).card = M →
        ∀ i ∈ Finset.univ \ poleHitSet 24 2 x u,
          0 < Real.cos (2 * Real.pi * ((2 : ZMod 24).val : ℝ) / 24) -
              Real.cos (2 * Real.pi * ((x * (u i : ZMod 24)).val : ℝ) / 24) := by
      intro x hx i hi
      have hx_mem : x = 2 ∨ x = 22 ∨ x = 10 ∨ x = 14 := by
        by_contra hnot; push Not at hnot
        rw [hhit_other x hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2] at hx
        simp at hx; omega
      simp only [Finset.mem_sdiff, Finset.mem_univ, poleHitSet, Finset.mem_filter, true_and] at hi
      have hval10 : (x * (u i : ZMod 24)).val = 10 ∨ (x * (u i : ZMod 24)).val = 14 := by
        have hdec : ∀ (xv : ZMod 24) (uv : (ZMod 24)ˣ),
            (xv = 2 ∨ xv = 22 ∨ xv = 10 ∨ xv = 14) →
            ¬ (xv * (uv : ZMod 24) = 2 ∨ xv * (uv : ZMod 24) = -2) →
            (xv * (uv : ZMod 24)).val = 10 ∨ (xv * (uv : ZMod 24)).val = 14 := by decide
        exact hdec x (u i) hx_mem hi
      have h2v : (2 : ZMod 24).val = 2 := by decide
      rw [h2v]; push_cast
      have hpi6 : 2 * Real.pi * 2 / 24 = Real.pi / 6 := by ring
      rw [hpi6, Real.cos_pi_div_six]
      rcases hval10 with hv | hv <;> rw [hv]
      · have h56 : 2 * Real.pi * ((10 : ℕ) : ℝ) / 24 = Real.pi - Real.pi / 6 := by push_cast; ring
        rw [h56, Real.cos_pi_sub, Real.cos_pi_div_six, sub_neg_eq_add]; positivity
      · have h76 : 2 * Real.pi * ((14 : ℕ) : ℝ) / 24 = Real.pi / 6 + Real.pi := by push_cast; ring
        rw [h76, Real.cos_add_pi, Real.cos_pi_div_six, sub_neg_eq_add]; positivity
    have hnonempty : (Finset.univ.filter fun x : ZMod 24 => (poleHitSet 24 2 x u).card = M).Nonempty := by
      by_cases hge : b + c ≤ a + d
      · exact ⟨2, by simp [hhit_2 2 (Or.inl rfl), M, max_eq_left hge]⟩
      · exact ⟨10, by simp [hhit_10 10 (Or.inl rfl), M, max_eq_right (le_of_not_ge hge)]⟩
    have hsum_eq :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 24 => (poleHitSet 24 2 x u).card = M),
          (((xi 24 2 - xi 24 (-2)) ^ M)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet 24 2 x u,
             (2 * xi 24 2 *
               ((Real.cos (2 * Real.pi * ((2 : ZMod 24).val : ℝ) / ((24 : ℕ) : ℝ)) -
                 Real.cos (2 * Real.pi * ((x * (u i : ZMod 24)).val : ℝ) / ((24 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹) =
        (((xi 24 2 - xi 24 (-2)) ^ M)⁻¹ * (2 * xi 24 2)⁻¹ ^ (n - M)) *
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod 24 => (poleHitSet 24 2 x u).card = M),
            ∏ i ∈ Finset.univ \ poleHitSet 24 2 x u,
              (Real.cos (2 * Real.pi * ((2 : ZMod 24).val : ℝ) / 24) -
               Real.cos (2 * Real.pi * ((x * (u i : ZMod 24)).val : ℝ) / 24))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hcard : (Finset.univ \ poleHitSet 24 2 x u).card = n - M := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hx]
      simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      ring
    rw [hsum_eq]
    have hreal_pos : (0 : ℝ) <
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 24 => (poleHitSet 24 2 x u).card = M),
          ∏ i ∈ Finset.univ \ poleHitSet 24 2 x u,
            (Real.cos (2 * Real.pi * ((2 : ZMod 24).val : ℝ) / 24) -
             Real.cos (2 * Real.pi * ((x * (u i : ZMod 24)).val : ℝ) / 24))⁻¹ := by
      refine Finset.sum_pos (fun x hx => Finset.prod_pos fun i hi => inv_pos.mpr ?_) hnonempty
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hfactor_pos x hx i hi
    refine mul_ne_zero (div_ne_zero h1xi (by norm_num))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero M hsub)) (pow_ne_zero _ (inv_ne_zero h2xi)))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hreal_pos)))
  obtain ⟨Ls, hLs, hts⟩ := hlim s
  obtain ⟨Lt, hLt, htt⟩ := hlim t
  exact (isospectral_pole_limit_eq (by decide) s t hiso (xi 24 2) _ _ Ls Lt hLs hLt hts htt).1

/-! ### 4. Complete classification of `q = 24` -/

private lemma max_pair_eq {a c d c' d' : ℕ} (h1 : c + d = c' + d')
    (h2 : max (a + c) (a + d) = max (a + c') (a + d')) :
    (c = c' ∧ d = d') ∨ (c = d' ∧ d = c') := by
  omega

theorem sec_3_3_q24_proved (n : ℕ) (hn : 1 ≤ n) (s t : Omega n 24) (hiso : Isospectral s t) :
    Isometric s t := by
  have hcos_neg24 : ∀ u : (ZMod 24)ˣ,
      Real.cos (2 * Real.pi * (((-u : (ZMod 24)ˣ) : ZMod 24).val : ℝ) / 24) =
      Real.cos (2 * Real.pi * ((u : ZMod 24).val : ℝ) / 24) := by
    intro u
    have h1 := xi_add_xi_neg 24 (((u : ZMod 24).val : ℕ) : ℤ)
    have h2 := xi_add_xi_neg 24 ((((-u : (ZMod 24)ˣ) : ZMod 24).val : ℕ) : ℤ)
    have hxi1 : xi 24 ((((-u : (ZMod 24)ˣ) : ZMod 24).val : ℕ) : ℤ) =
        xi 24 (-(((u : ZMod 24).val : ℕ) : ℤ)) := by
      apply xi_eq_of_zmod_eq 24 (by decide); simp
    have hxi2 : xi 24 (-((((-u : (ZMod 24)ˣ) : ZMod 24).val : ℕ) : ℤ)) =
        xi 24 (((u : ZMod 24).val : ℕ) : ℤ) := by
      apply xi_eq_of_zmod_eq 24 (by decide); simp
    rw [hxi1, hxi2, add_comm] at h2
    have heqC : (2 : ℂ) * (Real.cos (2 * Real.pi * (((-u : (ZMod 24)ˣ) : ZMod 24).val : ℝ) / 24) : ℂ) =
        (2 : ℂ) * (Real.cos (2 * Real.pi * ((u : ZMod 24).val : ℝ) / 24) : ℂ) := by
      simpa [Int.cast_natCast] using h2.symm.trans h1
    have heqR : 2 * Real.cos (2 * Real.pi * (((-u : (ZMod 24)ˣ) : ZMod 24).val : ℝ) / 24) =
        2 * Real.cos (2 * Real.pi * ((u : ZMod 24).val : ℝ) / 24) := by exact_mod_cast heqC
    linarith
  have hsum24 : ∀ u : Omega n 24,
      coordMult u u24_1 + coordMult u u24_5 + coordMult u u24_7 + coordMult u u24_11 = n := by
    intro u
    have hdisj : ∀ a b : (ZMod 24)ˣ, a ≠ b → a ≠ -b →
        Disjoint (Finset.univ.filter fun j : Fin n => u j = a ∨ u j = -a)
                 (Finset.univ.filter fun j : Fin n => u j = b ∨ u j = -b) := by
      intro a b h1 h2
      rw [Finset.disjoint_filter]; intro j _ ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact h1 (ha.symm.trans hb)
      · exact h2 (ha.symm.trans hb)
      · exact h2 (neg_eq_iff_eq_neg.mp (ha.symm.trans hb))
      · exact h1 (neg_injective (ha.symm.trans hb))
    have d15 := hdisj u24_1 u24_5 (by decide) (by decide)
    have d17 := hdisj u24_1 u24_7 (by decide) (by decide)
    have d111 := hdisj u24_1 u24_11 (by decide) (by decide)
    have d57 := hdisj u24_5 u24_7 (by decide) (by decide)
    have d511 := hdisj u24_5 u24_11 (by decide) (by decide)
    have d711 := hdisj u24_7 u24_11 (by decide) (by decide)
    unfold coordMult
    rw [← Finset.card_union_of_disjoint d15,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d17, d57⟩),
        ← Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d111, d511⟩, d711⟩)]
    have hun :
        (((Finset.univ.filter fun j : Fin n => u j = u24_1 ∨ u j = -u24_1) ∪
          (Finset.univ.filter fun j : Fin n => u j = u24_5 ∨ u j = -u24_5)) ∪
         (Finset.univ.filter fun j : Fin n => u j = u24_7 ∨ u j = -u24_7)) ∪
        (Finset.univ.filter fun j : Fin n => u j = u24_11 ∨ u j = -u24_11) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases u24_cover (u j) with h | h | h | h | h | h | h | h <;> simp [h]
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have hmax24 : ∀ u : Omega n 24,
      maxMult u = max (max (coordMult u u24_1) (coordMult u u24_5))
                      (max (coordMult u u24_7) (coordMult u u24_11)) := by
    intro u
    apply le_antisymm
    · apply Finset.sup_le; intro j _
      rcases u24_cover (u j) with h | h | h | h | h | h | h | h
      · rw [h]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [h, coordMult_neg]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [h]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · rw [h, coordMult_neg]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · rw [h]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [h, coordMult_neg]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [h]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · rw [h, coordMult_neg]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact max_le (max_le (coordMult_le_maxMult u u24_1) (coordMult_le_maxMult u u24_5))
        (max_le (coordMult_le_maxMult u u24_7) (coordMult_le_maxMult u u24_11))
  -- Normalize any tuple `u` so `m_u(1) = maxMult u`
  have hnorm : ∀ u : Omega n 24, ∃ u' : Omega n 24, Isometric u u' ∧ coordMult u' u24_1 = maxMult u' := by
    intro u
    have hpick : ∃ c : (ZMod 24)ˣ, coordMult u c = maxMult u := by
      rw [hmax24 u]
      by_cases h1 : max (coordMult u u24_1) (coordMult u u24_5) ≥
          max (coordMult u u24_7) (coordMult u u24_11)
      · by_cases h1a : coordMult u u24_1 ≥ coordMult u u24_5
        · exact ⟨u24_1, by omega⟩
        · exact ⟨u24_5, by omega⟩
      · by_cases h2a : coordMult u u24_7 ≥ coordMult u u24_11
        · exact ⟨u24_7, by omega⟩
        · exact ⟨u24_11, by omega⟩
    rcases hpick with ⟨c, hc⟩
    let u' : Omega n 24 := fun j => c⁻¹ * u j
    have hiso' : Isometric u u' := ⟨1, fun _ => true, c⁻¹, fun j => by simp [u', signUnit]⟩
    have hcm : coordMult u' u24_1 = coordMult u c := by
      unfold coordMult; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, u']
      constructor
      · rintro (h1 | h2)
        · left; calc u j = c * (c⁻¹ * u j) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
            _ = c * u24_1 := by rw [h1]
            _ = c := mul_one c
        · right; calc u j = c * (c⁻¹ * u j) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
            _ = c * (-u24_1) := by rw [h2]
            _ = -c := by rw [show u24_1 = 1 from rfl, mul_neg, mul_one]
      · rintro (h1 | h2)
        · left; rw [h1, inv_mul_cancel]; rfl
        · right; rw [h2, mul_neg, inv_mul_cancel]; rfl
    have hM' : maxMult u' = maxMult u :=
      (lem_2_1_invariants_proved n 24 hn (by decide) u' u
        (isometric_imp_isospectral u' u ((isometric_equivalence n 24).symm hiso'))).1
    exact ⟨u', hiso', by rw [hcm, hc, hM']⟩
  -- Explicit formula for `leadingLaurentCoeff 24 u` in terms of `(a, b, c, d)` when `a = maxMult u`
  -- Specifically for Type 1 (`b, c, d < a`) and Type 2-5 (`b = a`, `c, d < a`)
  have hprod_eval : ∀ (u : Omega n 24) (h g : (ZMod 24)ˣ), h * g = 1 ∨ h * g = -1 →
      (∏ i ∈ Finset.univ.filter (fun j : Fin n => h * u j ≠ 1 ∧ h * u j ≠ -1),
        (Real.cos (2 * Real.pi / ((24 : ℕ) : ℝ)) -
         Real.cos (2 * Real.pi * (((h * u i : (ZMod 24)ˣ) : ZMod 24).val : ℝ) / ((24 : ℕ) : ℝ)))⁻¹) =
      Real.sqrt 2 ^ (n - coordMult u g) *
        (Real.sqrt 3 ^ coordMult u (g * u24_7))⁻¹ *
        ((1 + Real.sqrt 3) ^ coordMult u (g * u24_11))⁻¹ := by
    intro u h g hg
    have hdisj : ∀ x y : (ZMod 24)ˣ, x ≠ y → x ≠ -y →
        Disjoint (Finset.univ.filter fun j : Fin n => u j = g * x ∨ u j = -(g * x))
                 (Finset.univ.filter fun j : Fin n => u j = g * y ∨ u j = -(g * y)) := by
      intro x y h1 h2
      rw [Finset.disjoint_filter]; intro j _ hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact h1 (mul_left_cancel (hx.symm.trans hy))
      · exact h2 (mul_left_cancel (by have h0 := hx.symm.trans hy; rwa [← mul_neg] at h0))
      · exact h2 (mul_left_cancel (by have h0 := neg_eq_iff_eq_neg.mp (hx.symm.trans hy); rwa [← mul_neg] at h0))
      · exact h1 (mul_left_cancel (neg_injective (hx.symm.trans hy)))
    have d57 := hdisj u24_5 u24_7 (by decide) (by decide)
    have d511 := hdisj u24_5 u24_11 (by decide) (by decide)
    have d711 := hdisj u24_7 u24_11 (by decide) (by decide)
    have hsplit : (Finset.univ.filter fun j : Fin n => h * u j ≠ 1 ∧ h * u j ≠ -1) =
        ((Finset.univ.filter fun j : Fin n => u j = g * u24_5 ∨ u j = -(g * u24_5)) ∪
         (Finset.univ.filter fun j : Fin n => u j = g * u24_7 ∨ u j = -(g * u24_7))) ∪
        (Finset.univ.filter fun j : Fin n => u j = g * u24_11 ∨ u j = -(g * u24_11)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
      have hgw : ∃ w : (ZMod 24)ˣ, u j = g * w := ⟨g⁻¹ * u j, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
      rcases hgw with ⟨w, hw⟩
      rw [hw, ← mul_assoc]
      have hcancel : ∀ a b : (ZMod 24)ˣ, (g * a = g * b ↔ a = b) :=
        fun a b => ⟨mul_left_cancel, fun h0 => by rw [h0]⟩
      have hcancel_neg : ∀ a b : (ZMod 24)ˣ, (g * a = -(g * b) ↔ a = -b) :=
        fun a b => by rw [← mul_neg]; exact hcancel a (-b)
      simp only [hcancel, hcancel_neg]
      have hdec : ∀ (hv : (ZMod 24)ˣ) (w : (ZMod 24)ˣ), (hv = 1 ∨ hv = -1) →
          ((hv * w ≠ 1 ∧ hv * w ≠ -1) ↔
           ((w = u24_5 ∨ w = -u24_5) ∨ (w = u24_7 ∨ w = -u24_7)) ∨ (w = u24_11 ∨ w = -u24_11)) := by decide
      exact hdec (h * g) w hg
    have hcard_sum : coordMult u (g * u24_5) + coordMult u (g * u24_7) + coordMult u (g * u24_11) =
        n - coordMult u g := by
      have hdisj_g : Disjoint (Finset.univ.filter fun j : Fin n => u j = g ∨ u j = -g)
          (Finset.univ.filter fun j : Fin n => h * u j ≠ 1 ∧ h * u j ≠ -1) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2
        have hdec : ∀ (hv gv uv : (ZMod 24)ˣ), (hv * gv = 1 ∨ hv * gv = -1) →
            (uv = gv ∨ uv = -gv) → ¬ (hv * uv ≠ 1 ∧ hv * uv ≠ -1) := by decide
        exact hdec h g (u j) hg h1 h2
      have hun_g : (Finset.univ.filter fun j : Fin n => u j = g ∨ u j = -g) ∪
          (Finset.univ.filter fun j : Fin n => h * u j ≠ 1 ∧ h * u j ≠ -1) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hdec : ∀ (hv gv uv : (ZMod 24)ˣ), (hv * gv = 1 ∨ hv * gv = -1) →
            (uv = gv ∨ uv = -gv) ∨ (hv * uv ≠ 1 ∧ hv * uv ≠ -1) := by decide
        exact hdec h g (u j) hg
      have hc1 := congrArg Finset.card hun_g
      rw [Finset.card_union_of_disjoint hdisj_g, Finset.card_univ, Fintype.card_fin] at hc1
      have hc2 := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d511, d711⟩),
          Finset.card_union_of_disjoint d57] at hc2
      change coordMult u g + (Finset.univ.filter fun j : Fin n => h * u j ≠ 1 ∧ h * u j ≠ -1).card = n at hc1
      change (Finset.univ.filter fun j : Fin n => h * u j ≠ 1 ∧ h * u j ≠ -1).card =
        coordMult u (g * u24_5) + coordMult u (g * u24_7) + coordMult u (g * u24_11) at hc2
      omega
    rw [hsplit, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨d511, d711⟩),
        Finset.prod_union d57]
    have heval_fiber : ∀ (r : (ZMod 24)ˣ) (val : ℝ),
        (Real.cos (2 * Real.pi / 24) -
         Real.cos (2 * Real.pi * ((r : ZMod 24).val : ℝ) / 24))⁻¹ = val →
        (∏ i ∈ Finset.univ.filter (fun j : Fin n => u j = g * r ∨ u j = -(g * r)),
          (Real.cos (2 * Real.pi / 24) -
           Real.cos (2 * Real.pi * (((h * u i : (ZMod 24)ˣ) : ZMod 24).val : ℝ) / 24))⁻¹) =
        val ^ coordMult u (g * r) := by
      intro r val hval
      have hcon : ∀ i ∈ Finset.univ.filter (fun j : Fin n => u j = g * r ∨ u j = -(g * r)),
          (Real.cos (2 * Real.pi / 24) -
           Real.cos (2 * Real.pi * (((h * u i : (ZMod 24)ˣ) : ZMod 24).val : ℝ) / 24))⁻¹ = val := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with h1 | h1 <;> rw [h1] <;> rcases hg with hg1 | hg1
        · rw [← mul_assoc, hg1, one_mul]; exact hval
        · rw [← mul_assoc, hg1, neg_mul, one_mul, hcos_neg24]; exact hval
        · rw [mul_neg, ← mul_assoc, hg1, one_mul, hcos_neg24]; exact hval
        · rw [mul_neg, ← mul_assoc, hg1, neg_mul, one_mul, neg_neg]; exact hval
      rw [Finset.prod_congr rfl hcon, Finset.prod_const]; rfl
    have hv5 : (Real.cos (2 * Real.pi / 24) -
        Real.cos (2 * Real.pi * ((u24_5 : ZMod 24).val : ℝ) / 24))⁻¹ = Real.sqrt 2 := by
      have : (u24_5 : ZMod 24).val = 5 := by decide
      rw [this]; push_cast; rw [q24_D5, inv_inv]
    have hv7 : (Real.cos (2 * Real.pi / 24) -
        Real.cos (2 * Real.pi * ((u24_7 : ZMod 24).val : ℝ) / 24))⁻¹ =
        Real.sqrt 2 * (Real.sqrt 3)⁻¹ := by
      have : (u24_7 : ZMod 24).val = 7 := by decide
      rw [this]; push_cast; rw [q24_D7, mul_inv, inv_inv, mul_comm]
    have hv11 : (Real.cos (2 * Real.pi / 24) -
        Real.cos (2 * Real.pi * ((u24_11 : ZMod 24).val : ℝ) / 24))⁻¹ =
        Real.sqrt 2 * (1 + Real.sqrt 3)⁻¹ := by
      have : (u24_11 : ZMod 24).val = 11 := by decide
      rw [this]; push_cast; rw [q24_D11, mul_inv, inv_inv, mul_comm]
    simp only [Nat.cast_ofNat]
    rw [heval_fiber u24_5 _ hv5, heval_fiber u24_7 _ hv7, heval_fiber u24_11 _ hv11,
        mul_pow, mul_pow, inv_pow, inv_pow, ← hcard_sum, pow_add, pow_add]
    ring
  have hC_eval : ∀ u : Omega n 24, coordMult u u24_1 = maxMult u →
      leadingLaurentCoeff 24 u =
        Real.sqrt 2 ^ (n - maxMult u) *
          ((if coordMult u u24_1 = maxMult u then
              (Real.sqrt 3 ^ coordMult u u24_7)⁻¹ * ((1 + Real.sqrt 3) ^ coordMult u u24_11)⁻¹ else 0) +
           (if coordMult u u24_5 = maxMult u then
              (Real.sqrt 3 ^ coordMult u u24_11)⁻¹ * ((1 + Real.sqrt 3) ^ coordMult u u24_7)⁻¹ else 0) +
           (if coordMult u u24_7 = maxMult u then
              (Real.sqrt 3 ^ coordMult u u24_1)⁻¹ * ((1 + Real.sqrt 3) ^ coordMult u u24_5)⁻¹ else 0) +
           (if coordMult u u24_11 = maxMult u then
              (Real.sqrt 3 ^ coordMult u u24_5)⁻¹ * ((1 + Real.sqrt 3) ^ coordMult u u24_1)⁻¹ else 0)) := by
    intro u _
    have huniv : (Finset.univ : Finset (ZMod 24)ˣ) =
        {u24_1, -u24_1, u24_5, -u24_5, u24_7, -u24_7, u24_11, -u24_11} := by
      ext h; simp [u24_cover h]
    dsimp only [leadingLaurentCoeff]
    rw [Finset.sum_filter, huniv]
    have hnd1 : u24_1 ∉ ({-u24_1, u24_5, -u24_5, u24_7, -u24_7, u24_11, -u24_11} : Finset (ZMod 24)ˣ) := by decide
    have hnd2 : -u24_1 ∉ ({u24_5, -u24_5, u24_7, -u24_7, u24_11, -u24_11} : Finset (ZMod 24)ˣ) := by decide
    have hnd3 : u24_5 ∉ ({-u24_5, u24_7, -u24_7, u24_11, -u24_11} : Finset (ZMod 24)ˣ) := by decide
    have hnd4 : -u24_5 ∉ ({u24_7, -u24_7, u24_11, -u24_11} : Finset (ZMod 24)ˣ) := by decide
    have hnd5 : u24_7 ∉ ({-u24_7, u24_11, -u24_11} : Finset (ZMod 24)ˣ) := by decide
    have hnd6 : -u24_7 ∉ ({u24_11, -u24_11} : Finset (ZMod 24)ˣ) := by decide
    have hnd7 : u24_11 ∉ ({-u24_11} : Finset (ZMod 24)ˣ) := by decide
    rw [Finset.sum_insert hnd1, Finset.sum_insert hnd2, Finset.sum_insert hnd3,
        Finset.sum_insert hnd4, Finset.sum_insert hnd5, Finset.sum_insert hnd6,
        Finset.sum_insert hnd7, Finset.sum_singleton]
    have hp1 := hprod_eval u u24_1 u24_1 (Or.inl (by decide))
    have hpm1 := hprod_eval u (-u24_1) u24_1 (Or.inr (by decide))
    have hp5 := hprod_eval u u24_5 u24_5 (Or.inl (by decide))
    have hpm5 := hprod_eval u (-u24_5) u24_5 (Or.inr (by decide))
    have hp7 := hprod_eval u u24_7 u24_7 (Or.inl (by decide))
    have hpm7 := hprod_eval u (-u24_7) u24_7 (Or.inr (by decide))
    have hp11 := hprod_eval u u24_11 u24_11 (Or.inl (by decide))
    have hpm11 := hprod_eval u (-u24_11) u24_11 (Or.inr (by decide))
    have hi1 : u24_1⁻¹ = u24_1 := by decide
    have hi5 : u24_5⁻¹ = u24_5 := by decide
    have hi7 : u24_7⁻¹ = u24_7 := by decide
    have hi11 : u24_11⁻¹ = u24_11 := by decide
    have hm17 : u24_1 * u24_7 = u24_7 := by decide
    have hm111 : u24_1 * u24_11 = u24_11 := by decide
    have hm57 : u24_5 * u24_7 = u24_11 := by decide
    have hm511 : u24_5 * u24_11 = u24_7 := by decide
    have hm77 : u24_7 * u24_7 = u24_1 := by decide
    have hm711 : u24_7 * u24_11 = u24_5 := by decide
    have hm117 : u24_11 * u24_7 = u24_5 := by decide
    have hm1111 : u24_11 * u24_11 = u24_1 := by decide
    simp only [inv_neg, hi1, hi5, hi7, hi11, coordMult_neg, hp1, hpm1, hp5, hpm5, hp7, hpm7, hp11, hpm11,
      hm17, hm111, hm57, hm511, hm77, hm711, hm117, hm1111]
    have hif_pull : ∀ (g : (ZMod 24)ˣ) (x : ℝ),
        (if coordMult u g = maxMult u then Real.sqrt 2 ^ (n - coordMult u g) * x else 0) =
        Real.sqrt 2 ^ (n - maxMult u) * (if coordMult u g = maxMult u then x else 0) := by
      intro g x; split_ifs with h <;> simp [h]
    simp only [mul_assoc, hif_pull]
    ring
  -- Normalize `s` and `t` to `s'`, `t'` with `m(1) = M`
  obtain ⟨s', hs'_iso, hs'_max⟩ := hnorm s
  obtain ⟨t', ht'_iso, ht'_max⟩ := hnorm t
  have hiso' : Isospectral s' t' := by
    intro z hz
    rw [← isometric_imp_isospectral s s' hs'_iso z hz, hiso z hz,
        isometric_imp_isospectral t t' ht'_iso z hz]
  have ⟨hM_eq, hC_eq, _⟩ := lem_2_1_invariants_proved n 24 hn (by decide) s' t' hiso'
  have h8_eq := q24_pole_order_xi8 hn s' t' hiso'
  have h12_eq := q24_pole_order_xi12 hn s' t' hiso'
  set a := coordMult s' u24_1
  set b := coordMult s' u24_5
  set c := coordMult s' u24_7
  set d := coordMult s' u24_11
  set a' := coordMult t' u24_1
  set b' := coordMult t' u24_5
  set c' := coordMult t' u24_7
  set d' := coordMult t' u24_11
  have haa' : a = a' := by rw [← hs'_max, ← ht'_max] at hM_eq; exact hM_eq
  have hsum_s : a + b + c + d = n := hsum24 s'
  have hsum_t : a' + b' + c' + d' = n := hsum24 t'
  have hble : b ≤ a := by rw [hs'_max]; exact coordMult_le_maxMult s' u24_5
  have hcle : c ≤ a := by rw [hs'_max]; exact coordMult_le_maxMult s' u24_7
  have hdle : d ≤ a := by rw [hs'_max]; exact coordMult_le_maxMult s' u24_11
  have hb'le : b' ≤ a := by rw [haa', ht'_max]; exact coordMult_le_maxMult t' u24_5
  have hc'le : c' ≤ a := by rw [haa', ht'_max]; exact coordMult_le_maxMult t' u24_7
  have hd'le : d' ≤ a := by rw [haa', ht'_max]; exact coordMult_le_maxMult t' u24_11
  -- Helper: finish from a `G_{24}` shift `g ∈ {1, 5, 7, 11}` matching all 4 multiplicities
  have hshift : ∀ g : (ZMod 24)ˣ,
      coordMult t' (g * u24_1) = a ∧ coordMult t' (g * u24_5) = b ∧
      coordMult t' (g * u24_7) = c ∧ coordMult t' (g * u24_11) = d →
      Isometric s t := by
    intro g ⟨h1, h5, h7, h11⟩
    have hs't' : Isometric s' t' := by
      refine isometric_of_coordMult_shift g fun u => ?_
      rcases u24_cover u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h1
      · exact h5
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h5
      · exact h7
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h7
      · exact h11
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h11
    exact (isometric_equivalence n 24).trans hs'_iso
      ((isometric_equivalence n 24).trans hs't' ((isometric_equivalence n 24).symm ht'_iso))
  have hm_id : ∀ x : (ZMod 24)ˣ, u24_1 * x = x := by decide
  have hm5_1 : u24_5 * u24_1 = u24_5 := by decide
  have hm5_5 : u24_5 * u24_5 = u24_1 := by decide
  have hm5_7 : u24_5 * u24_7 = u24_11 := by decide
  have hm5_11 : u24_5 * u24_11 = u24_7 := by decide
  have hm7_1 : u24_7 * u24_1 = u24_7 := by decide
  have hm7_5 : u24_7 * u24_5 = u24_11 := by decide
  have hm7_7 : u24_7 * u24_7 = u24_1 := by decide
  have hm7_11 : u24_7 * u24_11 = u24_5 := by decide
  have hm11_1 : u24_11 * u24_1 = u24_11 := by decide
  have hm11_5 : u24_11 * u24_5 = u24_7 := by decide
  have hm11_7 : u24_11 * u24_7 = u24_5 := by decide
  have hm11_11 : u24_11 * u24_11 = u24_1 := by decide
  have hCs := hC_eval s' hs'_max
  have hCt := hC_eval t' ht'_max
  have h8_eq' : max (a + c) (b + d) = max (a' + c') (b' + d') := h8_eq
  have h12_eq' : max (a + d) (b + c) = max (a' + d') (b' + c') := h12_eq
  clear hcos_neg24 hsum24 hmax24 hnorm hprod_eval hC_eval h8_eq h12_eq
  -- Now classify by `(ord_{ξ_8}, ord_{ξ_{12}})`:
  by_cases h8 : max (a + c) (b + d) = 2 * a
  · by_cases h12 : max (a + d) (b + c) = 2 * a
    · -- Case 1: `ord_{ξ_8} = ord_{ξ_{12}} = 2a` → Type 4 `(a,a,a,a)` or Type 3 (three equal to `a`)
      have h8t : max (a' + c') (b' + d') = 2 * a := by rw [← h8_eq']; exact h8
      have h12t : max (a' + d') (b' + c') = 2 * a := by rw [← h12_eq']; exact h12
      -- At least 3 of `(a,b,c,d)` equal `a`, and same for `(a',b',c',d')`; since sums equal `n`, unique `G_{24}` orbit!
      have hs_cases : (b = a ∧ c = a ∧ d = a) ∨ (b = a ∧ c = a) ∨ (b = a ∧ d = a) ∨ (c = a ∧ d = a) := by omega
      have ht_cases : (b' = a ∧ c' = a ∧ d' = a) ∨ (b' = a ∧ c' = a) ∨ (b' = a ∧ d' = a) ∨ (c' = a ∧ d' = a) := by omega
      -- Wait: every Type 3 tuple has one element `n - 3a < a` and three equal to `a`; pick `g` mapping that singleton!
      by_cases hb1 : b = a ∧ c = a ∧ d = a
      · exact hshift u24_1 ⟨by rw [hm_id]; omega, by rw [hm_id]; omega,
          by rw [hm_id]; omega, by rw [hm_id]; omega⟩
      · -- Exactly one of `b, c, d` is `< a`, and same for `b', c', d'`
        rcases hs_cases with h | ⟨hb, hc⟩ | ⟨hb, hd⟩ | ⟨hc, hd⟩
        · exact absurd h hb1
        · -- `s' = (a, a, a, n - 3a)`
          rcases ht_cases with h | ⟨hb', hc'⟩ | ⟨hb', hd'⟩ | ⟨hc', hd'⟩
          · omega
          · exact hshift u24_1 ⟨by rw [hm_id]; omega, by rw [hm_id]; omega, by rw [hm_id]; omega, by rw [hm_id]; omega⟩
          · exact hshift u24_5 ⟨by rw [hm5_1]; omega, by rw [hm5_5]; omega, by rw [hm5_7]; omega, by rw [hm5_11]; omega⟩
          · exact hshift u24_7 ⟨by rw [hm7_1]; omega, by rw [hm7_5]; omega, by rw [hm7_7]; omega, by rw [hm7_11]; omega⟩
        · -- `s' = (a, a, n - 3a, a)`
          rcases ht_cases with h | ⟨hb', hc'⟩ | ⟨hb', hd'⟩ | ⟨hc', hd'⟩
          · omega
          · exact hshift u24_5 ⟨by rw [hm5_1]; omega, by rw [hm5_5]; omega, by rw [hm5_7]; omega, by rw [hm5_11]; omega⟩
          · exact hshift u24_1 ⟨by rw [hm_id]; omega, by rw [hm_id]; omega, by rw [hm_id]; omega, by rw [hm_id]; omega⟩
          · exact hshift u24_11 ⟨by rw [hm11_1]; omega, by rw [hm11_5]; omega, by rw [hm11_7]; omega, by rw [hm11_11]; omega⟩
        · -- `s' = (a, n - 3a, a, a)`
          rcases ht_cases with h | ⟨hb', hc'⟩ | ⟨hb', hd'⟩ | ⟨hc', hd'⟩
          · omega
          · exact hshift u24_7 ⟨by rw [hm7_1]; omega, by rw [hm7_5]; omega, by rw [hm7_7]; omega, by rw [hm7_11]; omega⟩
          · exact hshift u24_11 ⟨by rw [hm11_1]; omega, by rw [hm11_5]; omega, by rw [hm11_7]; omega, by rw [hm11_11]; omega⟩
          · exact hshift u24_1 ⟨by rw [hm_id]; omega, by rw [hm_id]; omega, by rw [hm_id]; omega, by rw [hm_id]; omega⟩
    · -- Case 2: `ord_{ξ_8} = 2a > ord_{ξ_{12}}` → Type 2-7 `(a, b, a, d)` (`b, d < a`)
      have h8t : max (a' + c') (b' + d') = 2 * a := by rw [← h8_eq']; exact h8
      have h12t : max (a' + d') (b' + c') ≠ 2 * a := by rw [← h12_eq']; exact h12
      have hc : c = a := by omega
      have hc' : c' = a := by omega
      have hbd_sum : b + d = b' + d' := by omega
      have hbd_max : max (a + d) (a + b) = max (a + d') (a + b') := by
        rw [hc, hc', ← haa'] at h12_eq'
        simpa [add_comm b a, add_comm b' a] using h12_eq'
      have hbd_eq := max_pair_eq (by omega : d + b = d' + b') hbd_max
      rcases hbd_eq with ⟨hd, hb⟩ | ⟨hd, hb⟩
      · exact hshift u24_1 ⟨by rw [hm_id]; exact haa'.symm, by rw [hm_id]; exact hb.symm,
          by rw [hm_id]; omega, by rw [hm_id]; exact hd.symm⟩
      · exact hshift u24_7 ⟨by rw [hm7_1]; omega, by rw [hm7_5]; exact hb.symm,
          by rw [hm7_7]; omega, by rw [hm7_11]; exact hd.symm⟩
  · by_cases h12 : max (a + d) (b + c) = 2 * a
    · -- Case 3: `ord_{ξ_{12}} = 2a > ord_{ξ_8}` → Type 2-11 `(a, b, c, a)` (`b, c < a`)
      have h8t : max (a' + c') (b' + d') ≠ 2 * a := by rw [← h8_eq']; exact h8
      have h12t : max (a' + d') (b' + c') = 2 * a := by rw [← h12_eq']; exact h12
      have hd : d = a := by omega
      have hd' : d' = a := by omega
      have hbc_sum : b + c = b' + c' := by omega
      have hbc_max : max (a + c) (a + b) = max (a + c') (a + b') := by
        rw [hd, hd', ← haa'] at h8_eq'
        simpa [add_comm b a, add_comm b' a] using h8_eq'
      have hbc_eq := max_pair_eq (by omega : c + b = c' + b') hbc_max
      rcases hbc_eq with ⟨hc, hb⟩ | ⟨hc, hb⟩
      · exact hshift u24_1 ⟨by rw [hm_id]; exact haa'.symm, by rw [hm_id]; exact hb.symm,
          by rw [hm_id]; exact hc.symm, by rw [hm_id]; omega⟩
      · exact hshift u24_11 ⟨by rw [hm11_1]; omega, by rw [hm11_5]; exact hb.symm,
          by rw [hm11_7]; exact hc.symm, by rw [hm11_11]; omega⟩
    · -- Case 4: `ord_{ξ_8} < 2a` and `ord_{ξ_{12}} < 2a` → ONLY Type 1 (`b,c,d < a`) or Type 2-5 (`b = a, c,d < a`)
      have h8t : max (a' + c') (b' + d') ≠ 2 * a := by rw [← h8_eq']; exact h8
      have h12t : max (a' + d') (b' + c') ≠ 2 * a := by rw [← h12_eq']; exact h12
      have hclt : c < a := by omega
      have hdlt : d < a := by omega
      have hc'lt : c' < a := by omega
      have hd'lt : d' < a := by omega
      have hs2ne : Real.sqrt 2 ^ (n - maxMult s') ≠ 0 :=
        pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      rw [hM_eq] at hCs
      have hCstar :
          ((if coordMult s' u24_1 = maxMult t' then
              (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹ else 0) +
           (if b = maxMult t' then
              (Real.sqrt 3 ^ d)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹ else 0) +
           (if c = maxMult t' then
              (Real.sqrt 3 ^ a)⁻¹ * ((1 + Real.sqrt 3) ^ b)⁻¹ else 0) +
           (if d = maxMult t' then
              (Real.sqrt 3 ^ b)⁻¹ * ((1 + Real.sqrt 3) ^ a)⁻¹ else 0)) =
          ((if coordMult t' u24_1 = maxMult t' then
              (Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹ else 0) +
           (if b' = maxMult t' then
              (Real.sqrt 3 ^ d')⁻¹ * ((1 + Real.sqrt 3) ^ c')⁻¹ else 0) +
           (if c' = maxMult t' then
              (Real.sqrt 3 ^ a')⁻¹ * ((1 + Real.sqrt 3) ^ b')⁻¹ else 0) +
           (if d' = maxMult t' then
              (Real.sqrt 3 ^ b')⁻¹ * ((1 + Real.sqrt 3) ^ a')⁻¹ else 0)) := by
        apply mul_left_cancel₀ (by rwa [hM_eq] at hs2ne)
        rw [← hCs, ← hCt, hC_eq]
      have hMa : maxMult t' = a := by rw [← ht'_max, ← haa']
      rw [hMa] at hCstar
      change ((if a = a then (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹ else 0) +
              (if b = a then (Real.sqrt 3 ^ d)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹ else 0) +
              (if c = a then (Real.sqrt 3 ^ a)⁻¹ * ((1 + Real.sqrt 3) ^ b)⁻¹ else 0) +
              (if d = a then (Real.sqrt 3 ^ b)⁻¹ * ((1 + Real.sqrt 3) ^ a)⁻¹ else 0)) =
             ((if a' = a then (Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹ else 0) +
              (if b' = a then (Real.sqrt 3 ^ d')⁻¹ * ((1 + Real.sqrt 3) ^ c')⁻¹ else 0) +
              (if c' = a then (Real.sqrt 3 ^ a')⁻¹ * ((1 + Real.sqrt 3) ^ b')⁻¹ else 0) +
              (if d' = a then (Real.sqrt 3 ^ b')⁻¹ * ((1 + Real.sqrt 3) ^ a')⁻¹ else 0)) at hCstar
      simp only [haa'.symm, ↓reduceIte,
        ne_of_lt hclt, ne_of_lt hdlt, ne_of_lt hc'lt, ne_of_lt hd'lt, add_zero] at hCstar
      by_cases hsb : b = a
      · by_cases htb : b' = a
        · -- Both Type 2-5: `ord_{ξ_8} = max(a + c, a + d)` determines `{c, d}`
          clear hCs hCt hC_eq hCstar
          have hcd_sum : c + d = c' + d' := by omega
          have hcd_max : max (a + c) (a + d) = max (a + c') (a + d') := by
            rw [hsb, htb, ← haa'] at h8_eq'; exact h8_eq'
          have hcd_eq := max_pair_eq hcd_sum hcd_max
          rcases hcd_eq with ⟨hc, hd⟩ | ⟨hc, hd⟩
          · exact hshift u24_1 ⟨by rw [hm_id]; exact haa'.symm, by rw [hm_id]; omega,
              by rw [hm_id]; exact hc.symm, by rw [hm_id]; exact hd.symm⟩
          · exact hshift u24_5 ⟨by rw [hm5_1]; omega, by rw [hm5_5]; omega,
              by rw [hm5_7]; exact hc.symm, by rw [hm5_11]; exact hd.symm⟩
        · -- `s'` Type 2-5 (`b = a`), `t'` Type 1 (`b' < a`): impossible!
          simp only [hsb, htb, ↓reduceIte, add_zero] at hCstar
          rcases lt_trichotomy d c with hlt | heq_cd | hgt
          · exact False.elim (q24_type25_vs_type1_gt hlt hCstar)
          · rw [heq_cd] at hCstar
            have h2 : 2 * ((Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹) =
                (Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹ := by linarith
            have ⟨hc'd, hd'2⟩ := q24_type25_vs_type1_eq h2
            omega
          · have hswap : (Real.sqrt 3 ^ d)⁻¹ * ((1 + Real.sqrt 3) ^ c)⁻¹ +
                (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹ =
                (Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹ := by linarith
            exact False.elim (q24_type25_vs_type1_gt hgt hswap)
      · by_cases htb : b' = a
        · -- `s'` Type 1 (`b < a`), `t'` Type 2-5 (`b' = a`): symmetric impossibility!
          simp only [hsb, htb, ↓reduceIte, add_zero] at hCstar
          have hsym := hCstar.symm
          rcases lt_trichotomy d' c' with hlt | heq_cd | hgt
          · exact False.elim (q24_type25_vs_type1_gt hlt hsym)
          · rw [heq_cd] at hsym
            have h2 : 2 * ((Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ c')⁻¹) =
                (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹ := by linarith
            have ⟨hcd', hd2⟩ := q24_type25_vs_type1_eq h2
            omega
          · have hswap : (Real.sqrt 3 ^ d')⁻¹ * ((1 + Real.sqrt 3) ^ c')⁻¹ +
                (Real.sqrt 3 ^ c')⁻¹ * ((1 + Real.sqrt 3) ^ d')⁻¹ =
                (Real.sqrt 3 ^ c)⁻¹ * ((1 + Real.sqrt 3) ^ d)⁻¹ := by linarith
            exact False.elim (q24_type25_vs_type1_gt hgt hswap)
        · -- Both Type 1: `C*_1` uniquely determines `(c, d)` hence `(a, b, c, d)`!
          simp only [hsb, htb, ↓reduceIte, add_zero] at hCstar
          have ⟨hc, hd⟩ := q24_type1_unique hCstar
          exact hshift u24_1 ⟨by rw [hm_id]; omega, by rw [hm_id]; omega,
            by rw [hm_id]; omega, by rw [hm_id]; omega⟩

end LauretLinowitz.Proofs
