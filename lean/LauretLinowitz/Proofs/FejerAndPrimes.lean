module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.Genericity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Lemma 4.2 (Fejér Non-Resonance Bound) and Elementary Analytic Number Theory Bounds

Proves:
- Basic `distToInt` (`‖·‖_𝕋`) and `eExp` (`e(·)`) calculus, including
  `2 ‖x‖_𝕋 ≤ |sin(π x)| ≤ π ‖x‖_𝕋`.
- `lem_4_2_fejer_general_proved` and `lem_4_2_fejer_clean_proved` (Lemma 4.2).
- Elementary Wigert divisor and prime-factor bounds (`τ(q) ≪_ε q^ε`, `B^{ω(q)} ≪_ε q^ε`).
- Elementary telescoping totient bound `q / φ(q) ≤ ω(q) + 1 = o(log q)`.
- Elementary Chebyshev quarter-band prime lower bound using `Mathlib.NumberTheory.Chebyshev`.
- Möbius coprime-counting identity `#{1 ≤ k ≤ L : gcd(k, q) = 1} = L φ(q) / q + O(τ(q))`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz
open scoped Real

/-! ### 1. Basic properties of `distToInt` and `eExp` -/

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 :=
  abs_sub_round x

lemma distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| := by
  by_cases hk : k = round x
  · subst hk; exact le_rfl
  · have h1 : (1 : ℤ) ≤ |k - round x| := Int.one_le_abs (sub_ne_zero.mpr hk)
    have h1r : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
      exact_mod_cast h1
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := by
      have heq : (k : ℝ) - (round x : ℝ) = -(x - (k : ℝ)) + (x - (round x : ℝ)) := by ring
      rw [heq]
      calc |-(x - (k : ℝ)) + (x - (round x : ℝ))|
          ≤ |-(x - (k : ℝ))| + |x - (round x : ℝ)| := abs_add_le _ _
        _ = |x - (k : ℝ)| + |x - (round x : ℝ)| := by rw [abs_neg]
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    unfold distToInt
    linarith

lemma distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  simpa using distToInt_le_abs_sub_int x 0

lemma distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + (k : ℝ)) = distToInt x := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub_int (x + (k : ℝ)) (round x + k)
    push_cast at h
    simp [distToInt, add_sub_add_right_eq_sub] at h ⊢
  · have h := distToInt_le_abs_sub_int x (round (x + (k : ℝ)) - k)
    push_cast at h
    have heq : x - ((round (x + (k : ℝ)) : ℝ) - (k : ℝ)) =
        (x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ) := by ring
    rw [heq] at h
    exact h

lemma distToInt_sub_int (x : ℝ) (k : ℤ) : distToInt (x - (k : ℝ)) = distToInt x := by
  have h := distToInt_add_int x (-k)
  simpa [sub_eq_add_neg] using h

lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub_int (-x) (-(round x))
    push_cast at h
    have heq : -x - -(round x : ℝ) = -(x - (round x : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h
  · have h := distToInt_le_abs_sub_int x (-(round (-x)))
    push_cast at h
    have heq : x - -(round (-x) : ℝ) = -((-x) - (round (-x) : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h

lemma distToInt_int (k : ℤ) : distToInt (k : ℝ) = 0 := by
  have h := distToInt_le_abs_sub_int (k : ℝ) k
  simp only [sub_self, abs_zero] at h
  exact le_antisymm h (distToInt_nonneg _)

lemma distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    refine ⟨round x, ?_⟩
    unfold distToInt at h
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  · rintro ⟨k, rfl⟩
    exact distToInt_int k

lemma distToInt_add_le (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  have h := distToInt_le_abs_sub_int (x + y) (round x + round y)
  push_cast at h
  have heq : x + y - ((round x : ℝ) + (round y : ℝ)) =
      (x - (round x : ℝ)) + (y - (round y : ℝ)) := by ring
  rw [heq] at h
  exact h.trans (abs_add_le _ _)

lemma distToInt_sub_le (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  rw [sub_eq_add_neg]
  exact (distToInt_add_le x (-y)).trans (by rw [distToInt_neg])

lemma distToInt_sub_ge (x y : ℝ) : distToInt x - distToInt y ≤ distToInt (x + y) := by
  have h := distToInt_sub_le (x + y) y
  simp only [add_sub_cancel_right] at h
  linarith

lemma distToInt_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distToInt x = |x| := by
  apply le_antisymm (distToInt_le_abs x)
  by_cases h0 : round x = 0
  · simp [distToInt, h0]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have : (1 : ℤ) ≤ |round x| := Int.one_le_abs h0
      exact_mod_cast this
    have htri : |(round x : ℝ)| ≤ |x - (round x : ℝ)| + |x| := by
      calc |(round x : ℝ)|
          = |-(x - (round x : ℝ)) + x| := by congr 1; ring
        _ ≤ |-(x - (round x : ℝ))| + |x| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x| := by rw [abs_neg]
    unfold distToInt
    linarith

lemma abs_sin_pi_eq_sin_pi_distToInt (x : ℝ) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * distToInt x) := by
  set t := x - (round x : ℝ)
  have hx : x = t + (round x : ℝ) := by simp [t]
  have h1 : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * t)| := by
    rw [hx, mul_add, mul_comm Real.pi (round x : ℝ), Real.sin_add_int_mul_pi]
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [h1]
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round x
  have hpi_t : 0 ≤ Real.pi * |t| := by positivity
  have hpi_t_le : Real.pi * |t| ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |t|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_t (by linarith [Real.pi_pos])
  rcases le_or_gt 0 t with ht | ht
  · rw [show distToInt x = |t| from rfl, abs_of_nonneg ht, abs_of_nonneg (by simpa [abs_of_nonneg ht] using hsin_nonneg)]
  · have hneg : |t| = -t := abs_of_neg ht
    rw [show distToInt x = |t| from rfl, hneg, mul_neg, Real.sin_neg]
    have hsin_neg : 0 ≤ -Real.sin (Real.pi * t) := by
      simpa [hneg, mul_neg, Real.sin_neg] using hsin_nonneg
    rw [abs_of_nonpos (by linarith)]

lemma two_mul_distToInt_le_abs_sin (x : ℝ) :
    2 * distToInt x ≤ |Real.sin (Real.pi * x)| := by
  rw [abs_sin_pi_eq_sin_pi_distToInt]
  have hd0 : 0 ≤ distToInt x := distToInt_nonneg x
  have hd1 : distToInt x ≤ 1 / 2 := distToInt_le_half x
  have h := Real.mul_le_sin (x := Real.pi * distToInt x) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : 2 / Real.pi * (Real.pi * distToInt x) = 2 * distToInt x := by
    field_simp [hpi]
  linarith

lemma abs_sin_le_pi_mul_distToInt (x : ℝ) :
    |Real.sin (Real.pi * x)| ≤ Real.pi * distToInt x := by
  rw [abs_sin_pi_eq_sin_pi_distToInt]
  have hd : 0 ≤ distToInt x := distToInt_nonneg x
  exact Real.sin_le (by positivity)

lemma eExp_zero : eExp 0 = 1 := by
  simp [eExp]

lemma eExp_add (x y : ℝ) : eExp (x + y) = eExp x * eExp y := by
  unfold eExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eExp_neg (x : ℝ) : eExp (-x) = (eExp x)⁻¹ := by
  unfold eExp
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eExp_sub (x y : ℝ) : eExp (x - y) = eExp x * (eExp y)⁻¹ := by
  rw [sub_eq_add_neg, eExp_add, eExp_neg]

lemma eExp_int (k : ℤ) : eExp (k : ℝ) = 1 := by
  unfold eExp
  have heq : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eExp_nat_mul (n : ℕ) (x : ℝ) : eExp ((n : ℝ) * x) = (eExp x) ^ n := by
  unfold eExp
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma norm_eExp (x : ℝ) : ‖eExp x‖ = 1 := by
  unfold eExp
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_eExp (x : ℝ) : starRingEnd ℂ (eExp x) = eExp (-x) := by
  unfold eExp
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma norm_eExp_sub_one (x : ℝ) : ‖eExp x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : eExp x - 1 = eExp (x / 2) * (eExp (x / 2) - eExp (-(x / 2))) := by
    rw [mul_sub, ← eExp_add, ← eExp_add]
    have ha : x / 2 + x / 2 = x := by ring
    have hb : x / 2 + -(x / 2) = 0 := by ring
    rw [ha, hb, eExp_zero]
  have h2 : eExp (x / 2) - eExp (-(x / 2)) = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    unfold eExp
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((x / 2 : ℝ) : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : 2 * (Real.pi : ℂ) * Complex.I * ((-(x / 2) : ℝ) : ℂ) = (-((Real.pi * x : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [h1, h2, norm_mul, norm_eExp, one_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, Real.norm_eq_abs]
  ring

/-! ### 2. Exponential sum bound and Fejér kernel (Lemma 4.2) -/

lemma norm_sum_eExp_Icc_le (N : ℕ) (y : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * y)‖ ≤ (N : ℝ) := by
  calc ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * y)‖
      ≤ ∑ k ∈ Finset.Icc 1 N, ‖eExp ((k : ℝ) * y)‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) := by simp [norm_eExp]
    _ = (N : ℝ) := by simp

lemma norm_sum_eExp_Icc_le_inv (N : ℕ) (y : ℝ) (hy : distToInt y ≠ 0) :
    ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * y)‖ ≤ 1 / (2 * distToInt y) := by
  have hd_pos : 0 < distToInt y := lt_of_le_of_ne (distToInt_nonneg y) (Ne.symm hy)
  have hsin_pos : 0 < |Real.sin (Real.pi * y)| := by
    have := two_mul_distToInt_le_abs_sin y
    linarith
  have hmul : (eExp y - 1) * ∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * y) =
      eExp (((N + 1 : ℕ) : ℝ) * y) - eExp y := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
      have hterm : (eExp y - 1) * eExp (((n + 1 : ℕ) : ℝ) * y) =
          eExp (((n + 2 : ℕ) : ℝ) * y) - eExp (((n + 1 : ℕ) : ℝ) * y) := by
        rw [sub_mul, one_mul, ← eExp_add]
        congr 2
        push_cast
        ring
      rw [hterm]
      ring
  have hnorm_rhs : ‖eExp (((N + 1 : ℕ) : ℝ) * y) - eExp y‖ ≤ 2 := by
    calc ‖eExp (((N + 1 : ℕ) : ℝ) * y) - eExp y‖
        ≤ ‖eExp (((N + 1 : ℕ) : ℝ) * y)‖ + ‖eExp y‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eExp, norm_eExp]; norm_num
  have hnorm_lhs : ‖eExp y - 1‖ * ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * y)‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    exact hnorm_rhs
  rw [norm_eExp_sub_one] at hnorm_lhs
  have h4 : 4 * distToInt y ≤ 2 * |Real.sin (Real.pi * y)| := by
    linarith [two_mul_distToInt_le_abs_sin y]
  have hbound : 4 * distToInt y * ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * y)‖ ≤ 2 := by
    calc 4 * distToInt y * ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * y)‖
        ≤ 2 * |Real.sin (Real.pi * y)| * ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * y)‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ ≤ 2 := hnorm_lhs
  rw [le_div_iff₀ (by positivity : 0 < 2 * distToInt y)]
  linarith

private noncomputable def fejerKernel (M : ℕ) (x : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ ^ 2

private lemma fejerKernel_nonneg (M : ℕ) (x : ℝ) : 0 ≤ fejerKernel M x := by
  unfold fejerKernel
  positivity

private lemma fejerKernel_ge_of_small {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx : distToInt x ≤ 1 / (2 * (M : ℝ))) :
    4 * (M : ℝ) / Real.pi ^ 2 ≤ fejerKernel M x := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases h0 : distToInt x = 0
  · obtain ⟨k, rfl⟩ := (distToInt_eq_zero_iff x).mp h0
    have hsum : ∑ r ∈ Finset.range M, eExp ((r : ℝ) * (k : ℝ)) = (M : ℂ) := by
      have : ∀ r : ℕ, eExp ((r : ℝ) * (k : ℝ)) = 1 := fun r => by
        have heq : (r : ℝ) * (k : ℝ) = (((r : ℤ) * k : ℤ) : ℝ) := by push_cast; ring
        rw [heq, eExp_int]
      simp [this]
    unfold fejerKernel
    rw [hsum, Complex.norm_natCast]
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2)]
    have hsimp : (1 / (M : ℝ)) * (M : ℝ) ^ 2 = (M : ℝ) := by field_simp
    rw [hsimp]
    nlinarith
  · have hd_pos : 0 < distToInt x := lt_of_le_of_ne (distToInt_nonneg x) (Ne.symm h0)
    have hgeom : (eExp x - 1) * ∑ r ∈ Finset.range M, eExp ((r : ℝ) * x) =
        eExp ((M : ℝ) * x) - 1 := by
      have : ∀ r : ℕ, eExp ((r : ℝ) * x) = (eExp x) ^ r := fun r => eExp_nat_mul r x
      simp_rw [this]
      simpa [mul_comm] using geom_sum_mul (eExp x) M
    have hnorm_eq : ‖eExp x - 1‖ * ‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ =
        ‖eExp ((M : ℝ) * x) - 1‖ := by
      rw [← norm_mul, hgeom]
    rw [norm_eExp_sub_one, norm_eExp_sub_one] at hnorm_eq
    set t := distToInt x
    have hsin_den_pos : 0 < |Real.sin (Real.pi * x)| := by
      linarith [two_mul_distToInt_le_abs_sin x]
    have hsin_den_le : |Real.sin (Real.pi * x)| ≤ Real.pi * t := abs_sin_le_pi_mul_distToInt x
    have hMx_dist : distToInt ((M : ℝ) * x) = (M : ℝ) * t := by
      have hMx_sub : (M : ℝ) * x - ((M : ℤ) * round x : ℤ) = (M : ℝ) * (x - (round x : ℝ)) := by
        push_cast; ring
      rw [← distToInt_sub_int ((M : ℝ) * x) ((M : ℤ) * round x), hMx_sub]
      have habs : |(M : ℝ) * (x - (round x : ℝ))| = (M : ℝ) * t := by
        rw [abs_mul, abs_of_pos hMpos]
        rfl
      rw [distToInt_eq_abs_of_le_half]
      · exact habs
      · rw [habs]
        have : (M : ℝ) * (1 / (2 * (M : ℝ))) = 1 / 2 := by field_simp
        nlinarith
    have hsin_num_ge : 2 * (M : ℝ) * t ≤ |Real.sin (Real.pi * ((M : ℝ) * x))| := by
      have h := two_mul_distToInt_le_abs_sin ((M : ℝ) * x)
      rw [hMx_dist] at h
      linarith
    have hS_ge : 2 * (M : ℝ) / Real.pi ≤ ‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ := by
      rw [div_le_iff₀ Real.pi_pos]
      have h1 : 2 * (M : ℝ) * t ≤ |Real.sin (Real.pi * x)| *
          ‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ := by
        linarith
      have h2 : |Real.sin (Real.pi * x)| * ‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ ≤
          Real.pi * t * ‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ :=
        mul_le_mul_of_nonneg_right hsin_den_le (norm_nonneg _)
      have h3 : 2 * (M : ℝ) * t ≤ Real.pi * t * ‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ :=
        h1.trans h2
      nlinarith
    unfold fejerKernel
    have hsq : (2 * (M : ℝ) / Real.pi) ^ 2 ≤ ‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ ^ 2 := by
      nlinarith [norm_nonneg (∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)),
                 div_nonneg (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ)) Real.pi_pos.le]
    have hcalc : (1 / (M : ℝ)) * (2 * (M : ℝ) / Real.pi) ^ 2 = 4 * (M : ℝ) / Real.pi ^ 2 := by
      field_simp; ring
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma fejerKernel_fourier (M : ℕ) (hM : 1 ≤ M) (x : ℝ) :
    (fejerKernel M x : ℂ) =
      1 + ∑ h ∈ Finset.Icc 1 (M - 1),
        ((1 - (h : ℝ) / (M : ℝ) : ℝ) : ℂ) * (eExp ((h : ℝ) * x) + eExp (-((h : ℝ) * x))) := by
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hnorm_sq : ((‖∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
      (∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)) *
      starRingEnd ℂ (∑ s ∈ Finset.range M, eExp ((s : ℝ) * x)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hexpand : (∑ r ∈ Finset.range M, eExp ((r : ℝ) * x)) *
      starRingEnd ℂ (∑ s ∈ Finset.range M, eExp ((s : ℝ) * x)) =
      ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, eExp (((r : ℝ) - (s : ℝ)) * x) := by
    rw [map_sum, Finset.sum_mul]
    congr 1; ext r
    rw [Finset.mul_sum]
    congr 1; ext s
    rw [conj_eExp, ← eExp_add]
    congr 1; ring
  -- Re-index the double sum by difference `h = r - s` / `h = s - r`
  have hdouble :
      (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, eExp (((r : ℝ) - (s : ℝ)) * x)) =
      (M : ℂ) + ∑ h ∈ Finset.Icc 1 (M - 1),
        (((M - h : ℕ) : ℂ) * (eExp ((h : ℝ) * x) + eExp (-((h : ℝ) * x)))) := by
    -- Split double sum into `r = s`, `s < r`, and `r < s`
    have hsplit : ∀ r ∈ Finset.range M,
        (∑ s ∈ Finset.range M, eExp (((r : ℝ) - (s : ℝ)) * x)) =
        1 + (∑ s ∈ (Finset.range M).filter (· < r), eExp (((r : ℝ) - (s : ℝ)) * x)) +
            (∑ s ∈ (Finset.range M).filter (r < ·), eExp (((r : ℝ) - (s : ℝ)) * x)) := by
      intro r hr
      have hdisj1 : Disjoint ({r} : Finset ℕ) ((Finset.range M).filter (· < r)) := by
        simp
      have hdisj2 : Disjoint (({r} : Finset ℕ) ∪ (Finset.range M).filter (· < r))
          ((Finset.range M).filter (r < ·)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hs1 hs2
        rcases hs1 with rfl | ⟨_, hlt⟩ <;> omega
      have hunion : Finset.range M =
          (({r} : Finset ℕ) ∪ (Finset.range M).filter (· < r)) ∪
          (Finset.range M).filter (r < ·) := by
        ext s
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
        constructor
        · intro hs
          rcases lt_trichotomy s r with hlt | rfl | hgt
          · exact Or.inl (Or.inr ⟨hs, hlt⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hs, hgt⟩
        · rintro ((rfl | ⟨hs, _⟩) | ⟨hs, _⟩)
          · exact Finset.mem_range.mp hr
          · exact hs
          · exact hs
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      simp [eExp_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    -- Count pairs `(r, s)` with `s < r` by `h = r - s`
    have hpos_part :
        (∑ r ∈ Finset.range M, ∑ s ∈ (Finset.range M).filter (· < r),
          eExp (((r : ℝ) - (s : ℝ)) * x)) =
        ∑ h ∈ Finset.Icc 1 (M - 1), ((M - h : ℕ) : ℂ) * eExp ((h : ℝ) * x) := by
      have hsig1 :
          (∑ r ∈ Finset.range M, ∑ s ∈ (Finset.range M).filter (· < r),
            eExp (((r : ℝ) - (s : ℝ)) * x)) =
          ∑ p ∈ (Finset.range M).sigma (fun r => (Finset.range M).filter (· < r)),
            eExp (((p.1 : ℝ) - (p.2 : ℝ)) * x) :=
        (Finset.sum_sigma (Finset.range M) (fun r => (Finset.range M).filter (· < r))
          (fun p => eExp (((p.1 : ℝ) - (p.2 : ℝ)) * x))).symm
      have hbij :
          ∑ p ∈ (Finset.range M).sigma (fun r => (Finset.range M).filter (· < r)),
            eExp (((p.1 : ℝ) - (p.2 : ℝ)) * x) =
          ∑ p ∈ (Finset.Icc 1 (M - 1)).sigma (fun h => Finset.range (M - h)),
            eExp ((p.1 : ℝ) * x) := by
        refine Finset.sum_nbij (fun p => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨r, s⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          omega
        · intro ⟨r₁, s₁⟩ hp₁ ⟨r₂, s₂⟩ hp₂ heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp₁ hp₂
          have h1 : r₁ - s₁ = r₂ - s₂ := congrArg Sigma.fst heq
          have h2 : s₁ = s₂ := by simpa using congrArg Sigma.snd heq
          subst h2
          have hr : r₁ = r₂ := by omega
          subst hr; rfl
        · intro ⟨h, s⟩ hp
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
          refine ⟨⟨s + h, s⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
            omega
          · exact Sigma.ext (Nat.add_sub_cancel_left s h) HEq.rfl
        · intro ⟨r, s⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
          congr 2
          rw [Nat.cast_sub (le_of_lt hp.2.2)]
      have hsig2 :
          ∑ p ∈ (Finset.Icc 1 (M - 1)).sigma (fun h => Finset.range (M - h)),
            eExp ((p.1 : ℝ) * x) =
          ∑ h ∈ Finset.Icc 1 (M - 1), ∑ _s ∈ Finset.range (M - h), eExp ((h : ℝ) * x) :=
        Finset.sum_sigma (Finset.Icc 1 (M - 1)) (fun h => Finset.range (M - h))
          (fun p => eExp ((p.1 : ℝ) * x))
      rw [hsig1, hbij, hsig2]
      simp [Finset.sum_const, nsmul_eq_mul]
    -- Count pairs `(r, s)` with `r < s` by `h = s - r`
    have hneg_part :
        (∑ r ∈ Finset.range M, ∑ s ∈ (Finset.range M).filter (r < ·),
          eExp (((r : ℝ) - (s : ℝ)) * x)) =
        ∑ h ∈ Finset.Icc 1 (M - 1), ((M - h : ℕ) : ℂ) * eExp (-((h : ℝ) * x)) := by
      have hsig1 :
          (∑ r ∈ Finset.range M, ∑ s ∈ (Finset.range M).filter (r < ·),
            eExp (((r : ℝ) - (s : ℝ)) * x)) =
          ∑ p ∈ (Finset.range M).sigma (fun r => (Finset.range M).filter (r < ·)),
            eExp (((p.1 : ℝ) - (p.2 : ℝ)) * x) :=
        (Finset.sum_sigma (Finset.range M) (fun r => (Finset.range M).filter (r < ·))
          (fun p => eExp (((p.1 : ℝ) - (p.2 : ℝ)) * x))).symm
      have hbij :
          ∑ p ∈ (Finset.range M).sigma (fun r => (Finset.range M).filter (r < ·)),
            eExp (((p.1 : ℝ) - (p.2 : ℝ)) * x) =
          ∑ p ∈ (Finset.Icc 1 (M - 1)).sigma (fun h => Finset.range (M - h)),
            eExp (-((p.1 : ℝ) * x)) := by
        refine Finset.sum_nbij (fun p => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨r, s⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          omega
        · intro ⟨r₁, s₁⟩ hp₁ ⟨r₂, s₂⟩ hp₂ heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp₁ hp₂
          have h1 : s₁ - r₁ = s₂ - r₂ := congrArg Sigma.fst heq
          have h2 : r₁ = r₂ := by simpa using congrArg Sigma.snd heq
          subst h2
          have hs : s₁ = s₂ := by omega
          subst hs; rfl
        · intro ⟨h, r⟩ hp
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
          refine ⟨⟨r, r + h⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
            omega
          · exact Sigma.ext (Nat.add_sub_cancel_left r h) HEq.rfl
        · intro ⟨r, s⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
          congr 1
          rw [Nat.cast_sub (le_of_lt hp.2.2)]
          ring
      have hsig2 :
          ∑ p ∈ (Finset.Icc 1 (M - 1)).sigma (fun h => Finset.range (M - h)),
            eExp (-((p.1 : ℝ) * x)) =
          ∑ h ∈ Finset.Icc 1 (M - 1), ∑ _r ∈ Finset.range (M - h), eExp (-((h : ℝ) * x)) :=
        Finset.sum_sigma (Finset.Icc 1 (M - 1)) (fun h => Finset.range (M - h))
          (fun p => eExp (-((p.1 : ℝ) * x)))
      rw [hsig1, hbij, hsig2]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hpos_part, hneg_part, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    ring
  unfold fejerKernel
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    hnorm_sq, hexpand, hdouble, mul_add, one_div, inv_mul_cancel₀ hMne, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  simp only [Finset.mem_Icc] at hh
  have hle : h ≤ M := by omega
  rw [← mul_assoc]
  congr 1
  rw [Nat.cast_sub hle, show ((1 - (h : ℝ) / (M : ℝ) : ℝ) : ℂ) = 1 - (h : ℂ) / (M : ℂ) by push_cast; rfl]
  field_simp [hMne]

theorem lem_4_2_fejer_general_proved (M : ℕ) (hM : 2 ≤ M) (L : ℝ) (hL : 1 ≤ L) (β : ℝ) :
    (((Finset.Icc 1 (Nat.floor L)).filter fun k : ℕ =>
      distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ) ≤
    Real.pi ^ 2 * L / (4 * (M : ℝ)) +
    (Real.pi ^ 2 / (2 * (M : ℝ))) *
      ∑ h ∈ Finset.Icc 1 (M - 1),
        if distToInt ((h : ℝ) * β) = 0 then L
        else min L (1 / (2 * distToInt ((h : ℝ) * β))) := by
  set N := Nat.floor L
  have hN_le : (N : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Indicator bound via Fejér kernel
  have hstep1 :
      (((Finset.Icc 1 N).filter fun k : ℕ =>
        distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ) ≤
      (Real.pi ^ 2 / (4 * (M : ℝ))) * ∑ k ∈ Finset.Icc 1 N, fejerKernel M ((k : ℝ) * β) := by
    rw [Finset.mul_sum]
    have hcard :
        (((Finset.Icc 1 N).filter fun k : ℕ =>
          distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ) =
        ∑ k ∈ Finset.Icc 1 N,
          if distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ)) then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with hk
    · have hge := fejerKernel_ge_of_small hM hk
      have hmul : (Real.pi ^ 2 / (4 * (M : ℝ))) * (4 * (M : ℝ) / Real.pi ^ 2) = 1 := by
        field_simp [Real.pi_ne_zero]
      calc (1 : ℝ) = (Real.pi ^ 2 / (4 * (M : ℝ))) * (4 * (M : ℝ) / Real.pi ^ 2) := hmul.symm
        _ ≤ (Real.pi ^ 2 / (4 * (M : ℝ))) * fejerKernel M ((k : ℝ) * β) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
    · exact mul_nonneg (by positivity) (fejerKernel_nonneg M _)
  -- Evaluate the sum of Fejér kernels via Fourier expansion
  have hsum_bound :
      ∑ k ∈ Finset.Icc 1 N, fejerKernel M ((k : ℝ) * β) ≤
      L + 2 * ∑ h ∈ Finset.Icc 1 (M - 1),
        if distToInt ((h : ℝ) * β) = 0 then L
        else min L (1 / (2 * distToInt ((h : ℝ) * β))) := by
    have hcx : ((∑ k ∈ Finset.Icc 1 N, fejerKernel M ((k : ℝ) * β) : ℝ) : ℂ) =
        (N : ℂ) + ∑ h ∈ Finset.Icc 1 (M - 1),
          ((1 - (h : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            ((∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))) +
             (∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β))))) := by
      push_cast
      have hcongr : ∀ k ∈ Finset.Icc 1 N,
          (fejerKernel M ((k : ℝ) * β) : ℂ) =
          1 + ∑ h ∈ Finset.Icc 1 (M - 1),
            ((1 - (h : ℝ) / (M : ℝ) : ℝ) : ℂ) *
              (eExp ((k : ℝ) * ((h : ℝ) * β)) + eExp ((k : ℝ) * (-((h : ℝ) * β)))) := by
        intro k _
        rw [fejerKernel_fourier M (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro h _
        congr 1
        congr 1 <;> congr 1 <;> ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      push_cast; rfl
    have hnorm : ∑ k ∈ Finset.Icc 1 N, fejerKernel M ((k : ℝ) * β) ≤
        (N : ℝ) + ∑ h ∈ Finset.Icc 1 (M - 1),
          (1 - (h : ℝ) / (M : ℝ)) *
            (‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))‖ +
             ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))‖) := by
      have hnonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 N, fejerKernel M ((k : ℝ) * β) :=
        Finset.sum_nonneg fun k _ => fejerKernel_nonneg M _
      calc ∑ k ∈ Finset.Icc 1 N, fejerKernel M ((k : ℝ) * β)
          = ‖((∑ k ∈ Finset.Icc 1 N, fejerKernel M ((k : ℝ) * β) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
        _ = ‖(N : ℂ) + ∑ h ∈ Finset.Icc 1 (M - 1),
              ((1 - (h : ℝ) / (M : ℝ) : ℝ) : ℂ) *
                ((∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))) +
                 (∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))))‖ := by rw [hcx]
        _ ≤ ‖(N : ℂ)‖ + ‖∑ h ∈ Finset.Icc 1 (M - 1),
              ((1 - (h : ℝ) / (M : ℝ) : ℝ) : ℂ) *
                ((∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))) +
                 (∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))))‖ := norm_add_le _ _
        _ ≤ (N : ℝ) + ∑ h ∈ Finset.Icc 1 (M - 1),
              ‖((1 - (h : ℝ) / (M : ℝ) : ℝ) : ℂ) *
                ((∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))) +
                 (∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))))‖ := by
            rw [Complex.norm_natCast]
            exact add_le_add_right (norm_sum_le _ _) _
        _ ≤ (N : ℝ) + ∑ h ∈ Finset.Icc 1 (M - 1),
              (1 - (h : ℝ) / (M : ℝ)) *
                (‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))‖ +
                 ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))‖) := by
            apply add_le_add_right
            apply Finset.sum_le_sum
            intro h hh
            simp only [Finset.mem_Icc] at hh
            have hcoeff : 0 ≤ 1 - (h : ℝ) / (M : ℝ) := by
              have hle : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : h ≤ M)
              rw [sub_nonneg, div_le_one hMpos]
              exact hle
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoeff]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hcoeff
    refine hnorm.trans ?_
    rw [Finset.mul_sum]
    apply add_le_add hN_le
    apply Finset.sum_le_sum
    intro h hh
    simp only [Finset.mem_Icc] at hh
    have hcoeff_le : 1 - (h : ℝ) / (M : ℝ) ≤ 1 := by
      have : 0 ≤ (h : ℝ) / (M : ℝ) := by positivity
      linarith
    have hbound_pos :
        ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))‖ ≤
        if distToInt ((h : ℝ) * β) = 0 then L
        else min L (1 / (2 * distToInt ((h : ℝ) * β))) := by
      split_ifs with h0
      · exact (norm_sum_eExp_Icc_le N _).trans hN_le
      · exact le_min ((norm_sum_eExp_Icc_le N _).trans hN_le) (norm_sum_eExp_Icc_le_inv N _ h0)
    have hbound_neg :
        ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))‖ ≤
        if distToInt ((h : ℝ) * β) = 0 then L
        else min L (1 / (2 * distToInt ((h : ℝ) * β))) := by
      split_ifs with h0
      · exact (norm_sum_eExp_Icc_le N _).trans hN_le
      · have h0' : distToInt (-((h : ℝ) * β)) ≠ 0 := by rwa [distToInt_neg]
        have hinv := norm_sum_eExp_Icc_le_inv N (-((h : ℝ) * β)) h0'
        rw [distToInt_neg] at hinv
        exact le_min ((norm_sum_eExp_Icc_le N _).trans hN_le) hinv
    have hsum_nonneg : 0 ≤ ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))‖ +
        ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))‖ := by positivity
    calc (1 - (h : ℝ) / (M : ℝ)) *
          (‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))‖ +
           ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))‖)
        ≤ 1 * (‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * ((h : ℝ) * β))‖ +
               ‖∑ k ∈ Finset.Icc 1 N, eExp ((k : ℝ) * (-((h : ℝ) * β)))‖) :=
          mul_le_mul_of_nonneg_right hcoeff_le hsum_nonneg
      _ ≤ 2 * (if distToInt ((h : ℝ) * β) = 0 then L
               else min L (1 / (2 * distToInt ((h : ℝ) * β)))) := by linarith
  calc (((Finset.Icc 1 N).filter fun k : ℕ =>
        distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ)
      ≤ (Real.pi ^ 2 / (4 * (M : ℝ))) * ∑ k ∈ Finset.Icc 1 N, fejerKernel M ((k : ℝ) * β) := hstep1
    _ ≤ (Real.pi ^ 2 / (4 * (M : ℝ))) *
          (L + 2 * ∑ h ∈ Finset.Icc 1 (M - 1),
            if distToInt ((h : ℝ) * β) = 0 then L
            else min L (1 / (2 * distToInt ((h : ℝ) * β)))) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = Real.pi ^ 2 * L / (4 * (M : ℝ)) +
        (Real.pi ^ 2 / (2 * (M : ℝ))) *
          ∑ h ∈ Finset.Icc 1 (M - 1),
            if distToInt ((h : ℝ) * β) = 0 then L
            else min L (1 / (2 * distToInt ((h : ℝ) * β))) := by ring

theorem lem_4_2_fejer_clean_proved (M : ℕ) (hM : 2 ≤ M) (L : ℝ) (hL : 1 ≤ L) (β : ℝ)
    (hsep : ∀ h : ℕ, 1 ≤ h → h ≤ M - 1 → (M : ℝ) / L ≤ distToInt ((h : ℝ) * β)) :
    (((Finset.Icc 1 (Nat.floor L)).filter fun k : ℕ =>
      distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ) <
    Real.pi ^ 2 * L / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hLpos : (0 : ℝ) < L := by linarith
  have hgen := lem_4_2_fejer_general_proved M hM L hL β
  have hsum_lt :
      (∑ h ∈ Finset.Icc 1 (M - 1),
        if distToInt ((h : ℝ) * β) = 0 then L
        else min L (1 / (2 * distToInt ((h : ℝ) * β)))) < L / 2 := by
    have hterm : ∀ h ∈ Finset.Icc 1 (M - 1),
        (if distToInt ((h : ℝ) * β) = 0 then L
         else min L (1 / (2 * distToInt ((h : ℝ) * β)))) ≤ L / (2 * (M : ℝ)) := by
      intro h hh
      simp only [Finset.mem_Icc] at hh
      have hge := hsep h hh.1 hh.2
      have hpos : 0 < distToInt ((h : ℝ) * β) := lt_of_lt_of_le (by positivity) hge
      simp only [ne_of_gt hpos, ↓reduceIte]
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (M : ℝ) ≤ distToInt ((h : ℝ) * β) * L := (div_le_iff₀ hLpos).mp hge
      linarith
    calc (∑ h ∈ Finset.Icc 1 (M - 1),
          if distToInt ((h : ℝ) * β) = 0 then L
          else min L (1 / (2 * distToInt ((h : ℝ) * β))))
        ≤ ∑ _h ∈ Finset.Icc 1 (M - 1), (L / (2 * (M : ℝ))) := Finset.sum_le_sum hterm
      _ = ((M - 1 : ℕ) : ℝ) * (L / (2 * (M : ℝ))) := by simp
      _ < (M : ℝ) * (L / (2 * (M : ℝ))) := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact_mod_cast (by omega : M - 1 < M)
      _ = L / 2 := by field_simp
  have hpiM_pos : 0 < Real.pi ^ 2 / (2 * (M : ℝ)) := by positivity
  have hstrict := mul_lt_mul_of_pos_left hsum_lt hpiM_pos
  have hhalf : Real.pi ^ 2 / (2 * (M : ℝ)) * (L / 2) = Real.pi ^ 2 * L / (4 * (M : ℝ)) := by ring
  have hadd : Real.pi ^ 2 * L / (4 * (M : ℝ)) + Real.pi ^ 2 * L / (4 * (M : ℝ)) =
      Real.pi ^ 2 * L / (2 * (M : ℝ)) := by ring
  linarith

/-! ### 3. Elementary Divisor, Totient, and Prime-Band Bounds -/

lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

lemma real_one_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  have h := real_prod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) hf
  simpa using h

lemma real_prod_le_prod_of_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hs_nonneg : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hst hi))
  have hdiff : 1 ≤ ∏ i ∈ t \ s, f i := real_one_le_prod fun i hi => hf i (Finset.sdiff_subset hi)
  calc ∏ i ∈ s, f i = 1 * ∏ i ∈ s, f i := (one_mul _).symm
    _ ≤ (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hdiff hs_nonneg

lemma log_le_rpow_const (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.log x ≤ C * x ^ a := by
  refine ⟨1 / a, by positivity, ?_⟩
  intro x hx
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ a) ≤ x ^ a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hxpos] at h1
  have h2 : a * Real.log x ≤ x ^ a := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
  linarith

private lemma nat_add_one_le_bernoulli (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) (e : ℕ) :
    ((e + 1 : ℕ) : ℝ) ≤ max 1 (1 / ((p : ℝ) ^ ε - 1)) * ((p : ℝ) ^ ε) ^ e := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpe_gt : 1 < (p : ℝ) ^ ε := Real.one_lt_rpow hp1 hε
  set t := (p : ℝ) ^ ε - 1
  have ht_pos : 0 < t := sub_pos.mpr hpe_gt
  have hpe_eq : (p : ℝ) ^ ε = 1 + t := by simp [t]
  have hbern : 1 + (e : ℝ) * t ≤ (1 + t) ^ e := one_add_mul_le_pow (by linarith) e
  rw [hpe_eq]
  by_cases ht1 : 1 ≤ t
  · have hle : ((e + 1 : ℕ) : ℝ) ≤ 1 + (e : ℝ) * t := by
      push_cast; nlinarith
    calc ((e + 1 : ℕ) : ℝ) ≤ 1 + (e : ℝ) * t := hle
      _ ≤ (1 + t) ^ e := hbern
      _ = 1 * (1 + t) ^ e := (one_mul _).symm
      _ ≤ max 1 (1 / t) * (1 + t) ^ e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at ht1
    have hle : t * ((e + 1 : ℕ) : ℝ) ≤ 1 + (e : ℝ) * t := by
      push_cast; nlinarith
    have hle2 : ((e + 1 : ℕ) : ℝ) ≤ (1 / t) * (1 + t) ^ e := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ht_pos]
      nlinarith
    exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

lemma divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ ε := by
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 2
  set C : ℝ := ∏ p ∈ (Finset.Icc 2 P₀).filter Nat.Prime, max 1 (1 / ((p : ℝ) ^ ε - 1))
  have hC_pos : 0 < C := by
    apply Finset.prod_pos
    intro p _
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro q hq
  have hq0 : q ≠ 0 := by omega
  have hdiv_prod : q.divisors.card = ∏ p ∈ q.primeFactors, (q.factorization p + 1) :=
    Nat.card_divisors hq0
  have hq_prod : q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) :=
    Nat.prod_primeFactors_pow_factorization hq0
  have hq_rpow : (q : ℝ) ^ ε = ∏ p ∈ q.primeFactors, ((p : ℝ) ^ ε) ^ (q.factorization p) := by
    have h1 : (q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (q.factorization p)) := by
      conv_lhs => rw [hq_prod]
      push_cast
      rfl
    rw [h1, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity) ε]
    apply Finset.prod_congr rfl
    intro p _
    rw [← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_natCast (p : ℝ),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
  rw [hdiv_prod, Nat.cast_prod, hq_rpow]
  have hfactor : ∀ p ∈ q.primeFactors,
      ((q.factorization p + 1 : ℕ) : ℝ) ≤
      (if p ≤ P₀ then max 1 (1 / ((p : ℝ) ^ ε - 1)) else 1) *
        ((p : ℝ) ^ ε) ^ (q.factorization p) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hp_prime.two_le
    split_ifs with hle
    · exact nat_add_one_le_bernoulli p hp2 ε hε (q.factorization p)
    · push Not at hle
      have hp_big : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have h1 : (2 : ℝ) ^ (1 / ε) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (1 / ε)) ≤ p)
        exact h1.trans h2
      have hpe_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_big (le_of_lt hε)
      have hpow : ((q.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q.factorization p) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := q.factorization p))
      rw [one_mul]
      exact hpow.trans (pow_le_pow_left₀ (by positivity) hpe_ge2 _)
  have hprod_le :
      (∏ p ∈ q.primeFactors, ((q.factorization p + 1 : ℕ) : ℝ)) ≤
      (∏ p ∈ q.primeFactors, if p ≤ P₀ then max 1 (1 / ((p : ℝ) ^ ε - 1)) else 1) *
      (∏ p ∈ q.primeFactors, ((p : ℝ) ^ ε) ^ (q.factorization p)) := by
    rw [← Finset.prod_mul_distrib]
    exact real_prod_le_prod (fun _ _ => by positivity) hfactor
  refine hprod_le.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity))
  have hsub : q.primeFactors.filter (· ≤ P₀) ⊆ (Finset.Icc 2 P₀).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1.two_le, hp.2⟩, hp.1.1⟩
  calc (∏ p ∈ q.primeFactors, if p ≤ P₀ then max 1 (1 / ((p : ℝ) ^ ε - 1)) else 1)
      = ∏ p ∈ q.primeFactors.filter (· ≤ P₀), max 1 (1 / ((p : ℝ) ^ ε - 1)) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ ≤ ∏ p ∈ (Finset.Icc 2 P₀).filter Nat.Prime, max 1 (1 / ((p : ℝ) ^ ε - 1)) :=
        real_prod_le_prod_of_subset hsub (fun _ _ => le_max_left _ _)

lemma pow_primeFactors_card_le_rpow (B : ℝ) (hB : 1 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → B ^ q.primeFactors.card ≤ C * (q : ℝ) ^ ε := by
  set P₀ : ℕ := Nat.ceil (B ^ (1 / ε)) + 2
  set C : ℝ := B ^ P₀
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro q hq
  have hq0 : q ≠ 0 := by omega
  have hq_ge : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    have hnat : (∏ p ∈ q.primeFactors, p) ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  have hq_rpow : (∏ p ∈ q.primeFactors, (p : ℝ) ^ ε) ≤ (q : ℝ) ^ ε := by
    have heq : (∏ p ∈ q.primeFactors, (p : ℝ)) ^ ε = ∏ p ∈ q.primeFactors, (p : ℝ) ^ ε :=
      (Real.finsetProd_rpow q.primeFactors (fun p => (p : ℝ)) (fun _ _ => by positivity) ε).symm
    rw [← heq]
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => by positivity) hq_ge (le_of_lt hε)
  have hcard : B ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, B := by
    simp [Finset.prod_const]
  rw [hcard]
  have hfactor : ∀ p ∈ q.primeFactors,
      B ≤ (if p ≤ P₀ then B else 1) * (p : ℝ) ^ ε := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    split_ifs with hle
    · have : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow hp1 (le_of_lt hε)
      nlinarith
    · push Not at hle
      rw [one_mul]
      have hp_big : B ^ (1 / ε) ≤ (p : ℝ) := by
        have h1 : B ^ (1 / ε) ≤ (Nat.ceil (B ^ (1 / ε)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (B ^ (1 / ε)) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (B ^ (1 / ε)) ≤ p)
        exact h1.trans h2
      calc B = (B ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_big (le_of_lt hε)
  have hprod_le :
      (∏ _p ∈ q.primeFactors, B) ≤
      (∏ p ∈ q.primeFactors, if p ≤ P₀ then B else 1) * (∏ p ∈ q.primeFactors, (p : ℝ) ^ ε) := by
    rw [← Finset.prod_mul_distrib]
    exact real_prod_le_prod (fun _ _ => by positivity) hfactor
  have hpref : (∏ p ∈ q.primeFactors, if p ≤ P₀ then B else 1) ≤ C := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hsub : q.primeFactors.filter (· ≤ P₀) ⊆ Finset.Icc 1 P₀ := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.pos, hp.2⟩
    have hcard_le : (q.primeFactors.filter (· ≤ P₀)).card ≤ P₀ := by
      calc (q.primeFactors.filter (· ≤ P₀)).card ≤ (Finset.Icc 1 P₀).card := Finset.card_le_card hsub
        _ = P₀ := by simp
    exact pow_le_pow_right₀ hB hcard_le
  calc (∏ _p ∈ q.primeFactors, B)
      ≤ (∏ p ∈ q.primeFactors, if p ≤ P₀ then B else 1) * (∏ p ∈ q.primeFactors, (p : ℝ) ^ ε) := hprod_le
    _ ≤ C * (q : ℝ) ^ ε := mul_le_mul hpref hq_rpow (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

/-! ### 4. Telescoping totient bound `q / φ(q) ≤ ω(q) + 1 = o(log q)` -/

private lemma prod_div_pred_le_card_add_one (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ≤ (S.card : ℝ) + 1 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · set m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      set S' := S.erase m
      have hssub : S' ⊂ S := Finset.erase_ssubset hm_mem
      have hS'_ge : ∀ p ∈ S', 2 ≤ p := fun p hp => hS p (Finset.mem_of_mem_erase hp)
      have hih := ih S' hssub hS'_ge
      have hcard_S : S.card = S'.card + 1 := (Finset.card_erase_add_one hm_mem).symm
      -- Every element of S is in Icc 2 m, so S.card ≤ m - 1, hence S'.card + 2 ≤ m
      have hsub : S ⊆ Finset.Icc 2 m := by
        intro p hp
        exact Finset.mem_Icc.mpr ⟨hS p hp, Finset.le_max' S p hp⟩
      have hm_ge : S'.card + 2 ≤ m := by
        have hc : S.card ≤ (Finset.Icc 2 m).card := Finset.card_le_card hsub
        have hIcc : (Finset.Icc 2 m).card = m - 1 := by simp
        have hm2 : 2 ≤ m := hS m hm_mem
        omega
      have hratio : (m : ℝ) / ((m : ℝ) - 1) ≤ ((S'.card : ℝ) + 2) / ((S'.card : ℝ) + 1) := by
        have hm_r : (S'.card : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      rw [← Finset.mul_prod_erase S _ hm_mem, hcard_S]
      have hprod_nonneg : 0 ≤ ∏ p ∈ S', ((p : ℝ) / ((p : ℝ) - 1)) := by
        apply Finset.prod_nonneg
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS'_ge p hp
        exact div_nonneg (by linarith) (by linarith)
      calc ((m : ℝ) / ((m : ℝ) - 1)) * (∏ p ∈ S', ((p : ℝ) / ((p : ℝ) - 1)))
          ≤ (((S'.card : ℝ) + 2) / ((S'.card : ℝ) + 1)) * ((S'.card : ℝ) + 1) :=
            mul_le_mul hratio hih hprod_nonneg (by positivity)
        _ = ((S'.card + 1 : ℕ) : ℝ) + 1 := by
            push_cast
            field_simp
            ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma factorial_le_prod_of_ge_two (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (S.card + 1).factorial ≤ ∏ p ∈ S, p := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · set m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      set S' := S.erase m
      have hssub : S' ⊂ S := Finset.erase_ssubset hm_mem
      have hS'_ge : ∀ p ∈ S', 2 ≤ p := fun p hp => hS p (Finset.mem_of_mem_erase hp)
      have hih := ih S' hssub hS'_ge
      have hcard_S : S.card = S'.card + 1 := (Finset.card_erase_add_one hm_mem).symm
      have hsub : S ⊆ Finset.Icc 2 m := fun p hp => Finset.mem_Icc.mpr ⟨hS p hp, Finset.le_max' S p hp⟩
      have hm_ge : S'.card + 2 ≤ m := by
        have hc : S.card ≤ (Finset.Icc 2 m).card := Finset.card_le_card hsub
        have hIcc : (Finset.Icc 2 m).card = m - 1 := by simp
        have hm2 : 2 ≤ m := hS m hm_mem
        omega
      rw [← Finset.mul_prod_erase S _ hm_mem, hcard_S, Nat.factorial_succ]
      exact Nat.mul_le_mul hm_ge hih
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

lemma div_totient_le_primeFactors_add_one (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ (q.primeFactors.card : ℝ) + 1 := by
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq_tot : (Nat.totient q : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℚ))⁻¹) :=
      Nat.totient_eq_mul_prod_factors q
    have hcast := congrArg (Rat.cast (K := ℝ)) hq_tot
    simpa [Rat.cast_prod] using hcast
  -- Wait: rewrite cleanly via Nat.totient_eq_mul_prod_factors directly in ℝ
  have hprod_eq : (q : ℝ) / (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hprod_ne : (∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    rw [htot, div_mul_eq_div_div, div_self hq0, one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith
    field_simp [hp0, hp1]
  rw [hprod_eq]
  exact prod_div_pred_le_card_add_one q.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)

lemma factorial_primeFactors_add_one_le (q : ℕ) (hq : 1 ≤ q) :
    (q.primeFactors.card + 1).factorial ≤ q := by
  have h1 := factorial_le_prod_of_ge_two q.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact h1.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))

lemma exists_totient_div_ge_const_div_log (C : ℝ) (hC : 0 < C) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      C / Real.log (q : ℝ) ≤ (Nat.totient q : ℝ) / (q : ℝ) := by
  set K : ℕ := 2 * Nat.ceil (Real.exp (2 * C)) + 4
  set q₀ : ℕ := max 3 (Nat.ceil (Real.exp (C * ((K : ℝ) + 1))) + 1)
  refine ⟨q₀, le_max_left _ _, ?_⟩
  intro q hq
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hq
  have hq_exp : Real.exp (C * ((K : ℝ) + 1)) < (q : ℝ) := by
    have h1 : Real.exp (C * ((K : ℝ) + 1)) ≤ (Nat.ceil (Real.exp (C * ((K : ℝ) + 1))) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp (C * ((K : ℝ) + 1))) + 1 ≤ q := le_trans (le_max_right _ _) hq
    have h2r : (Nat.ceil (Real.exp (C * ((K : ℝ) + 1))) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set k := q.primeFactors.card
  have hk_bound : C * ((k : ℝ) + 1) ≤ Real.log (q : ℝ) := by
    by_cases hkK : k ≤ K
    · have h1 : C * ((k : ℝ) + 1) ≤ C * ((K : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
        exact_mod_cast Nat.add_le_add_right hkK 1
      have h2 : C * ((K : ℝ) + 1) < Real.log (q : ℝ) := by
        rw [← Real.log_exp (C * ((K : ℝ) + 1))]
        exact Real.log_lt_log (Real.exp_pos _) hq_exp
      linarith
    · push Not at hkK
      set m := (k + 1) / 2
      have hm_ge : Nat.ceil (Real.exp (2 * C)) ≤ m := by omega
      have hpow_le_fac : m ^ (k + 1 - m) ≤ (k + 1).factorial := by
        have hprod : (∏ j ∈ Finset.Icc (m + 1) (k + 1), m) ≤
            ∏ j ∈ Finset.Icc (m + 1) (k + 1), j :=
          Finset.prod_le_prod (fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
        have hcard : (Finset.Icc (m + 1) (k + 1)).card = k + 1 - m := by
          simp
        rw [Finset.prod_const, hcard] at hprod
        have hfac : (∏ j ∈ Finset.Icc (m + 1) (k + 1), j) ≤ (k + 1).factorial := by
          have hsub : Finset.Icc (m + 1) (k + 1) ⊆ Finset.Icc 1 (k + 1) := by
            intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          have h1 : (∏ j ∈ Finset.Icc (m + 1) (k + 1), j) ≤ ∏ j ∈ Finset.Icc 1 (k + 1), j :=
            Finset.prod_le_prod_of_subset_of_one_le hsub (fun j hj _ => by
              simp only [Finset.mem_Icc] at hj; omega)
          have h2 : (∏ j ∈ Finset.Icc 1 (k + 1), j) = (k + 1).factorial := by
            induction (k + 1) with
            | zero => simp
            | succ n ih =>
              rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]
          exact h1.trans_eq h2
        exact hprod.trans hfac
      have hpow_le_q : ((m : ℝ) ^ (k + 1 - m)) ≤ (q : ℝ) := by
        exact_mod_cast hpow_le_fac.trans (factorial_primeFactors_add_one_le q (by omega))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      have hlog_ge : ((k + 1 - m : ℕ) : ℝ) * Real.log (m : ℝ) ≤ Real.log (q : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow_le_q
      have hm_ge_exp : Real.exp (2 * C) ≤ (m : ℝ) := by
        have h1 : Real.exp (2 * C) ≤ (Nat.ceil (Real.exp (2 * C)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.exp (2 * C)) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        exact h1.trans h2
      have hlogm : 2 * C ≤ Real.log (m : ℝ) := by
        rw [← Real.log_exp (2 * C)]
        exact Real.log_le_log (Real.exp_pos _) hm_ge_exp
      have hhalf : ((k : ℝ) + 1) / 2 ≤ ((k + 1 - m : ℕ) : ℝ) := by
        have hnat : k + 1 ≤ 2 * (k + 1 - m) := by omega
        have hr : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 - m : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr
        linarith
      calc C * ((k : ℝ) + 1) = (((k : ℝ) + 1) / 2) * (2 * C) := by ring
        _ ≤ ((k + 1 - m : ℕ) : ℝ) * Real.log (m : ℝ) :=
          mul_le_mul hhalf hlogm (by positivity) (by positivity)
        _ ≤ Real.log (q : ℝ) := hlog_ge
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hdiv := div_totient_le_primeFactors_add_one q (by omega)
  rw [div_le_div_iff₀ hlog_pos (by positivity : (0 : ℝ) < (q : ℝ))]
  have h1 : C * (q : ℝ) ≤ C * (((k : ℝ) + 1) * (Nat.totient q : ℝ)) := by
    have hq_le : (q : ℝ) ≤ ((k : ℝ) + 1) * (Nat.totient q : ℝ) := (div_le_iff₀ hphi_pos).mp hdiv
    exact mul_le_mul_of_nonneg_left hq_le (le_of_lt hC)
  have h2 : C * (((k : ℝ) + 1) * (Nat.totient q : ℝ)) ≤ Real.log (q : ℝ) * (Nat.totient q : ℝ) := by
    nlinarith
  linarith

/-! ### 5. Elementary Chebyshev Quarter-Band Prime Lower Bound -/

lemma exists_quarter_prime_band_lower :
    ∃ y₀ : ℕ, 100 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      (y : ℝ) / (3 * Real.log (y : ℝ)) ≤
        (((Finset.Icc 1 y).filter fun p => Nat.Prime p ∧ y < 4 * p).card : ℝ) := by
  -- Using Mathlib's Chebyshev `theta_ge` and `theta_le_log4_mul_x`:
  -- θ(y) - θ(y / 4) ≥ (log 2 / 2) * y - log(y + 1) - 2 √y log y ≥ y / 3 for large y!
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  -- Choose y₀ large enough that log(y+1) + 2 √y log y ≤ 0.01 * y for all y ≥ y₀
  obtain ⟨Clog, hClog_pos, hlog_le⟩ := log_le_rpow_const (1 / 4 : ℝ) (by norm_num)
  set y₀ : ℕ := max 100 (Nat.ceil ((400 * Clog + 400) ^ (4 : ℕ)) + 1)
  refine ⟨y₀, le_max_left _ _, ?_⟩
  intro y hy
  have hy100 : 100 ≤ y := le_trans (le_max_left _ _) hy
  have hypos : (0 : ℝ) < (y : ℝ) := by positivity
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  -- Lower bound θ(y) - θ(y / 4)
  have hth_y : (y : ℝ) * Real.log 2 - Real.log ((y : ℝ) + 1) - 2 * Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤
      Chebyshev.theta (y : ℝ) := Chebyshev.theta_ge y
  have hth_q : Chebyshev.theta ((y : ℝ) / 4) ≤ Real.log 4 * ((y : ℝ) / 4) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  rw [hlog4] at hth_q
  -- Upper bound θ(y) - θ(y / 4) by (# primes in (y/4, y]) * log y
  have hth_diff : Chebyshev.theta (y : ℝ) - Chebyshev.theta ((y : ℝ) / 4) ≤
      (((Finset.Icc 1 y).filter fun p => Nat.Prime p ∧ y < 4 * p).card : ℝ) * Real.log (y : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    have hsub : Nat.primesLE ⌊(y : ℝ) / 4⌋₊ ⊆ Nat.primesLE ⌊(y : ℝ)⌋₊ := by
      intro p hp
      simp only [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.floor_mono (by linarith)), hp.2⟩
    rw [← Finset.sum_sdiff_eq_sub hsub]
    have hsdiff_sub : Nat.primesLE ⌊(y : ℝ)⌋₊ \ Nat.primesLE ⌊(y : ℝ) / 4⌋₊ ⊆
        (Finset.Icc 1 y).filter fun p => Nat.Prime p ∧ y < 4 * p := by
      intro p hp
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hpy : p ≤ y := by
        simpa [Nat.floor_natCast] using hp.1.1
      have hp_gt : ¬ p ≤ ⌊(y : ℝ) / 4⌋₊ := fun h => hp.2 ⟨h, hp.1.2⟩
      have h4p : y < 4 * p := by
        have hlt : (y : ℝ) / 4 < (p : ℝ) := by
          have := Nat.lt_floor_add_one ((y : ℝ) / 4)
          have hp_ge : ⌊(y : ℝ) / 4⌋₊ + 1 ≤ p := by omega
          have hp_ger : (⌊(y : ℝ) / 4⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_ge
          linarith
        have h4r : (y : ℝ) < 4 * (p : ℝ) := by linarith
        exact_mod_cast h4r
      exact ⟨⟨hp.1.2.pos, hpy⟩, hp.1.2, h4p⟩
    calc ∑ p ∈ Nat.primesLE ⌊(y : ℝ)⌋₊ \ Nat.primesLE ⌊(y : ℝ) / 4⌋₊, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Nat.primesLE ⌊(y : ℝ)⌋₊ \ Nat.primesLE ⌊(y : ℝ) / 4⌋₊, Real.log (y : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_sdiff, Nat.mem_primesLE] at hp
          have hpy : p ≤ y := by simpa [Nat.floor_natCast] using hp.1.1
          exact Real.log_le_log (by exact_mod_cast hp.1.2.pos) (by exact_mod_cast hpy)
      _ = ((Nat.primesLE ⌊(y : ℝ)⌋₊ \ Nat.primesLE ⌊(y : ℝ) / 4⌋₊).card : ℝ) * Real.log (y : ℝ) := by
          simp
      _ ≤ (((Finset.Icc 1 y).filter fun p => Nat.Prime p ∧ y < 4 * p).card : ℝ) * Real.log (y : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hlogy_pos)
          exact_mod_cast Finset.card_le_card hsdiff_sub
  -- Error term bound: log(y+1) + 2 √y log y ≤ 0.01 * y
  have herr : Real.log ((y : ℝ) + 1) + 2 * Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ (0.01 : ℝ) * (y : ℝ) := by
    have hy4 : 400 * Clog + 400 ≤ (y : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (400 * Clog + 400) ^ (4 : ℕ) ≤ (y : ℝ) := by
        have ha : (400 * Clog + 400) ^ (4 : ℕ) ≤ (Nat.ceil ((400 * Clog + 400) ^ (4 : ℕ)) : ℝ) :=
          Nat.le_ceil _
        have hb : Nat.ceil ((400 * Clog + 400) ^ (4 : ℕ)) + 1 ≤ y := le_trans (le_max_right _ _) hy
        have hbr : (Nat.ceil ((400 * Clog + 400) ^ (4 : ℕ)) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hb
        linarith
      calc 400 * Clog + 400 = ((400 * Clog + 400) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ (y : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hlogy_le : Real.log (y : ℝ) ≤ Clog * (y : ℝ) ^ (1 / 4 : ℝ) :=
      hlog_le (y : ℝ) (by exact_mod_cast (by omega : 1 ≤ y))
    have hy1_r : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
    have hlogyp1_le : Real.log ((y : ℝ) + 1) ≤ Real.log (2 * (y : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2y : Real.log (2 * (y : ℝ)) = Real.log 2 + Real.log (y : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hypos)
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hsqrt : Real.sqrt (y : ℝ) = (y : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (y : ℝ)
    have hpow_prod : (y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ) = (y : ℝ) := by
      rw [← Real.rpow_add hypos, ← Real.rpow_add hypos]
      norm_num
    have hy14_pos : 0 < (y : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hy14_ge1 : 1 ≤ (y : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ y)) (by norm_num)
    have hy12_ge1 : 1 ≤ (y : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ y)) (by norm_num)
    have hterm1 : 2 * Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ (0.005 : ℝ) * (y : ℝ) := by
      rw [hsqrt]
      calc 2 * (y : ℝ) ^ (1 / 2 : ℝ) * Real.log (y : ℝ)
          ≤ 2 * (y : ℝ) ^ (1 / 2 : ℝ) * (Clog * (y : ℝ) ^ (1 / 4 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hlogy_le (by positivity)
        _ = (2 * Clog) * ((y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (0.005 * (y : ℝ) ^ (1 / 4 : ℝ)) * ((y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith
        _ = (0.005 : ℝ) * ((y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (0.005 : ℝ) * (y : ℝ) := by rw [hpow_prod]
    have hterm2 : Real.log ((y : ℝ) + 1) ≤ (0.005 : ℝ) * (y : ℝ) := by
      have h1 : Real.log ((y : ℝ) + 1) ≤ 1 + Clog * (y : ℝ) ^ (1 / 4 : ℝ) := by linarith
      have h2 : 1 + Clog * (y : ℝ) ^ (1 / 4 : ℝ) ≤ (1 + Clog) * (y : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
      have h3 : (1 + Clog) * (y : ℝ) ^ (1 / 4 : ℝ) ≤
          (0.005 * (y : ℝ) ^ (1 / 4 : ℝ)) * ((y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ)) := by
        have ha : 1 + Clog ≤ 0.005 * (y : ℝ) ^ (1 / 4 : ℝ) := by linarith
        have hb : (y : ℝ) ^ (1 / 4 : ℝ) ≤ (y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
        exact mul_le_mul ha hb (by positivity) (by positivity)
      calc Real.log ((y : ℝ) + 1)
          ≤ (0.005 * (y : ℝ) ^ (1 / 4 : ℝ)) * ((y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ)) :=
            h1.trans (h2.trans h3)
        _ = (0.005 : ℝ) * ((y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ) * (y : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (0.005 : ℝ) * (y : ℝ) := by rw [hpow_prod]
    linarith
  have hmain : (y : ℝ) / 3 ≤
      (((Finset.Icc 1 y).filter fun p => Nat.Prime p ∧ y < 4 * p).card : ℝ) * Real.log (y : ℝ) := by
    have hcoef : (1 / 3 : ℝ) ≤ Real.log 2 / 2 - 0.01 := by linarith
    nlinarith
  rw [div_le_iff₀ (by positivity : 0 < 3 * Real.log (y : ℝ))]
  linarith

/-! ### 6. Möbius Coprime Counting Identity -/

lemma coprime_indicator_mobius (k q : ℕ) (hq : 1 ≤ q) :
    (if Nat.Coprime k q then (1 : ℤ) else 0) =
      ∑ e ∈ q.divisors, if e ∣ k then ArithmeticFunction.moebius e else 0 := by
  have hsum : (∑ e ∈ (Nat.gcd k q).divisors, ArithmeticFunction.moebius e) =
      if Nat.gcd k q = 1 then 1 else 0 := by
    have h := ArithmeticFunction.moebius_mul_coe_zeta
    have h1 := congr_fun (congr_arg DFunLike.coe h) (Nat.gcd k q)
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero] at h1
    have hne : Nat.gcd k q ≠ 0 := by
      intro h0
      have := (Nat.gcd_eq_zero_iff.mp h0).2
      omega
    rw [← h1, Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x * if y = 0 then 0 else 1)]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_ne : Nat.gcd k q / d ≠ 0 := by
      have hdvd := Nat.dvd_of_mem_divisors hd
      intro hz
      have := Nat.mul_div_cancel' hdvd
      rw [hz, mul_zero] at this
      exact hne this.symm
    simp [hd_ne]
  change (if Nat.gcd k q = 1 then (1 : ℤ) else 0) = _
  rw [← hsum]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hek, heq⟩, _⟩
    exact ⟨⟨heq, by omega⟩, hek⟩
  · rintro ⟨⟨heq, hq0⟩, hek⟩
    exact ⟨⟨hek, heq⟩, fun h0 => hq0 (Nat.gcd_eq_zero_iff.mp h0).2⟩

private lemma coprime_Icc_card_eq_sum_mobius (L q : ℕ) (hq : 1 ≤ q) :
    (((Finset.Icc 1 L).filter fun k => Nat.Coprime k q).card : ℤ) =
      ∑ e ∈ q.divisors, ArithmeticFunction.moebius e * ((L / e : ℕ) : ℤ) := by
  have h1 : (((Finset.Icc 1 L).filter fun k => Nat.Coprime k q).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 L, if Nat.Coprime k q then (1 : ℤ) else 0 := by
    simp [Finset.sum_boole]
  rw [h1]
  simp_rw [coprime_indicator_mobius _ q hq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have hbij : ((Finset.Icc 1 L).filter (e ∣ ·)).card = (Finset.Icc 1 (L / e)).card := by
    refine Finset.card_bij (fun k _ => k / e) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨⟨hk1, hkL⟩, ⟨m, rfl⟩⟩ := hk
      rw [Nat.mul_div_cancel_left _ he_pos]
      exact ⟨by nlinarith, (Nat.le_div_iff_mul_le he_pos).mpr (by linarith)⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      have h1 := Nat.mul_div_cancel' hk₁.2
      have h2 := Nat.mul_div_cancel' hk₂.2
      rw [← h1, ← h2, heq]
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      refine ⟨e * m, ?_, Nat.mul_div_cancel_left m he_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le he_pos).mp hm.2⟩, dvd_mul_right e m⟩
  rw [hbij]
  simp

lemma coprime_count_mobius_bound (L q : ℕ) (hq : 1 ≤ q) :
    |(((Finset.Icc 1 L).filter fun k => Nat.Coprime k q).card : ℝ) -
      (L : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ))| ≤ (q.divisors.card : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hcard_int := coprime_Icc_card_eq_sum_mobius L q hq
  -- Totient identity: φ(q) / q = ∑_{e | q} μ(e) / e
  have htot_mob : (Nat.totient q : ℝ) / (q : ℝ) =
      ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) := by
    have hphi : ((Finset.Icc 1 q).filter fun k => Nat.Coprime k q).card = Nat.totient q := by
      rw [Nat.totient_eq_card_coprime]
      by_cases hq1 : q = 1
      · subst hq1; decide
      · congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
        constructor
        · rintro ⟨⟨_, hkq⟩, hcop⟩
          refine ⟨?_, hcop⟩
          by_contra hge
          have hkeq : k = q := by omega
          subst hkeq
          have := hcop.gcd_eq_one
          rw [Nat.gcd_self] at this
          exact hq1 this
        · rintro ⟨hkq, hcop⟩
          refine ⟨⟨?_, le_of_lt hkq⟩, hcop⟩
          by_contra hk0
          have : k = 0 := by omega
          subst this
          have := hcop.gcd_eq_one
          rw [Nat.gcd_zero_right] at this
          exact hq1 this
    have hconv : (Nat.totient q : ℤ) =
        ∑ e ∈ q.divisors, ArithmeticFunction.moebius e * ((q / e : ℕ) : ℤ) := by
      rw [← hphi]
      exact coprime_Icc_card_eq_sum_mobius q q hq
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    have hconv_r : (Nat.totient q : ℝ) =
        ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hconv
      simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using this
    rw [hconv_r, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    have hdvd : e ∣ q := Nat.dvd_of_mem_divisors he
    have he_ne : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
    have hdiv_cast : ((q / e : ℕ) : ℝ) = (q : ℝ) / (e : ℝ) := Nat.cast_div hdvd he_ne
    rw [hdiv_cast]
    field_simp [hq_ne, he_ne]
  have hcard_real :
      (((Finset.Icc 1 L).filter fun k => Nat.Coprime k q).card : ℝ) =
      ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℝ) * ((L / e : ℕ) : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hcard_int
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using this
  rw [hcard_real, htot_mob, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ e ∈ q.divisors,
        ((ArithmeticFunction.moebius e : ℝ) * ((L / e : ℕ) : ℝ) -
         (L : ℝ) * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)))|
      ≤ ∑ e ∈ q.divisors,
        |(ArithmeticFunction.moebius e : ℝ) * ((L / e : ℕ) : ℝ) -
         (L : ℝ) * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ q.divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
        have hmu : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree e
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
            simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
            simp
        have hfactor :
            (ArithmeticFunction.moebius e : ℝ) * ((L / e : ℕ) : ℝ) -
              (L : ℝ) * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) =
            (ArithmeticFunction.moebius e : ℝ) * (((L / e : ℕ) : ℝ) - (L : ℝ) / (e : ℝ)) := by ring
        rw [hfactor, abs_mul]
        have hfl_diff : |((L / e : ℕ) : ℝ) - (L : ℝ) / (e : ℝ)| ≤ 1 := by
          have hle1 : ((L / e : ℕ) : ℝ) ≤ (L : ℝ) / (e : ℝ) := by
            rw [le_div_iff₀ he_pos]
            exact_mod_cast Nat.div_mul_le_self L e
          have hle2 : (L : ℝ) / (e : ℝ) < ((L / e : ℕ) : ℝ) + 1 := by
            rw [div_lt_iff₀ he_pos]
            have := Nat.lt_mul_div_succ L (Nat.pos_of_mem_divisors he)
            have hr : (L : ℝ) < (e : ℝ) * (((L / e : ℕ) : ℝ) + 1) := by exact_mod_cast this
            linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
        calc |(ArithmeticFunction.moebius e : ℝ)| * |((L / e : ℕ) : ℝ) - (L : ℝ) / (e : ℝ)|
            ≤ 1 * 1 := mul_le_mul hmu hfl_diff (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (q.divisors.card : ℝ) := by simp

end LauretLinowitz.Proofs
