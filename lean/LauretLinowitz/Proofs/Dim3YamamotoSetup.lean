module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Proofs.Dim3Cotangent
public import LauretLinowitz.Proofs.Dim3Bridge
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Yamamoto (1980) Setup, Cotangent Multiset Principle, CRT Multiplier, Cases 1 and 3

Provides:
1. `cotangent_four_eq_four`: 4-vs-4 cotangent equality on `(ZMod m)ˣ` forces equal signed
   multiplicities (`f u = f (-u)`).
2. `cot_duplication`: `cot(θ) + cot(θ + π/2) = 2 cot(2θ)`.
3. `mk_yamamoto_data` and `yamamoto_quotients`: decomposition `q = ε * u₁ * u₂ * r` with
   `gcd(u₁, u₂) = 1` and reduced cotangent formula for `yamamotoI`.
4. `exists_case2_k`: CRT construction of the multiplier `k` for Yamamoto Section 4.
5. `yamamoto_case1` (Section 3) and `yamamoto_case3` (Section 5).
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz
open scoped Real

/-! ### 1. Cotangent helpers and 4-vs-4 multiset lemma -/

noncomputable def cotZ (m : ℕ) (u : (ZMod m)ˣ) : ℝ :=
  Real.cot (Real.pi * ((u : ZMod m).val : ℝ) / (m : ℝ))

lemma cot_real_add_int_mul_pi (x : ℝ) (k : ℤ) :
    Real.cot (x + (k : ℝ) * Real.pi) = Real.cot x := by
  have hreal : ∀ y : ℝ, Real.cot y = Real.cos y / Real.sin y := fun y => by
    rw [Real.cot, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hreal, hreal, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  have hne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  field_simp [hne]

lemma cot_div_eq_of_int_modEq {m : ℕ} [NeZero m] (a : ℤ) (u : (ZMod m)ˣ)
    (h : (a : ZMod m) = (u : ZMod m)) :
    Real.cot (Real.pi * (a : ℝ) / (m : ℝ)) = cotZ m u := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdvd : ((m : ℤ)) ∣ (a - ((u : ZMod m).val : ℤ)) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [h]
  obtain ⟨t, ht⟩ := hdvd
  have ha : (a : ℝ) = ((u : ZMod m).val : ℝ) + (t : ℝ) * (m : ℝ) := by
    have : a = ((u : ZMod m).val : ℤ) + (m : ℤ) * t := by linarith
    exact_mod_cast (by linarith : a = ((u : ZMod m).val : ℤ) + t * (m : ℤ))
  have harg : Real.pi * (a : ℝ) / (m : ℝ) =
      Real.pi * ((u : ZMod m).val : ℝ) / (m : ℝ) + (t : ℝ) * Real.pi := by
    rw [ha]; field_simp [hm0]
  rw [harg, cot_real_add_int_mul_pi]
  rfl

lemma cot_zmod_scaled {q d m : ℕ} [NeZero q] [NeZero m] (hq : q = d * m) (hd : 0 < d)
    (x : ZMod q) (u : (ZMod m)ˣ) (h : d ∣ x.val) (hu : ((x.val / d : ℕ) : ZMod m) = (u : ZMod m)) :
    Real.cot (Real.pi * (x.val : ℝ) / (q : ℝ)) = cotZ m u := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set t := x.val / d
  have hx : (x.val : ℝ) = (d : ℝ) * (t : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' h).symm
  have hqR : (q : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast hq
  have harg : Real.pi * (x.val : ℝ) / (q : ℝ) =
      Real.pi * ((t : ℤ) : ℝ) / (m : ℝ) := by
    rw [hx, hqR]; simp only [Int.cast_natCast]; field_simp [hdR]
  rw [harg]
  apply cot_div_eq_of_int_modEq
  simpa only [Int.cast_natCast] using hu

lemma cot_duplication (θ : ℝ) (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) :
    Real.cot θ + Real.cot (θ + Real.pi / 2) = 2 * Real.cot (2 * θ) := by
  have hreal : ∀ y : ℝ, Real.cot y = Real.cos y / Real.sin y := fun y => by
    rw [Real.cot, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hreal, hreal, hreal, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_two_mul, Real.sin_two_mul]
  have h2 : (2 : ℝ) * Real.sin θ * Real.cos θ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hsin) hcos
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  field_simp [hsin, hcos, h2]
  linear_combination (-1) * hsq

lemma cotZ_neg {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : (ZMod m)ˣ) :
    cotZ m (-u) = -cotZ m u := by
  unfold cotZ
  have hreal : ∀ y : ℝ, Real.cot y = Real.cos y / Real.sin y := fun y => by
    rw [Real.cot, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have hu_ne : (u : ZMod m) ≠ 0 := u.isUnit.ne_zero
  have hu_lt : (u : ZMod m).val < m := ZMod.val_lt (u : ZMod m)
  have hu_pos : 0 < (u : ZMod m).val := by
    by_contra h0
    have hv0 : (u : ZMod m).val = 0 := by omega
    exact hu_ne (by rw [← ZMod.natCast_zmod_val (u : ZMod m), hv0, Nat.cast_zero])
  have hval : ((-u : (ZMod m)ˣ) : ZMod m).val = m - (u : ZMod m).val := by
    have hcast : ((m - (u : ZMod m).val : ℕ) : ZMod m) = ((-u : (ZMod m)ˣ) : ZMod m) := by
      rw [Nat.cast_sub hu_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, Units.val_neg]
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  rw [hval, Nat.cast_sub hu_lt.le]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * ((m : ℝ) - ((u : ZMod m).val : ℝ)) / (m : ℝ) =
      Real.pi - Real.pi * ((u : ZMod m).val : ℝ) / (m : ℝ) := by field_simp [hmR]
  rw [harg, hreal, hreal, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- From a 4-term vs 4-term cotangent identity on `(ZMod m)ˣ` (`m ≥ 3`), every unit `u`
has equal positive and negative net multiplicity. -/
theorem cotangent_four_eq_four {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : (ZMod m)ˣ)
    (heq : cotZ m x₁ + cotZ m x₂ + cotZ m x₃ + cotZ m x₄ =
           cotZ m y₁ + cotZ m y₂ + cotZ m y₃ + cotZ m y₄) :
    ∀ u : (ZMod m)ˣ,
      ((if x₁ = u then 1 else 0) + (if x₂ = u then 1 else 0) +
       (if x₃ = u then 1 else 0) + (if x₄ = u then 1 else 0) +
       (if y₁ = -u then 1 else 0) + (if y₂ = -u then 1 else 0) +
       (if y₃ = -u then 1 else 0) + (if y₄ = -u then 1 else 0) : ℕ) =
      ((if x₁ = -u then 1 else 0) + (if x₂ = -u then 1 else 0) +
       (if x₃ = -u then 1 else 0) + (if x₄ = -u then 1 else 0) +
       (if y₁ = u then 1 else 0) + (if y₂ = u then 1 else 0) +
       (if y₃ = u then 1 else 0) + (if y₄ = u then 1 else 0) : ℕ) := by
  let f : (ZMod m)ˣ → ℚ := fun u =>
    (if x₁ = u then 1 else 0) + (if x₂ = u then 1 else 0) +
    (if x₃ = u then 1 else 0) + (if x₄ = u then 1 else 0) -
    (if y₁ = u then 1 else 0) - (if y₂ = u then 1 else 0) -
    (if y₃ = u then 1 else 0) - (if y₄ = u then 1 else 0)
  have hsum : ∑ u : (ZMod m)ˣ, (f u : ℝ) * Real.cot (Real.pi * ((u : ZMod m).val : ℝ) / (m : ℝ)) = 0 := by
    have hpt : ∀ a : (ZMod m)ˣ,
        ∑ u : (ZMod m)ˣ, (((if a = u then (1 : ℚ) else 0) : ℚ) : ℝ) * cotZ m u = cotZ m a := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro u _ hua; simp [hua.symm]
      · intro h; exact False.elim (h (Finset.mem_univ a))
    have hcalc : ∑ u : (ZMod m)ˣ, (f u : ℝ) * cotZ m u =
        (cotZ m x₁ + cotZ m x₂ + cotZ m x₃ + cotZ m x₄) -
        (cotZ m y₁ + cotZ m y₂ + cotZ m y₃ + cotZ m y₄) := by
      simp only [f, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hpt x₁, hpt x₂, hpt x₃, hpt x₄, hpt y₁, hpt y₂, hpt y₃, hpt y₄]
      ring
    change ∑ u : (ZMod m)ˣ, (f u : ℝ) * cotZ m u = 0
    rw [hcalc, heq, sub_self]
  have heven := cotangent_sum_zero_imp_even hm f hsum
  intro u
  have hfu := heven u
  have hQ : ((((if x₁ = u then 1 else 0) + (if x₂ = u then 1 else 0) +
      (if x₃ = u then 1 else 0) + (if x₄ = u then 1 else 0) +
      (if y₁ = -u then 1 else 0) + (if y₂ = -u then 1 else 0) +
      (if y₃ = -u then 1 else 0) + (if y₄ = -u then 1 else 0) : ℕ) : ℚ)) =
      ((((if x₁ = -u then 1 else 0) + (if x₂ = -u then 1 else 0) +
      (if x₃ = -u then 1 else 0) + (if x₄ = -u then 1 else 0) +
      (if y₁ = u then 1 else 0) + (if y₂ = u then 1 else 0) +
      (if y₃ = u then 1 else 0) + (if y₄ = u then 1 else 0) : ℕ) : ℚ)) := by
    simp only [f] at hfu
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    linear_combination hfu
  exact Nat.cast_injective hQ

/-- Helper: in `ZMod m` with `m ≥ 3`, no unit satisfies `u = -u`. -/
lemma unit_ne_neg_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : (ZMod m)ˣ) : u ≠ -u := by
  intro h
  have h2 : (2 : ZMod m) * (u : ZMod m) = 0 := by
    have h1 : (u : ZMod m) = -(u : ZMod m) := by simpa using congrArg Units.val h
    linear_combination h1
  have h20 : (2 : ZMod m) = 0 := by
    have := congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) h2
    simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] at this
    exact this
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h20)
  have hle : m ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- Helper: from `cotangent_four_eq_four`, if `u` appears among `x₁..x₄`, then `u` matches
one of `-x₁..-x₄, y₁..y₄`. -/
lemma cot_four_mem_right {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : (ZMod m)ˣ}
    (heq : cotZ m x₁ + cotZ m x₂ + cotZ m x₃ + cotZ m x₄ =
           cotZ m y₁ + cotZ m y₂ + cotZ m y₃ + cotZ m y₄)
    (u : (ZMod m)ˣ) (hu : x₁ = u ∨ x₂ = u ∨ x₃ = u ∨ x₄ = u) :
    x₁ = -u ∨ x₂ = -u ∨ x₃ = -u ∨ x₄ = -u ∨ y₁ = u ∨ y₂ = u ∨ y₃ = u ∨ y₄ = u := by
  have h := cotangent_four_eq_four hm x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ heq u
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, add_zero] at h
  rcases hu with rfl | rfl | rfl | rfl <;> simp at h

/-- Helper: from `cotZ m x = cotZ m y` (`m ≥ 3`), we have `x = y`. -/
lemma cotZ_injective {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x y : (ZMod m)ˣ}
    (h : cotZ m x = cotZ m y) : x = y := by
  let f : (ZMod m)ˣ → ℚ := fun u => (if x = u then 1 else 0) - (if y = u then 1 else 0)
  have hsum : ∑ u : (ZMod m)ˣ, (f u : ℝ) * Real.cot (Real.pi * ((u : ZMod m).val : ℝ) / (m : ℝ)) = 0 := by
    have hpt : ∀ a : (ZMod m)ˣ,
        ∑ u : (ZMod m)ˣ, (((if a = u then (1 : ℚ) else 0) : ℚ) : ℝ) * cotZ m u = cotZ m a := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro u _ hua; simp [hua.symm]
      · intro h0; exact False.elim (h0 (Finset.mem_univ a))
    change ∑ u : (ZMod m)ˣ, (f u : ℝ) * cotZ m u = 0
    simp only [f, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hpt, h, sub_self]
  have hx := cotangent_sum_zero_imp_even hm f hsum x
  have hne : x ≠ -x := unit_ne_neg_self hm x
  by_contra hxy
  have hxy' : y ≠ x := Ne.symm hxy
  simp only [f, ↓reduceIte, hne, hxy'] at hx
  split_ifs at hx <;> norm_num at hx

/-- Helper: from `cotZ m x₁ + cotZ m x₂ = cotZ m y₁ + cotZ m y₂` with `x₁ ≠ -x₂` and `y₁ ≠ -y₂`,
we have `{x₁, x₂} = {y₁, y₂}`. -/
lemma cotZ_two_eq_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x₁ x₂ y₁ y₂ : (ZMod m)ˣ}
    (heq : cotZ m x₁ + cotZ m x₂ = cotZ m y₁ + cotZ m y₂)
    (hx12 : x₁ ≠ -x₂) (_hy12 : y₁ ≠ -y₂) :
    (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁) := by
  let f : (ZMod m)ˣ → ℚ := fun u =>
    (if x₁ = u then 1 else 0) + (if x₂ = u then 1 else 0) -
    (if y₁ = u then 1 else 0) - (if y₂ = u then 1 else 0)
  have hsum : ∑ u : (ZMod m)ˣ, (f u : ℝ) * Real.cot (Real.pi * ((u : ZMod m).val : ℝ) / (m : ℝ)) = 0 := by
    have hpt : ∀ a : (ZMod m)ˣ,
        ∑ u : (ZMod m)ˣ, (((if a = u then (1 : ℚ) else 0) : ℚ) : ℝ) * cotZ m u = cotZ m a := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro u _ hua; simp [hua.symm]
      · intro h0; exact False.elim (h0 (Finset.mem_univ a))
    change ∑ u : (ZMod m)ˣ, (f u : ℝ) * cotZ m u = 0
    simp only [f, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hpt]
    linarith
  have hx1 := cotangent_sum_zero_imp_even hm f hsum x₁
  have hne1 : x₁ ≠ -x₁ := unit_ne_neg_self hm x₁
  have hne2 : x₂ ≠ -x₁ := fun h => hx12 (by rw [h, neg_neg])
  have hhit : x₁ = y₁ ∨ x₁ = y₂ := by
    by_contra hno
    push Not at hno
    have h1 : y₁ ≠ x₁ := Ne.symm hno.1
    have h2 : y₂ ≠ x₁ := Ne.symm hno.2
    simp only [f, ↓reduceIte, hne1, hne2, h1, h2] at hx1
    split_ifs at hx1 <;> norm_num at hx1
  rcases hhit with rfl | rfl
  · left; exact ⟨rfl, cotZ_injective hm (by linarith)⟩
  · right; exact ⟨rfl, cotZ_injective hm (by linarith)⟩

/-- Helper: from `cotZ m x = cotZ m y₁ + cotZ m y₂ + cotZ m (-z)` with `y₁ ≠ -y₂` and `x ≠ -z`,
either `y₁ = z ∧ x = y₂` or `y₂ = z ∧ x = y₁`. -/
lemma cotZ_one_eq_three {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x y₁ y₂ z : (ZMod m)ˣ}
    (h13 : cotZ m x = cotZ m y₁ + cotZ m y₂ + cotZ m (-z))
    (hy12 : y₁ ≠ -y₂) (hxz : x ≠ -z) :
    (y₁ = z ∧ x = y₂) ∨ (y₂ = z ∧ x = y₁) := by
  have h22 : cotZ m x + cotZ m z = cotZ m y₁ + cotZ m y₂ := by
    rw [cotZ_neg hm z] at h13; linarith
  rcases cotZ_two_eq_two hm h22 hxz hy12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2.symm, h1⟩
  · exact Or.inl ⟨h2.symm, h1⟩

/-! ### 2. Yamamoto decomposition `q = ε * u₁ * u₂ * r` and integer representatives -/

structure YamamotoData (q : ℕ) [NeZero q] (p p' : (ZMod q)ˣ) where
  eps : ℕ
  u₁ : ℕ
  u₂ : ℕ
  r : ℕ
  hq5 : 5 ≤ q
  heps : eps = if q % 2 = 0 then 2 else 1
  hu₁_pos : 0 < u₁
  hu₂_pos : 0 < u₂
  hr_pos : 0 < r
  hcop_u : Nat.Coprime u₁ u₂
  hq_eq : q = eps * u₁ * u₂ * r
  hd₁ : Nat.gcd ((p : ZMod q) - 1).val q = eps * u₁
  hd₂ : Nat.gcd ((p : ZMod q) + 1).val q = eps * u₂
  hd₁' : Nat.gcd ((p' : ZMod q) - 1).val q = eps * u₁
  hd₂' : Nat.gcd ((p' : ZMod q) + 1).val q = eps * u₂
  hI : ∀ k : ZMod q, k * ((p : ZMod q) - 1) ≠ 0 → k * ((p : ZMod q) + 1) ≠ 0 →
    yamamotoI p k = yamamotoI p' k

def mk_yamamoto_data {q : ℕ} [NeZero q] (hq5 : 5 ≤ q) (p p' : (ZMod q)ˣ)
    (hd₁_eq : Nat.gcd ((p : ZMod q) - 1).val q = Nat.gcd ((p' : ZMod q) - 1).val q)
    (hd₂_eq : Nat.gcd ((p : ZMod q) + 1).val q = Nat.gcd ((p' : ZMod q) + 1).val q)
    (hI : ∀ k : ZMod q, k * ((p : ZMod q) - 1) ≠ 0 → k * ((p : ZMod q) + 1) ≠ 0 →
      yamamotoI p k = yamamotoI p' k) :
    YamamotoData q p p' := by
  let d₁ := Nat.gcd ((p : ZMod q) - 1).val q
  let d₂ := Nat.gcd ((p : ZMod q) + 1).val q
  let eps := if q % 2 = 0 then 2 else 1
  have heps_pos : 0 < eps := by dsimp [eps]; split_ifs <;> omega
  have hgcd_d : Nat.gcd d₁ d₂ = eps := by
    have hd1_m : d₁ ∣ ((p : ZMod q) - 1).val := Nat.gcd_dvd_left _ _
    have hd1_q : d₁ ∣ q := Nat.gcd_dvd_right _ _
    have hd2_p : d₂ ∣ ((p : ZMod q) + 1).val := Nat.gcd_dvd_left _ _
    have hd2_q : d₂ ∣ q := Nat.gcd_dvd_right _ _
    have hgd_dvd_2 : Nat.gcd d₁ d₂ ∣ 2 := by
      have hg1 : Nat.gcd d₁ d₂ ∣ ((p : ZMod q) - 1).val := (Nat.gcd_dvd_left d₁ d₂).trans hd1_m
      have hg2 : Nat.gcd d₁ d₂ ∣ ((p : ZMod q) + 1).val := (Nat.gcd_dvd_right d₁ d₂).trans hd2_p
      have hgq : Nat.gcd d₁ d₂ ∣ q := (Nat.gcd_dvd_left d₁ d₂).trans hd1_q
      have hcast : ((2 : ℤ) : ZMod q) =
          ((((((p : ZMod q) + 1).val : ℤ) - (((p : ZMod q) - 1).val : ℤ)) : ℤ) : ZMod q) := by
        simp; ring
      have hqdvd : (q : ℤ) ∣ (((((p : ZMod q) + 1).val : ℤ) - (((p : ZMod q) - 1).val : ℤ)) - 2) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
      have hgZ : (Nat.gcd d₁ d₂ : ℤ) ∣ 2 := by
        have h1Z : (Nat.gcd d₁ d₂ : ℤ) ∣ ((p : ZMod q) - 1).val := Int.natCast_dvd_natCast.mpr hg1
        have h2Z : (Nat.gcd d₁ d₂ : ℤ) ∣ ((p : ZMod q) + 1).val := Int.natCast_dvd_natCast.mpr hg2
        have hqZ : (Nat.gcd d₁ d₂ : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hgq
        have hsub : (Nat.gcd d₁ d₂ : ℤ) ∣ ((((p : ZMod q) + 1).val : ℤ) - (((p : ZMod q) - 1).val : ℤ)) :=
          dvd_sub h2Z h1Z
        have hq' := hqZ.trans hqdvd
        have hfin : (Nat.gcd d₁ d₂ : ℤ) ∣
            (((((p : ZMod q) + 1).val : ℤ) - (((p : ZMod q) - 1).val : ℤ)) -
             (((((p : ZMod q) + 1).val : ℤ) - (((p : ZMod q) - 1).val : ℤ)) - 2)) :=
          dvd_sub hsub hq'
        simpa using hfin
      exact Int.natCast_dvd_natCast.mp hgZ
    dsimp [eps]
    split_ifs with heven
    · have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero heven
      have hp_odd : (p : ZMod q).val % 2 = 1 := by
        have hcop := ZMod.val_coe_unit_coprime p
        by_contra hnot
        have h2p : 2 ∣ (p : ZMod q).val := by omega
        have h2g : 2 ∣ Nat.gcd (p : ZMod q).val q := Nat.dvd_gcd h2p h2q
        rw [hcop] at h2g
        omega
      have h2m : 2 ∣ ((p : ZMod q) - 1).val := by
        have hcast : ((((p : ZMod q).val : ℤ) - 1 : ℤ) : ZMod q) = ((((p : ZMod q) - 1).val : ℤ) : ZMod q) := by
          simp
        have hqdvd : (q : ℤ) ∣ ((((p : ZMod q) - 1).val : ℤ) - (((p : ZMod q).val : ℤ) - 1)) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
        have h2Z : (2 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr h2q
        have h2diff := h2Z.trans hqdvd
        have h2rhs : (2 : ℤ) ∣ (((p : ZMod q).val : ℤ) - 1) := by omega
        have h2lhs : (2 : ℤ) ∣ (((p : ZMod q) - 1).val : ℤ) := by
          have := dvd_add h2diff h2rhs; simpa using this
        exact Int.natCast_dvd_natCast.mp h2lhs
      have h2p : 2 ∣ ((p : ZMod q) + 1).val := by
        have hcast : ((((p : ZMod q).val : ℤ) + 1 : ℤ) : ZMod q) = ((((p : ZMod q) + 1).val : ℤ) : ZMod q) := by
          simp
        have hqdvd : (q : ℤ) ∣ ((((p : ZMod q) + 1).val : ℤ) - (((p : ZMod q).val : ℤ) + 1)) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
        have h2Z : (2 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr h2q
        have h2diff := h2Z.trans hqdvd
        have h2rhs : (2 : ℤ) ∣ (((p : ZMod q).val : ℤ) + 1) := by omega
        have h2lhs : (2 : ℤ) ∣ (((p : ZMod q) + 1).val : ℤ) := by
          have := dvd_add h2diff h2rhs; simpa using this
        exact Int.natCast_dvd_natCast.mp h2lhs
      have h2d1 : 2 ∣ d₁ := Nat.dvd_gcd h2m h2q
      have h2d2 : 2 ∣ d₂ := Nat.dvd_gcd h2p h2q
      exact Nat.dvd_antisymm hgd_dvd_2 (Nat.dvd_gcd h2d1 h2d2)
    · have hgq : Nat.gcd d₁ d₂ ∣ q := (Nat.gcd_dvd_left d₁ d₂).trans hd1_q
      have hle : Nat.gcd d₁ d₂ ≤ 2 := Nat.le_of_dvd (by norm_num) hgd_dvd_2
      have hpos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (Nat.gcd_pos_of_pos_right _ (by omega))
      have hne2 : Nat.gcd d₁ d₂ ≠ 2 := by
        intro h2; rw [h2] at hgq; exact heven (Nat.mod_eq_zero_of_dvd hgq)
      omega
  have heps_d1 : eps ∣ d₁ := hgcd_d ▸ Nat.gcd_dvd_left d₁ d₂
  have heps_d2 : eps ∣ d₂ := hgcd_d ▸ Nat.gcd_dvd_right d₁ d₂
  let u₁ := d₁ / eps
  let u₂ := d₂ / eps
  have hd1_eq : d₁ = eps * u₁ := (Nat.mul_div_cancel' heps_d1).symm
  have hd2_eq : d₂ = eps * u₂ := (Nat.mul_div_cancel' heps_d2).symm
  have hcop_u : Nat.Coprime u₁ u₂ := by
    have h1 : Nat.gcd (eps * u₁) (eps * u₂) = eps := by rw [← hd1_eq, ← hd2_eq, hgcd_d]
    rw [Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left heps_pos (by simpa using h1)
  have hdvd_q : eps * u₁ * u₂ ∣ q := by
    have h1 : eps * u₁ ∣ q := hd1_eq ▸ Nat.gcd_dvd_right _ _
    have h2 : eps * u₂ ∣ q := hd2_eq ▸ Nat.gcd_dvd_right _ _
    have heps_q : eps ∣ q := dvd_trans (dvd_mul_right eps u₁) h1
    obtain ⟨q0, hq0⟩ := heps_q
    rw [hq0] at h1 h2 ⊢
    have hu1 : u₁ ∣ q0 := (Nat.mul_dvd_mul_iff_left heps_pos).mp h1
    have hu2 : u₂ ∣ q0 := (Nat.mul_dvd_mul_iff_left heps_pos).mp h2
    have hu12 : u₁ * u₂ ∣ q0 := hcop_u.mul_dvd_of_dvd_of_dvd hu1 hu2
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left eps hu12
  let r := q / (eps * u₁ * u₂)
  have hq_eq : q = eps * u₁ * u₂ * r := (Nat.mul_div_cancel' hdvd_q).symm
  have hu₁_pos : 0 < u₁ := Nat.pos_of_ne_zero fun h0 => by
    have : q = 0 := by rw [hq_eq, h0]; simp
    omega
  have hu₂_pos : 0 < u₂ := Nat.pos_of_ne_zero fun h0 => by
    have : q = 0 := by rw [hq_eq, h0]; simp
    omega
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by
    have : q = 0 := by rw [hq_eq, h0]; simp
    omega
  exact
    { eps := eps, u₁ := u₁, u₂ := u₂, r := r, hq5 := hq5, heps := rfl,
      hu₁_pos := hu₁_pos, hu₂_pos := hu₂_pos, hr_pos := hr_pos,
      hcop_u := hcop_u, hq_eq := hq_eq,
      hd₁ := hd1_eq, hd₂ := hd2_eq,
      hd₁' := hd₁_eq.symm.trans hd1_eq, hd₂' := hd₂_eq.symm.trans hd2_eq,
      hI := hI }

/-- Extracts the 8 coprime quotients `(a, b, c, d)` and `(a', b', c', d')` as integers
(and proves their coprimality to `u₂ * r` and `u₁ * r`). -/
lemma yamamoto_quotients {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p') :
    let s : (ZMod q)ˣ := p⁻¹
    let s' : (ZMod q)ˣ := p'⁻¹
    let r₁ := D.u₂ * D.r
    let r₂ := D.u₁ * D.r
    ∃ (a b a' b' : ℕ) (c d c' d' : ℕ),
      ((p : ZMod q) - 1).val = D.eps * D.u₁ * a ∧
      ((s : ZMod q) - 1).val = D.eps * D.u₁ * b ∧
      ((p' : ZMod q) - 1).val = D.eps * D.u₁ * a' ∧
      ((s' : ZMod q) - 1).val = D.eps * D.u₁ * b' ∧
      ((p : ZMod q) + 1).val = D.eps * D.u₂ * c ∧
      ((s : ZMod q) + 1).val = D.eps * D.u₂ * d ∧
      ((p' : ZMod q) + 1).val = D.eps * D.u₂ * c' ∧
      ((s' : ZMod q) + 1).val = D.eps * D.u₂ * d' ∧
      Nat.Coprime a r₁ ∧ Nat.Coprime b r₁ ∧ Nat.Coprime a' r₁ ∧ Nat.Coprime b' r₁ ∧
      Nat.Coprime c r₂ ∧ Nat.Coprime d r₂ ∧ Nat.Coprime c' r₂ ∧ Nat.Coprime d' r₂ := by
  intro s s' r₁ r₂
  have heps_pos : 0 < D.eps := by rw [D.heps]; split_ifs <;> omega
  have hgcd_inv_m : ∀ u : (ZMod q)ˣ,
      Nat.gcd ((u⁻¹ : (ZMod q)ˣ) - 1 : ZMod q).val q = Nat.gcd ((u : ZMod q) - 1).val q := by
    intro u
    apply annihilator_eq_imp_gcd_eq
    intro k
    constructor <;> intro hk
    · have h1 : (u : ZMod q) * (k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)) = 0 := by rw [hk, mul_zero]
      have h2 : k * ((u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) - (u : ZMod q)) = 0 := by
        linear_combination h1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h2
      linear_combination -h2
    · have h1 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (k * ((u : ZMod q) - 1)) = 0 := by rw [hk, mul_zero]
      have h2 : k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) - ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) = 0 := by
        linear_combination h1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at h2
      linear_combination -h2
  have hgcd_inv_p : ∀ u : (ZMod q)ˣ,
      Nat.gcd ((u⁻¹ : (ZMod q)ˣ) + 1 : ZMod q).val q = Nat.gcd ((u : ZMod q) + 1).val q := by
    intro u
    apply annihilator_eq_imp_gcd_eq
    intro k
    constructor <;> intro hk
    · have h1 : (u : ZMod q) * (k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)) = 0 := by rw [hk, mul_zero]
      have h2 : k * ((u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) + (u : ZMod q)) = 0 := by
        linear_combination h1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h2
      linear_combination h2
    · have h1 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (k * ((u : ZMod q) + 1)) = 0 := by rw [hk, mul_zero]
      have h2 : k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) + ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) = 0 := by
        linear_combination h1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at h2
      linear_combination h2
  have extract : ∀ (x : ZMod q) (d m : ℕ), 0 < d → q = d * m → Nat.gcd x.val q = d →
      ∃ t : ℕ, x.val = d * t ∧ Nat.Coprime t m := by
    intro x d m hd hqm hgcd
    have hd_x : d ∣ x.val := hgcd ▸ Nat.gcd_dvd_left x.val q
    refine ⟨x.val / d, (Nat.mul_div_cancel' hd_x).symm, ?_⟩
    have h1 : Nat.gcd (d * (x.val / d)) (d * m) = d := by
      rw [Nat.mul_div_cancel' hd_x, ← hqm, hgcd]
    rw [Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hd (by simpa using h1)
  have hq1 : q = (D.eps * D.u₁) * r₁ := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (D.eps * D.u₁) * r₁ := by dsimp [r₁]; ring
  have hq2 : q = (D.eps * D.u₂) * r₂ := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (D.eps * D.u₂) * r₂ := by dsimp [r₂]; ring
  have hd1_pos : 0 < D.eps * D.u₁ := Nat.mul_pos heps_pos D.hu₁_pos
  have hd2_pos : 0 < D.eps * D.u₂ := Nat.mul_pos heps_pos D.hu₂_pos
  obtain ⟨a, ha_eq, ha_cop⟩ := extract _ _ r₁ hd1_pos hq1 D.hd₁
  obtain ⟨b, hb_eq, hb_cop⟩ := extract _ _ r₁ hd1_pos hq1 ((hgcd_inv_m p).trans D.hd₁)
  obtain ⟨a', ha'_eq, ha'_cop⟩ := extract _ _ r₁ hd1_pos hq1 D.hd₁'
  obtain ⟨b', hb'_eq, hb'_cop⟩ := extract _ _ r₁ hd1_pos hq1 ((hgcd_inv_m p').trans D.hd₁')
  obtain ⟨c, hc_eq, hc_cop⟩ := extract _ _ r₂ hd2_pos hq2 D.hd₂
  obtain ⟨d, hd_eq, hd_cop⟩ := extract _ _ r₂ hd2_pos hq2 ((hgcd_inv_p p).trans D.hd₂)
  obtain ⟨c', hc'_eq, hc'_cop⟩ := extract _ _ r₂ hd2_pos hq2 D.hd₂'
  obtain ⟨d', hd'_eq, hd'_cop⟩ := extract _ _ r₂ hd2_pos hq2 ((hgcd_inv_p p').trans D.hd₂')
  exact ⟨a, b, a', b', c, d, c', d', ha_eq, hb_eq, ha'_eq, hb'_eq, hc_eq, hd_eq, hc'_eq, hd'_eq,
    ha_cop, hb_cop, ha'_cop, hb'_cop, hc_cop, hd_cop, hc'_cop, hd'_cop⟩

lemma yamamotoI_eq_cot_reduced {q : ℕ} [NeZero q] (eps u₁ u₂ r : ℕ)
    (heps_pos : 0 < eps) (hu₁_pos : 0 < u₁) (hu₂_pos : 0 < u₂)
    (hq_eq : q = eps * u₁ * u₂ * r) (u : (ZMod q)ˣ)
    {a b c d : ℕ}
    (ha : ((u : ZMod q) - 1).val = eps * u₁ * a)
    (hb : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1).val = eps * u₁ * b)
    (hc : ((u : ZMod q) + 1).val = eps * u₂ * c)
    (hd : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1).val = eps * u₂ * d)
    (k : ℤ) :
    yamamotoI u (k : ZMod q) =
      Real.cot (Real.pi * (k * (a : ℤ) : ℝ) / ((u₂ * r : ℕ) : ℝ)) +
      Real.cot (Real.pi * (k * (b : ℤ) : ℝ) / ((u₂ * r : ℕ) : ℝ)) -
      Real.cot (Real.pi * (k * (c : ℤ) : ℝ) / ((u₁ * r : ℕ) : ℝ)) -
      Real.cot (Real.pi * (k * (d : ℤ) : ℝ) / ((u₁ * r : ℕ) : ℝ)) := by
  have hcot_one : ∀ (x : ZMod q) (f t m : ℕ), 0 < f → q = f * m → x.val = f * t →
      Real.cot (Real.pi * (((k : ZMod q) * x).val : ℝ) / (q : ℝ)) =
      Real.cot (Real.pi * (k * (t : ℤ) : ℝ) / (m : ℝ)) := by
    intro x f t m hf hqm hx
    have hqR : (q : ℝ) = (f : ℝ) * (m : ℝ) := by exact_mod_cast hqm
    have hfR : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    have hm0 : m ≠ 0 := by
      intro hm; rw [hm, mul_zero] at hqm; exact NeZero.ne q hqm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hcast : ((k * (x.val : ℤ) : ℤ) : ZMod q) = ((((k : ZMod q) * x).val : ℤ) : ZMod q) := by
      simp
    have hdvd : (q : ℤ) ∣ ((((k : ZMod q) * x).val : ℤ) - k * (x.val : ℤ)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
    obtain ⟨w, hw⟩ := hdvd
    have hvalR : (((k : ZMod q) * x).val : ℝ) =
        (k : ℝ) * ((f : ℝ) * (t : ℝ)) + (w : ℝ) * (q : ℝ) := by
      have hxZ : (x.val : ℤ) = (f : ℤ) * (t : ℤ) := by exact_mod_cast hx
      have hZ : (((k : ZMod q) * x).val : ℤ) = k * ((f : ℤ) * (t : ℤ)) + w * (q : ℤ) := by
        rw [← hxZ]; linarith
      exact_mod_cast hZ
    have harg : Real.pi * (((k : ZMod q) * x).val : ℝ) / (q : ℝ) =
        Real.pi * (k * (t : ℤ) : ℝ) / (m : ℝ) + (w : ℝ) * Real.pi := by
      rw [hvalR, hqR]
      push_cast
      field_simp [hfR, hmR]
    rw [harg, cot_real_add_int_mul_pi]
  have hq1 : q = (eps * u₁) * (u₂ * r) := calc
    q = eps * u₁ * u₂ * r := hq_eq
    _ = (eps * u₁) * (u₂ * r) := by ring
  have hq2 : q = (eps * u₂) * (u₁ * r) := calc
    q = eps * u₁ * u₂ * r := hq_eq
    _ = (eps * u₂) * (u₁ * r) := by ring
  have hd1_pos : 0 < eps * u₁ := Nat.mul_pos heps_pos hu₁_pos
  have hd2_pos : 0 < eps * u₂ := Nat.mul_pos heps_pos hu₂_pos
  unfold yamamotoI
  rw [hcot_one _ _ a _ hd1_pos hq1 ha,
      hcot_one _ _ b _ hd1_pos hq1 hb,
      hcot_one _ _ c _ hd2_pos hq2 hc,
      hcot_one _ _ d _ hd2_pos hq2 hd]

/-! ### 3. CRT existence of `k` for Yamamoto Case 2 -/

/-- General CRT over a finite set of pairwise coprime positive moduli. -/
private lemma exists_crt_finset {S : Finset ℕ} (M : ℕ → ℕ) (R : ℕ → ℤ)
    (hcop : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → Nat.Coprime (M p) (M p'))
    (hpos : ∀ p ∈ S, 0 < M p) :
    ∃ k : ℤ, ∀ p ∈ S, k ≡ R p [ZMOD (M p : ℤ)] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    have hcop_S : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → Nat.Coprime (M p) (M p') :=
      fun p hp p' hp' hne => hcop p (Finset.mem_insert_of_mem hp) p' (Finset.mem_insert_of_mem hp') hne
    have hpos_S : ∀ p ∈ S, 0 < M p := fun p hp => hpos p (Finset.mem_insert_of_mem hp)
    obtain ⟨kS, hkS⟩ := ih hcop_S hpos_S
    let P := ∏ p ∈ S, M p
    have hcop_aP : Nat.Coprime (M a) P := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact hcop a (Finset.mem_insert_self a S) p (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
    have hMa_pos : 0 < M a := hpos a (Finset.mem_insert_self a S)
    have hP_pos : 0 < P := Finset.prod_pos hpos_S
    -- Convert R a and kS to Nat mod M a and P, then apply Nat.chineseRemainder
    let ra : ℕ := (R a % (M a : ℤ)).toNat
    let rP : ℕ := (kS % (P : ℤ)).toNat
    have hra : (ra : ℤ) ≡ R a [ZMOD (M a : ℤ)] := by
      have hnn : 0 ≤ R a % (M a : ℤ) := Int.emod_nonneg _ (by omega)
      rw [Int.ofNat_toNat, max_eq_left hnn]
      exact Int.mod_modEq (R a) (M a : ℤ)
    have hrP : (rP : ℤ) ≡ kS [ZMOD (P : ℤ)] := by
      have hnn : 0 ≤ kS % (P : ℤ) := Int.emod_nonneg _ (by omega)
      rw [Int.ofNat_toNat, max_eq_left hnn]
      exact Int.mod_modEq kS (P : ℤ)
    let cr := Nat.chineseRemainder hcop_aP ra rP
    refine ⟨(cr.val : ℤ), fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact (Int.natCast_modEq_iff.mpr cr.property.1).trans hra
    · have hdvd : (M p : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem M hpS)
      exact ((Int.natCast_modEq_iff.mpr cr.property.2).trans hrP).of_dvd hdvd |>.trans (hkS p hpS)

/-- Yamamoto Section 4 multiplier `k`:
(a) `k ≡ -1 [ZMOD u₂ * r]`;
(b) `Nat.Coprime k.natAbs (u₁ * r)` (equivalently `(k : ZMod (u₁ * r))` is a unit) and
    `¬ (k ≡ -1 [ZMOD l ^ padicValNat l (u₁ * r)])` for every odd prime `l ∣ u₁`;
(b') if `2 ∣ u₁` and `4 ∣ u₁ * r`, also `¬ (k ≡ -1 [ZMOD 2 ^ padicValNat 2 (u₁ * r)])`. -/
lemma exists_case2_k {u₁ u₂ r : ℕ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hr : 0 < r)
    (hcop : Nat.Coprime u₁ u₂) :
    ∃ k : ℤ,
      k ≡ -1 [ZMOD ((u₂ * r : ℕ) : ℤ)] ∧
      IsUnit (k : ZMod (u₁ * r)) ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u₁ →
        ¬ (k ≡ -1 [ZMOD ((l ^ padicValNat l (u₁ * r) : ℕ) : ℤ)])) ∧
      (2 ∣ u₁ → 4 ∣ u₁ * r →
        ¬ (k ≡ -1 [ZMOD ((2 ^ padicValNat 2 (u₁ * r) : ℕ) : ℤ)])) := by
  let N := u₁ * u₂ * r
  have hN : 0 < N := Nat.mul_pos (Nat.mul_pos hu₁ hu₂) hr
  let S := N.primeFactors
  let M : ℕ → ℕ := fun l => l ^ padicValNat l N
  let R : ℕ → ℤ := fun l =>
    if l ∣ u₁ then
      if l = 2 then
        if 4 ∣ u₁ * r then -1 + (2 ^ (padicValNat 2 (u₁ * r) - 1) : ℕ) else -1
      else
        if padicValNat l (u₁ * r) = 1 then 1 else -1 + (l ^ (padicValNat l (u₁ * r) - 1) : ℕ)
    else -1
  have hcop_M : ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → Nat.Coprime (M l) (M l') := by
    intro l hl l' hl' hne
    have hlp : l.Prime := (Nat.mem_primeFactors.mp hl).1
    have hl'p : l'.Prime := (Nat.mem_primeFactors.mp hl').1
    exact ((Nat.coprime_primes hlp hl'p).mpr hne).pow _ _
  have hpos_M : ∀ l ∈ S, 0 < M l := by
    intro l hl
    have hlp : l.Prime := (Nat.mem_primeFactors.mp hl).1
    exact pow_pos hlp.pos _
  obtain ⟨k, hk⟩ := exists_crt_finset M R hcop_M hpos_M
  -- Helper: padicValNat l N = padicValNat l (u₁ * r) when l ∣ u₁ (since l ∤ u₂)
  have hval_u1 : ∀ l : ℕ, l.Prime → l ∣ u₁ →
      padicValNat l N = padicValNat l (u₁ * r) ∧ padicValNat l (u₂ * r) = padicValNat l r ∧
      padicValNat l (u₂ * r) < padicValNat l (u₁ * r) := by
    intro l hlp hlu1
    have : Fact l.Prime := ⟨hlp⟩
    have hlu2 : ¬ l ∣ u₂ := fun h => hlp.not_dvd_one (hcop ▸ Nat.dvd_gcd hlu1 h)
    have hv2 : padicValNat l u₂ = 0 := padicValNat.eq_zero_of_not_dvd hlu2
    have hv1 : 1 ≤ padicValNat l u₁ := one_le_padicValNat_of_dvd hu₁.ne' hlu1
    have hN_eq : padicValNat l N = padicValNat l (u₁ * r) := by
      dsimp [N]
      rw [show u₁ * u₂ * r = (u₁ * r) * u₂ by ring,
        padicValNat.mul (Nat.mul_pos hu₁ hr).ne' hu₂.ne', hv2, add_zero]
    have hu2r_eq : padicValNat l (u₂ * r) = padicValNat l r := by
      rw [padicValNat.mul hu₂.ne' hr.ne', hv2, zero_add]
    have hlt : padicValNat l (u₂ * r) < padicValNat l (u₁ * r) := by
      rw [hu2r_eq, padicValNat.mul hu₁.ne' hr.ne']; omega
    exact ⟨hN_eq, hu2r_eq, hlt⟩
  -- Helper: prove k ≡ -1 [ZMOD u₂ * r] by checking every prime power dividing u₂ * r
  -- Helper: if every prime power l ^ padicValNat l m divides a, then m ∣ a
  have hdvd_of_prime_pows : ∀ (m a : ℕ), 0 < m →
      (∀ l : ℕ, l.Prime → l ∣ m → l ^ padicValNat l m ∣ a) → m ∣ a := by
    intro m a
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hpp
      by_cases hm1 : m = 1
      · subst hm1; exact one_dvd a
      · obtain ⟨l, hlp, hlm⟩ := Nat.exists_prime_and_dvd hm1
        have : Fact l.Prime := ⟨hlp⟩
        let v := padicValNat l m
        have hv_pos : 1 ≤ v := one_le_padicValNat_of_dvd hm.ne' hlm
        have hlv_dvd : l ^ v ∣ m := pow_padicValNat_dvd
        let m' := m / l ^ v
        have hm_eq : m = l ^ v * m' := (Nat.mul_div_cancel' hlv_dvd).symm
        have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hm_eq; omega
        have hl_ndvd_m' : ¬ l ∣ m' := by
          intro hlm'
          have hpow1 : l ^ (v + 1) ∣ m := by
            rw [hm_eq, pow_succ]
            exact mul_dvd_mul_left (l ^ v) hlm'
          have hle := (padicValNat_dvd_iff_le hm.ne').mp hpow1
          omega
        have hcop_lm' : Nat.Coprime (l ^ v) m' :=
          (hlp.coprime_iff_not_dvd.mpr hl_ndvd_m').pow_left v
        have hlv_a : l ^ v ∣ a := hpp l hlp hlm
        have hm'_lt : m' < m := by
          have h1 : 1 < l ^ v := one_lt_pow₀ hlp.one_lt (by omega)
          calc m' = 1 * m' := (one_mul m').symm
            _ < l ^ v * m' := Nat.mul_lt_mul_of_pos_right h1 hm'_pos
            _ = m := hm_eq.symm
        have hm'_a : m' ∣ a := by
          apply ih m' hm'_lt hm'_pos
          intro p hpp' hpm'
          have hpm : p ∣ m := dvd_trans hpm' (hm_eq ▸ dvd_mul_left m' (l ^ v))
          have hp_ne_l : p ≠ l := fun h => hl_ndvd_m' (h ▸ hpm')
          have : Fact p.Prime := ⟨hpp'⟩
          have hv_eq : padicValNat p m = padicValNat p m' := by
            have hp_ndvd : ¬ p ∣ l ^ v := fun h => hp_ne_l ((Nat.prime_dvd_prime_iff_eq hpp' hlp).mp (hpp'.dvd_of_dvd_pow h))
            rw [hm_eq, padicValNat.mul (pow_pos hlp.pos v).ne' hm'_pos.ne',
              padicValNat.eq_zero_of_not_dvd hp_ndvd, zero_add]
          rw [← hv_eq]
          exact hpp p hpp' hpm
        rw [hm_eq]
        exact hcop_lm'.mul_dvd_of_dvd_of_dvd hlv_a hm'_a
  have hk_u2r : k ≡ -1 [ZMOD ((u₂ * r : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hdvd_nat : u₂ * r ∣ (k - (-1)).natAbs := by
      apply hdvd_of_prime_pows (u₂ * r) (k - (-1)).natAbs (Nat.mul_pos hu₂ hr)
      intro l hlp hl_u2r
      have hl_N : l ∈ S := Nat.mem_primeFactors.mpr ⟨hlp, dvd_trans hl_u2r (by dsimp [N]; exact ⟨u₁, by ring⟩), hN.ne'⟩
      have hkl := hk l hl_N
      have hle_val : padicValNat l (u₂ * r) ≤ padicValNat l N := by
        have : Fact l.Prime := ⟨hlp⟩
        exact (padicValNat_dvd_iff_le hN.ne').mp (dvd_trans pow_padicValNat_dvd (by dsimp [N]; exact ⟨u₁, by ring⟩))
      have hkl_sub : k ≡ R l [ZMOD ((l ^ padicValNat l (u₂ * r) : ℕ) : ℤ)] :=
        hkl.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow l hle_val))
      have hR_neg1 : R l ≡ -1 [ZMOD ((l ^ padicValNat l (u₂ * r) : ℕ) : ℤ)] := by
        dsimp [R]
        split_ifs with h1 h2 h3 h4
        · subst h2
          have ⟨_, _, hlt⟩ := hval_u1 2 hlp h1
          have hle : padicValNat 2 (u₂ * r) ≤ padicValNat 2 (u₁ * r) - 1 := by omega
          have hd : ((2 ^ padicValNat 2 (u₂ * r) : ℕ) : ℤ) ∣ ((2 ^ (padicValNat 2 (u₁ * r) - 1) : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hle)
          rw [Int.modEq_iff_dvd]
          simpa using hd
        · rfl
        · have ⟨_, _, hlt⟩ := hval_u1 l hlp h1
          have h0 : padicValNat l (u₂ * r) = 0 := by omega
          rw [h0, pow_zero]; simp [Int.ModEq]
        · have ⟨_, _, hlt⟩ := hval_u1 l hlp h1
          have hle : padicValNat l (u₂ * r) ≤ padicValNat l (u₁ * r) - 1 := by omega
          have hd : ((l ^ padicValNat l (u₂ * r) : ℕ) : ℤ) ∣ ((l ^ (padicValNat l (u₁ * r) - 1) : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow l hle)
          rw [Int.modEq_iff_dvd]
          simpa using hd
        · rfl
      have hmod := hkl_sub.trans hR_neg1
      rw [Int.modEq_iff_dvd] at hmod
      have : ((l ^ padicValNat l (u₂ * r) : ℕ) : ℤ) ∣ ((-1 - k) : ℤ) := hmod
      exact Int.natCast_dvd.mp (by simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr this)
    have hdivZ : ((u₂ * r : ℕ) : ℤ) ∣ (k - (-1)) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd_nat)
    simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr hdivZ
  have hk_unit : IsUnit (k : ZMod (u₁ * r)) := by
    have : NeZero (u₁ * r) := ⟨(Nat.mul_pos hu₁ hr).ne'⟩
    have hcop_k : Nat.Coprime k.natAbs (u₁ * r) := by
      refine Nat.coprime_of_dvd fun l hlp hlk hl_u1r => ?_
      have hl_N : l ∈ S := Nat.mem_primeFactors.mpr ⟨hlp, dvd_trans hl_u1r (by dsimp [N]; exact ⟨u₂, by ring⟩), hN.ne'⟩
      have : Fact l.Prime := ⟨hlp⟩
      have hvN : 1 ≤ padicValNat l N := one_le_padicValNat_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hl_N)
      have hkl : k ≡ R l [ZMOD (l : ℤ)] :=
        (hk l hl_N).of_dvd (Int.natCast_dvd_natCast.mpr (dvd_pow_self l (by omega)))
      have hl_Rl : (l : ℤ) ∣ R l := by
        have hkZ : (l : ℤ) ∣ k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hlk)
        have hsub : (l : ℤ) ∣ (R l - k) := Int.modEq_iff_dvd.mp hkl
        exact (by simpa using dvd_add hsub hkZ)
      dsimp [R] at hl_Rl
      split_ifs at hl_Rl with h1 h2 h3 h4
      · subst h2
        have hge2 : 2 ≤ padicValNat 2 (u₁ * r) :=
          (padicValNat_dvd_iff_le (Nat.mul_pos hu₁ hr).ne').mp h3
        have h2pow : (2 : ℤ) ∣ ((2 ^ (padicValNat 2 (u₁ * r) - 1) : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (dvd_pow_self 2 (by omega))
        have := dvd_sub hl_Rl h2pow
        simp at this
      · have : (l : ℤ) ∣ 1 := by simpa using dvd_neg.mpr hl_Rl
        exact hlp.not_dvd_one (Int.natCast_dvd_natCast.mp this)
      · exact hlp.not_dvd_one (Int.natCast_dvd_natCast.mp hl_Rl)
      · have hv1r : 1 ≤ padicValNat l (u₁ * r) := one_le_padicValNat_of_dvd (Nat.mul_pos hu₁ hr).ne' hl_u1r
        have hge2 : 2 ≤ padicValNat l (u₁ * r) := by omega
        have hlpow : (l : ℤ) ∣ ((l ^ (padicValNat l (u₁ * r) - 1) : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (dvd_pow_self l (by omega))
        have hl_1 : (l : ℤ) ∣ (-1 : ℤ) := by
          have := dvd_sub hl_Rl hlpow; simpa using this
        exact hlp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mpr hl_1))
      · have : (l : ℤ) ∣ 1 := by simpa using dvd_neg.mpr hl_Rl
        exact hlp.not_dvd_one (Int.natCast_dvd_natCast.mp this)
    have hcop_nat : IsUnit (k.natAbs : ZMod (u₁ * r)) := (ZMod.isUnit_iff_coprime k.natAbs (u₁ * r)).mpr hcop_k
    rcases Int.natAbs_eq k with hkpos | hkneg
    · rw [hkpos]; simpa using hcop_nat
    · have hk' : (k : ZMod (u₁ * r)) = -(k.natAbs : ZMod (u₁ * r)) := by
        have := congrArg (Int.cast : ℤ → ZMod (u₁ * r)) hkneg
        simpa using this
      rw [hk']
      exact hcop_nat.neg
  have hk_odd : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u₁ →
      ¬ (k ≡ -1 [ZMOD ((l ^ padicValNat l (u₁ * r) : ℕ) : ℤ)]) := by
    intro l hlp hl2 hlu1 hbad
    have hl_N : l ∈ S := Nat.mem_primeFactors.mpr ⟨hlp, dvd_trans hlu1 (by dsimp [N]; exact ⟨u₂ * r, by ring⟩), hN.ne'⟩
    have ⟨hN_eq, _, _⟩ := hval_u1 l hlp hlu1
    have hkl : k ≡ R l [ZMOD ((l ^ padicValNat l (u₁ * r) : ℕ) : ℤ)] := by
      simpa [M, hN_eq] using hk l hl_N
    have hR : R l ≡ -1 [ZMOD ((l ^ padicValNat l (u₁ * r) : ℕ) : ℤ)] := hkl.symm.trans hbad
    dsimp [R] at hR
    simp only [hlu1, ↓reduceIte, hl2] at hR
    split_ifs at hR with h1
    · rw [h1, pow_one, Int.modEq_iff_dvd] at hR
      have h2 : (l : ℤ) ∣ 2 := by simpa using dvd_neg.mpr hR
      have h2nat : l ∣ 2 := Int.natCast_dvd_natCast.mp h2
      have hle : l ≤ 2 := Nat.le_of_dvd (by norm_num) h2nat
      have := hlp.two_le; omega
    · rw [Int.modEq_iff_dvd] at hR
      have hd : ((l ^ padicValNat l (u₁ * r) : ℕ) : ℤ) ∣ ((l ^ (padicValNat l (u₁ * r) - 1) : ℕ) : ℤ) := by
        simpa using dvd_neg.mpr hR
      have hd_nat : l ^ padicValNat l (u₁ * r) ∣ l ^ (padicValNat l (u₁ * r) - 1) :=
        Int.natCast_dvd_natCast.mp hd
      have : Fact l.Prime := ⟨hlp⟩
      have hpos_v : 1 ≤ padicValNat l (u₁ * r) :=
        one_le_padicValNat_of_dvd (Nat.mul_pos hu₁ hr).ne' (dvd_mul_of_dvd_left hlu1 r)
      have hle : l ^ padicValNat l (u₁ * r) ≤ l ^ (padicValNat l (u₁ * r) - 1) :=
        Nat.le_of_dvd (pow_pos hlp.pos _) hd_nat
      have hlt : l ^ (padicValNat l (u₁ * r) - 1) < l ^ padicValNat l (u₁ * r) :=
        Nat.pow_lt_pow_right hlp.one_lt (by omega)
      omega
  -- Helper: non-congruence mod 2^f when 2 ∣ u₁ and 4 ∣ u₁ * r
  have hk_two : 2 ∣ u₁ → 4 ∣ u₁ * r →
      ¬ (k ≡ -1 [ZMOD ((2 ^ padicValNat 2 (u₁ * r) : ℕ) : ℤ)]) := by
    intro h2u1 h4 hbad
    have h2_N : 2 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans h2u1 (by dsimp [N]; exact ⟨u₂ * r, by ring⟩), hN.ne'⟩
    have ⟨hN_eq, _, _⟩ := hval_u1 2 Nat.prime_two h2u1
    have hkl : k ≡ R 2 [ZMOD ((2 ^ padicValNat 2 (u₁ * r) : ℕ) : ℤ)] := by
      simpa [M, hN_eq] using hk 2 h2_N
    have hR : R 2 ≡ -1 [ZMOD ((2 ^ padicValNat 2 (u₁ * r) : ℕ) : ℤ)] := hkl.symm.trans hbad
    dsimp [R] at hR
    simp only [h2u1, ↓reduceIte, h4] at hR
    rw [Int.modEq_iff_dvd] at hR
    have hd_nat : 2 ^ padicValNat 2 (u₁ * r) ∣ 2 ^ (padicValNat 2 (u₁ * r) - 1) :=
      Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mpr hR)
    have hpos_v : 1 ≤ padicValNat 2 (u₁ * r) :=
      one_le_padicValNat_of_dvd (Nat.mul_pos hu₁ hr).ne' (dvd_mul_of_dvd_left h2u1 r)
    have hle : 2 ^ padicValNat 2 (u₁ * r) ≤ 2 ^ (padicValNat 2 (u₁ * r) - 1) :=
      Nat.le_of_dvd (pow_pos (by norm_num) _) hd_nat
    have hlt : 2 ^ (padicValNat 2 (u₁ * r) - 1) < 2 ^ padicValNat 2 (u₁ * r) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  exact ⟨k, hk_u2r, hk_unit, hk_odd, hk_two⟩

/-! ### 4. Yamamoto Section 3 (Case 1: `u₁ = u₂ = 1`) -/

theorem yamamoto_case1 {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p')
    (hu₁ : D.u₁ = 1) (hu₂ : D.u₂ = 1) :
    p' = p ∨ p' = -p ∨ p' = p⁻¹ ∨ p' = -p⁻¹ := by
  have heps_pos : 0 < D.eps := by rw [D.heps]; split_ifs <;> omega
  have heps_le : D.eps ≤ 2 := by rw [D.heps]; split_ifs <;> omega
  have hqr : q = D.eps * D.r := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = D.eps * D.r := by rw [hu₁, hu₂]; ring
  have hr3 : 3 ≤ D.r := by
    have := D.hq5; nlinarith
  have : NeZero D.r := ⟨by omega⟩
  -- Also r is odd (if 2 ∣ q then 4 ∤ q because p is odd so 4 ∣ p-1 or 4 ∣ p+1)
  have hr_odd : D.r % 2 = 1 := by
    by_contra hnot
    have h2r : 2 ∣ D.r := by omega
    have h2q : 2 ∣ q := hqr ▸ dvd_mul_of_dvd_right h2r D.eps
    have heps2 : D.eps = 2 := by rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
    have h4q : 4 ∣ q := by rw [hqr, heps2]; obtain ⟨t, ht⟩ := h2r; exact ⟨t, by linarith⟩
    have hp_odd : (p : ZMod q).val % 2 = 1 := by
      have hcop := ZMod.val_coe_unit_coprime p
      by_contra hne
      have h2g : 2 ∣ Nat.gcd (p : ZMod q).val q := Nat.dvd_gcd (by omega) h2q
      rw [hcop] at h2g; omega
    -- Either 4 ∣ (p - 1).val or 4 ∣ (p + 1).val
    have h4pm : 4 ∣ ((p : ZMod q) - 1).val ∨ 4 ∣ ((p : ZMod q) + 1).val := by
      have hmod4 : ((p : ZMod q).val : ℤ) % 4 = 1 ∨ ((p : ZMod q).val : ℤ) % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · left
        have hcast : ((((p : ZMod q).val : ℤ) - 1 : ℤ) : ZMod q) = ((((p : ZMod q) - 1).val : ℤ) : ZMod q) := by simp
        have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
        have h4Z : (4 : ℤ) ∣ (((p : ZMod q) - 1).val : ℤ) := by
          have h4qZ : (4 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr h4q
          have h4r : (4 : ℤ) ∣ (((p : ZMod q).val : ℤ) - 1) := by omega
          have := dvd_add (h4qZ.trans hqd) h4r; simpa using this
        exact Int.natCast_dvd_natCast.mp h4Z
      · right
        have hcast : ((((p : ZMod q).val : ℤ) + 1 : ℤ) : ZMod q) = ((((p : ZMod q) + 1).val : ℤ) : ZMod q) := by simp
        have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
        have h4Z : (4 : ℤ) ∣ (((p : ZMod q) + 1).val : ℤ) := by
          have h4qZ : (4 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr h4q
          have h4r : (4 : ℤ) ∣ (((p : ZMod q).val : ℤ) + 1) := by omega
          have := dvd_add (h4qZ.trans hqd) h4r; simpa using this
        exact Int.natCast_dvd_natCast.mp h4Z
    rcases h4pm with h4m | h4p
    · have : 4 ∣ D.eps * D.u₁ := D.hd₁ ▸ Nat.dvd_gcd h4m h4q
      rw [heps2, hu₁] at this; omega
    · have : 4 ∣ D.eps * D.u₂ := D.hd₂ ▸ Nat.dvd_gcd h4p h4q
      rw [heps2, hu₂] at this; omega
  obtain ⟨a, b, a', b', c, d, c', d', ha, hb, ha', hb', hc, hd, hc', hd',
    hac, hbc, ha'c, hb'c, hcc, hdc, hc'c, hd'c⟩ := yamamoto_quotients D
  simp only [hu₁, hu₂, one_mul, mul_one] at ha hb ha' hb' hc hd hc' hd' hac hbc ha'c hb'c hcc hdc hc'c hd'c
  -- k = 1 satisfies k*(p-1) ≠ 0 and k*(p+1) ≠ 0
  have h1m : (1 : ZMod q) * ((p : ZMod q) - 1) ≠ 0 := by
    intro h0
    have hz : ((p : ZMod q) - 1) = 0 := by simpa using h0
    have hval : ((p : ZMod q) - 1).val = 0 := by rw [hz]; simp
    have hd1 := D.hd₁; rw [hval, Nat.gcd_zero_left, hu₁, mul_one] at hd1
    have := D.hq5; omega
  have h1p : (1 : ZMod q) * ((p : ZMod q) + 1) ≠ 0 := by
    intro h0
    have hz : ((p : ZMod q) + 1) = 0 := by simpa using h0
    have hval : ((p : ZMod q) + 1).val = 0 := by rw [hz]; simp
    have hd2 := D.hd₂; rw [hval, Nat.gcd_zero_left, hu₂, mul_one] at hd2
    have := D.hq5; omega
  have hI1 := D.hI (1 : ZMod q) h1m h1p
  have hI1p := yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p
    (by simpa [hu₁] using ha) (by simpa [hu₁] using hb)
    (by simpa [hu₂] using hc) (by simpa [hu₂] using hd) 1
  have hI1p' := yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p'
    (by simpa [hu₁] using ha') (by simpa [hu₁] using hb')
    (by simpa [hu₂] using hc') (by simpa [hu₂] using hd') 1
  simp only [Int.cast_one, one_mul, hu₁, hu₂] at hI1p hI1p'
  -- Units in (ZMod r)ˣ
  let ua : (ZMod D.r)ˣ := ZMod.unitOfCoprime a hac
  let ub : (ZMod D.r)ˣ := ZMod.unitOfCoprime b hbc
  let uc : (ZMod D.r)ˣ := ZMod.unitOfCoprime c hcc
  let ud : (ZMod D.r)ˣ := ZMod.unitOfCoprime d hdc
  let ua' : (ZMod D.r)ˣ := ZMod.unitOfCoprime a' ha'c
  let ub' : (ZMod D.r)ˣ := ZMod.unitOfCoprime b' hb'c
  let uc' : (ZMod D.r)ˣ := ZMod.unitOfCoprime c' hc'c
  let ud' : (ZMod D.r)ˣ := ZMod.unitOfCoprime d' hd'c
  have hcot_eq : cotZ D.r ua + cotZ D.r ub + cotZ D.r (-uc) + cotZ D.r (-ud) =
      cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-uc') + cotZ D.r (-ud') := by
    have hrew : ∀ (t : ℕ) (ht : Nat.Coprime t D.r),
        Real.cot (Real.pi * (t : ℝ) / (D.r : ℝ)) = cotZ D.r (ZMod.unitOfCoprime t ht) := by
      intro t ht
      have h := cot_div_eq_of_int_modEq (m := D.r) (t : ℤ) (ZMod.unitOfCoprime t ht) (by simp [ZMod.unitOfCoprime])
      simpa using h
    rw [hI1p, hI1p'] at hI1
    simp only [Int.cast_natCast] at hI1
    rw [hrew a hac, hrew b hbc, hrew c hcc, hrew d hdc,
        hrew a' ha'c, hrew b' hb'c, hrew c' hc'c, hrew d' hd'c] at hI1
    rw [cotZ_neg hr3 uc, cotZ_neg hr3 ud, cotZ_neg hr3 uc', cotZ_neg hr3 ud']
    linarith
  -- Helper: scaling a ZMod r equality by eps gives ZMod q equality
  have hscale : ∀ (x y : ℤ), (x : ZMod D.r) = (y : ZMod D.r) →
      ((D.eps : ZMod q) * (x : ZMod q)) = ((D.eps : ZMod q) * (y : ZMod q)) := by
    intro x y hxy
    have hdvd : (D.r : ℤ) ∣ (y - x) := (ZMod.intCast_eq_intCast_iff_dvd_sub x y D.r).mp hxy
    obtain ⟨w, hw⟩ := hdvd
    have hdvd_q : (q : ℤ) ∣ ((D.eps : ℤ) * y - (D.eps : ℤ) * x) := by
      refine ⟨w, ?_⟩
      have hqZ : (q : ℤ) = (D.eps : ℤ) * (D.r : ℤ) := by exact_mod_cast hqr
      rw [hqZ]
      linear_combination (D.eps : ℤ) * hw
    have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub ((D.eps : ℤ) * x) ((D.eps : ℤ) * y) q).mpr hdvd_q
    simpa using hcast
  have hp_sub : ((p : ZMod q) - 1) = (D.eps : ZMod q) * (a : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p : ZMod q) - 1), ha]; push_cast; rfl
  have hs_sub : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (D.eps : ZMod q) * (b : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1), hb]; push_cast; rfl
  have hp_add : ((p : ZMod q) + 1) = (D.eps : ZMod q) * (c : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p : ZMod q) + 1), hc]; push_cast; rfl
  have hs_add : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps : ZMod q) * (d : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1), hd]; push_cast; rfl
  have hp'_sub : ((p' : ZMod q) - 1) = (D.eps : ZMod q) * (a' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p' : ZMod q) - 1), ha']; push_cast; rfl
  have hs'_sub : (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (D.eps : ZMod q) * (b' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) - 1), hb']; push_cast; rfl
  have hp'_add : ((p' : ZMod q) + 1) = (D.eps : ZMod q) * (c' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p' : ZMod q) + 1), hc']; push_cast; rfl
  have hs'_add : (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps : ZMod q) * (d' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1), hd']; push_cast; rfl
  -- Lemma 2: ua ≠ -ua, ua ≠ -ub, ua ≠ uc, ua ≠ ud (Wait: check ua = ud also implies ub = uc!)
  have hnot_neg_a : ua ≠ -ua := unit_ne_neg_self hr3 ua
  have hnot_neg_b : ua ≠ -ub := by
    intro h
    have hmod : ((a : ℤ) : ZMod D.r) = ((- (b : ℤ) : ℤ) : ZMod D.r) := by
      simpa [ua, ub, ZMod.unitOfCoprime] using congrArg Units.val h
    have hq_eq' : ((p : ZMod q) - 1) = -(((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) := by
      rw [hp_sub, hs_sub]
      simpa using hscale a (-b) hmod
    have hsq : ((p : ZMod q) - 1) ^ 2 = 0 := by
      have hmul := congrArg ((p : ZMod q) * ·) hq_eq'
      have hps : (p : ZMod q) * ((p⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h1 : (p : ZMod q) * ((p : ZMod q) - 1) = (p : ZMod q) - 1 := by
        linear_combination hmul - hps
      linear_combination h1
    rw [hp_sub] at hsq
    have hdvd_q : D.eps * D.r ∣ (D.eps * a) ^ 2 := by
      rw [← hqr]
      have : (((D.eps * a) ^ 2 : ℕ) : ZMod q) = 0 := by simpa [pow_two, mul_pow] using hsq
      exact (ZMod.natCast_eq_zero_iff _ q).mp this
    have hdvd_r : D.r ∣ D.eps * a ^ 2 := by
      have : D.eps * D.r ∣ D.eps * (D.eps * a ^ 2) := by
        convert hdvd_q using 1; ring
      exact (Nat.mul_dvd_mul_iff_left heps_pos).mp this
    have hr_eps : D.r ∣ D.eps := (hac.pow_left 2).symm.dvd_of_dvd_mul_right hdvd_r
    have : D.r ≤ D.eps := Nat.le_of_dvd heps_pos hr_eps
    omega
  have hnot_c : ua ≠ uc := by
    intro h
    have hmod : ((a : ℤ) : ZMod D.r) = ((c : ℤ) : ZMod D.r) := by
      simpa [ua, uc, ZMod.unitOfCoprime] using congrArg Units.val h
    have hq_eq' : ((p : ZMod q) - 1) = ((p : ZMod q) + 1) := by
      rw [hp_sub, hp_add]; simpa using hscale a c hmod
    have h20 : (2 : ZMod q) = 0 := by linear_combination -hq_eq'
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
    have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := D.hq5; omega
  -- Apply cot_four_mem_right to u = ua: ua ∈ {-ua, -ub, uc, ud, ua', ub', -uc', -ud'}
  have hhit := cot_four_mem_right hr3 hcot_eq ua (Or.inl rfl)
  -- First handle if ua = ud: then cot(ua) + cot(-ud) = 0 cancels, check ub!
  have hnot_d_and_c : ¬ (ua = ud ∧ ub = uc) := by
    rintro ⟨h1, h2⟩
    have hm1 : ((a : ℤ) : ZMod D.r) = ((d : ℤ) : ZMod D.r) := by
      simpa [ua, ud, ZMod.unitOfCoprime] using congrArg Units.val h1
    have hm2 : ((b : ℤ) : ZMod D.r) = ((c : ℤ) : ZMod D.r) := by
      simpa [ub, uc, ZMod.unitOfCoprime] using congrArg Units.val h2
    have hq1 : ((p : ZMod q) - 1) = (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
      rw [hp_sub, hs_add]; simpa using hscale a d hm1
    have hq2 : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = ((p : ZMod q) + 1) := by
      rw [hs_sub, hp_add]; simpa using hscale b c hm2
    have h40 : (4 : ZMod q) = 0 := by linear_combination -hq1 - hq2
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp (by simpa using h40)
    have : q ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have := D.hq5; omega
  -- Helper: if ANY of {ua, ub, -uc, -ud} matches {ua', ub', -uc', -ud'}, we win!
  have hwin : (ua = ua' ∨ ua = ub' ∨ ua = -uc' ∨ ua = -ud' ∨
      ub = ua' ∨ ub = ub' ∨ ub = -uc' ∨ ub = -ud') →
      p' = p ∨ p' = -p ∨ p' = p⁻¹ ∨ p' = -p⁻¹ := by
    rintro (h | h | h | h | h | h | h | h)
    · left; ext
      have hmod : ((a : ℤ) : ZMod D.r) = ((a' : ℤ) : ZMod D.r) := by
        simpa [ua, ua', ZMod.unitOfCoprime] using congrArg Units.val h
      have hq' : ((p : ZMod q) - 1) = ((p' : ZMod q) - 1) := by
        rw [hp_sub, hp'_sub]; simpa using hscale a a' hmod
      linear_combination -hq'
    · right; right; left; ext
      have hmod : ((a : ℤ) : ZMod D.r) = ((b' : ℤ) : ZMod D.r) := by
        simpa [ua, ub', ZMod.unitOfCoprime] using congrArg Units.val h
      have hq' : ((p : ZMod q) - 1) = (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) := by
        rw [hp_sub, hs'_sub]; simpa using hscale a b' hmod
      have hpeq : p = p'⁻¹ := Units.ext (by linear_combination hq')
      simpa using congrArg (fun u : (ZMod q)ˣ => (u⁻¹ : (ZMod q)ˣ).val) hpeq.symm
    · right; left; ext
      have hmod : ((a : ℤ) : ZMod D.r) = ((-(c' : ℤ) : ℤ) : ZMod D.r) := by
        simpa [ua, uc', ZMod.unitOfCoprime] using congrArg Units.val h
      have hq' : ((p : ZMod q) - 1) = -((p' : ZMod q) + 1) := by
        rw [hp_sub, hp'_add]; simpa using hscale a (-c') hmod
      simpa using (by linear_combination hq' : (p' : ZMod q) = -(p : ZMod q))
    · right; right; right; ext
      have hmod : ((a : ℤ) : ZMod D.r) = ((-(d' : ℤ) : ℤ) : ZMod D.r) := by
        simpa [ua, ud', ZMod.unitOfCoprime] using congrArg Units.val h
      have hq' : ((p : ZMod q) - 1) = -(((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
        rw [hp_sub, hs'_add]; simpa using hscale a (-d') hmod
      have hpeq : p = -p'⁻¹ := Units.ext (by simp; linear_combination hq')
      have hinv : p' = -p⁻¹ := by
        calc p' = (p'⁻¹)⁻¹ := (inv_inv p').symm
          _ = (-p)⁻¹ := by rw [hpeq, neg_neg]
          _ = -p⁻¹ := inv_neg
      exact congrArg Units.val hinv
    · right; right; left; ext
      have hmod : ((b : ℤ) : ZMod D.r) = ((a' : ℤ) : ZMod D.r) := by
        simpa [ub, ua', ZMod.unitOfCoprime] using congrArg Units.val h
      have hq' : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = ((p' : ZMod q) - 1) := by
        rw [hs_sub, hp'_sub]; simpa using hscale b a' hmod
      linear_combination -hq'
    · left; ext
      have hmod : ((b : ℤ) : ZMod D.r) = ((b' : ℤ) : ZMod D.r) := by
        simpa [ub, ub', ZMod.unitOfCoprime] using congrArg Units.val h
      have hq' : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) := by
        rw [hs_sub, hs'_sub]; simpa using hscale b b' hmod
      have hinv : p⁻¹ = p'⁻¹ := Units.ext (by linear_combination hq')
      exact congrArg Units.val (inv_injective hinv.symm)
    · right; right; right; ext
      have hmod : ((b : ℤ) : ZMod D.r) = ((-(c' : ℤ) : ℤ) : ZMod D.r) := by
        simpa [ub, uc', ZMod.unitOfCoprime] using congrArg Units.val h
      have hq' : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -((p' : ZMod q) + 1) := by
        rw [hs_sub, hp'_add]; simpa using hscale b (-c') hmod
      simpa using (by linear_combination hq' : (p' : ZMod q) = -((p⁻¹ : (ZMod q)ˣ) : ZMod q))
    · right; left; ext
      have hmod : ((b : ℤ) : ZMod D.r) = ((-(d' : ℤ) : ℤ) : ZMod D.r) := by
        simpa [ub, ud', ZMod.unitOfCoprime] using congrArg Units.val h
      have hq' : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
        rw [hs_sub, hs'_add]; simpa using hscale b (-d') hmod
      have hinv : p⁻¹ = -p'⁻¹ := Units.ext (by simp; linear_combination hq')
      have hp'eq : p' = -p := by
        calc p' = (p'⁻¹)⁻¹ := (inv_inv p').symm
          _ = (-p⁻¹)⁻¹ := by rw [hinv, neg_neg]
          _ = -p := by rw [inv_neg, inv_inv]
      exact congrArg Units.val hp'eq
  rcases hhit with h | h | h | h | h | h | h | h
  · exact False.elim (hnot_neg_a h)
  · exact False.elim (hnot_neg_b (by rw [h, neg_neg]))
  · exact False.elim (hnot_c (by simpa using h.symm))
  · -- ua = ud: then cot(ua) + cot(-ud) = 0 cancels! Apply cot_four_mem_right to ub!
    have ha_eq_d : ua = ud := by simpa using h.symm
    have hnot_b_c : ub ≠ uc := fun hbc' => hnot_d_and_c ⟨ha_eq_d, hbc'⟩
    have hnot_b_d : ub ≠ ud := by
      intro hbd
      have hmod : ((b : ℤ) : ZMod D.r) = ((d : ℤ) : ZMod D.r) := by
        simpa [ub, ud, ZMod.unitOfCoprime] using congrArg Units.val hbd
      have hq' : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
        rw [hs_sub, hs_add]; simpa using hscale b d hmod
      have h20 : (2 : ZMod q) = 0 := by linear_combination -hq'
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
      have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have := D.hq5; omega
    have hhit_b := cot_four_mem_right hr3 hcot_eq ub (Or.inr (Or.inl rfl))
    rcases hhit_b with hb1 | hb2 | hb3 | hb4 | hb5 | hb6 | hb7 | hb8
    · exact False.elim (hnot_neg_b hb1)
    · exact False.elim (unit_ne_neg_self hr3 ub hb2)
    · exact False.elim (hnot_b_c (by simpa using hb3.symm))
    · exact False.elim (hnot_b_d (by simpa using hb4.symm))
    · exact hwin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb5.symm)))))
    · exact hwin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb6.symm))))))
    · exact hwin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb7.symm)))))))
    · exact hwin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb8.symm)))))))
  · exact hwin (Or.inl h.symm)
  · exact hwin (Or.inr (Or.inl h.symm))
  · exact hwin (Or.inr (Or.inr (Or.inl h.symm)))
  · exact hwin (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))

/-! ### 5. Yamamoto Section 5 (Case 3: `4 ‖ q`, `u₁ = 2`, `u₂ = 1`, `q = 4 r`, `r ≥ 3` odd) -/

private lemma zmod12_unit_sq : ∀ u : (ZMod 12)ˣ, (u : ZMod 12) ^ 2 = 1 := by decide

private lemma case3_hscale4 {q r : ℕ} (hq4r : q = 4 * r) (x y : ℤ)
    (hxy : (x : ZMod r) = (y : ZMod r)) :
    ((4 : ZMod q) * (x : ZMod q)) = ((4 : ZMod q) * (y : ZMod q)) := by
  have hdvd : (r : ℤ) ∣ (y - x) := (ZMod.intCast_eq_intCast_iff_dvd_sub x y r).mp hxy
  obtain ⟨w, hw⟩ := hdvd
  have hdvd_q : (q : ℤ) ∣ (4 * y - 4 * x) := by
    refine ⟨w, ?_⟩
    have hqZ : (q : ℤ) = 4 * (r : ℤ) := by exact_mod_cast hq4r
    rw [hqZ]
    linear_combination 4 * hw
  simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (4 * x) (4 * y) q).mpr hdvd_q

private lemma case3_hscale4_nat {q r : ℕ} (hq4r : q = 4 * r) (x y : ℕ)
    (hxy : (x : ZMod r) = (y : ZMod r)) :
    ((4 : ZMod q) * (x : ZMod q)) = ((4 : ZMod q) * (y : ZMod q)) := by
  simpa using case3_hscale4 hq4r x y (by simpa using hxy)

private lemma case3_hscale4_neg_nat {q r : ℕ} (hq4r : q = 4 * r) (x y : ℕ)
    (hxy : (x : ZMod r) = -(y : ZMod r)) :
    ((4 : ZMod q) * (x : ZMod q)) = -((4 : ZMod q) * (y : ZMod q)) := by
  simpa using case3_hscale4 hq4r x (-y) (by simpa using hxy)

private lemma case3_hpow2_ne_zero {q r : ℕ} (hq4r : q = 4 * r) (hr3 : 3 ≤ r) (hr_odd : r % 2 = 1)
    (k : ℕ) : ((2 ^ k : ℕ) : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : 4 * r ∣ 2 ^ k := by rw [← hq4r]; exact (ZMod.natCast_eq_zero_iff _ q).mp h0
  have hr_dvd : r ∣ 2 ^ k := dvd_trans (dvd_mul_left r 4) hdvd
  have hcop_2k : Nat.Coprime r (2 ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right k
  have hr1 : r ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl r) hr_dvd
    rwa [hcop_2k] at this
  have := Nat.le_of_dvd (by norm_num) hr1; omega

private lemma case3_hcaseA {q r : ℕ} (hq4r : q = 4 * r)
    (u v : (ZMod q)ˣ) (xu xv zu zv : ℕ)
    (hu : ((u : ZMod q) - 1) = (4 : ZMod q) * (xu : ZMod q))
    (hv : ((v : ZMod q) - 1) = (4 : ZMod q) * (xv : ZMod q))
    (hcu : ((u : ZMod q) + 1) = (2 : ZMod q) * (zu : ZMod q))
    (hcv : ((v : ZMod q) + 1) = (2 : ZMod q) * (zv : ZMod q))
    (h1 : (xu : ZMod r) = (zu : ZMod r)) (h2 : (xv : ZMod r) = (zv : ZMod r)) : u = v := by
  ext
  have hu1 : ((u : ZMod q) - 1) = (2 : ZMod q) * ((u : ZMod q) + 1) := by
    linear_combination hu - 2 * hcu + case3_hscale4_nat hq4r xu zu h1
  have hv1 : ((v : ZMod q) - 1) = (2 : ZMod q) * ((v : ZMod q) + 1) := by
    linear_combination hv - 2 * hcv + case3_hscale4_nat hq4r xv zv h2
  linear_combination hv1 - hu1

private lemma case3_hcaseB {q r : ℕ} (hq4r : q = 4 * r) (hr3 : 3 ≤ r) (hr_odd : r % 2 = 1)
    (u v : (ZMod q)ˣ) (xu yu zu wu xv yv zv wv : ℕ)
    (hxu : ((u : ZMod q) - 1) = (4 : ZMod q) * (xu : ZMod q))
    (hyu : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (yu : ZMod q))
    (hzu : ((u : ZMod q) + 1) = (2 : ZMod q) * (zu : ZMod q))
    (hwu : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (wu : ZMod q))
    (_hxv : ((v : ZMod q) - 1) = (4 : ZMod q) * (xv : ZMod q))
    (hyv : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (yv : ZMod q))
    (hzv : ((v : ZMod q) + 1) = (2 : ZMod q) * (zv : ZMod q))
    (_hwv : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (wv : ZMod q))
    (h1 : (xu : ZMod r) = (wu : ZMod r))
    (h2 : (yu : ZMod r) = -(zv : ZMod r))
    (h3 : (yv : ZMod r) = -(zu : ZMod r)) : False := by
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hvinv : (v : ZMod q) * ((v⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hq1 : ((u : ZMod q) - 1) = (2 : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
    linear_combination hxu - 2 * hwu + case3_hscale4_nat hq4r xu wu h1
  have hq2 : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(2 : ZMod q) * ((v : ZMod q) + 1) := by
    linear_combination hyu + 2 * hzv + case3_hscale4_neg_nat hq4r yu zv h2
  have hq3 : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(2 : ZMod q) * ((u : ZMod q) + 1) := by
    linear_combination hyv + 2 * hzu + case3_hscale4_neg_nat hq4r yv zu h3
  have hm2 : 2 * (u : ZMod q) * (v : ZMod q) + 1 = -(u : ZMod q) := by
    have hm := congrArg ((u : ZMod q) * ·) hq2
    linear_combination hm - huinv
  have hm3 : 2 * (u : ZMod q) * (v : ZMod q) + 1 = -(v : ZMod q) := by
    have hm := congrArg ((v : ZMod q) * ·) hq3
    linear_combination hm - hvinv
  have huv : (u : ZMod q) = (v : ZMod q) := by linear_combination hm2 - hm3
  have h52 : 2 * (u : ZMod q) ^ 2 + (u : ZMod q) + 1 = 0 := by
    linear_combination hm2 + 2 * (u : ZMod q) * huv
  have h53 : (u : ZMod q) ^ 2 - 3 * (u : ZMod q) - 2 = 0 := by
    have hm := congrArg ((u : ZMod q) * ·) hq1
    linear_combination hm + 2 * huinv
  have h7u : 7 * (u : ZMod q) + 5 = 0 := by linear_combination h52 - 2 * h53
  have h32 : ((2 ^ 5 : ℕ) : ZMod q) = 0 := by
    have : (32 : ZMod q) = 0 := by
      linear_combination 49 * h53 - (7 * (u : ZMod q) - 26) * h7u
    simpa using this
  exact case3_hpow2_ne_zero hq4r hr3 hr_odd 5 h32

private lemma case3_hcaseC {q r : ℕ} (hq4r : q = 4 * r) (hr3 : 3 ≤ r) (hr_odd : r % 2 = 1)
    (u v : (ZMod q)ˣ) (xu yu zu wu xv yv zv wv : ℕ)
    (hxu : ((u : ZMod q) - 1) = (4 : ZMod q) * (xu : ZMod q))
    (hyu : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (yu : ZMod q))
    (hzu : ((u : ZMod q) + 1) = (2 : ZMod q) * (zu : ZMod q))
    (hwu : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (wu : ZMod q))
    (hxv : ((v : ZMod q) - 1) = (4 : ZMod q) * (xv : ZMod q))
    (hyv : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (yv : ZMod q))
    (hzv : ((v : ZMod q) + 1) = (2 : ZMod q) * (zv : ZMod q))
    (hwv : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (wv : ZMod q))
    (h1 : (xu : ZMod r) = (zu : ZMod r))
    (h2 : (xv : ZMod r) = (wv : ZMod r))
    (h3 : (yu : ZMod r) = -(zv : ZMod r))
    (h4 : (yv : ZMod r) = -(wu : ZMod r)) : False := by
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hq1 : ((u : ZMod q) - 1) = (2 : ZMod q) * ((u : ZMod q) + 1) := by
    linear_combination hxu - 2 * hzu + case3_hscale4_nat hq4r xu zu h1
  have hq2 : ((v : ZMod q) - 1) = (2 : ZMod q) * (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
    linear_combination hxv - 2 * hwv + case3_hscale4_nat hq4r xv wv h2
  have hq3 : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(2 : ZMod q) * ((v : ZMod q) + 1) := by
    linear_combination hyu + 2 * hzv + case3_hscale4_neg_nat hq4r yu zv h3
  have hq4 : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(2 : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
    linear_combination hyv + 2 * hwu + case3_hscale4_neg_nat hq4r yv wu h4
  have hu3 : (u : ZMod q) + 3 = 0 := by linear_combination -hq1
  have h7s : 7 * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 3 = 0 := by
    linear_combination 2 * hq2 - hq3 + 4 * hq4
  have h3u7 : 3 * (u : ZMod q) - 7 = 0 := by
    have hm := congrArg ((u : ZMod q) * ·) h7s
    linear_combination -hm + 7 * huinv
  have h16 : ((2 ^ 4 : ℕ) : ZMod q) = 0 := by
    have : (16 : ZMod q) = 0 := by linear_combination 3 * hu3 - h3u7
    simpa using this
  exact case3_hpow2_ne_zero hq4r hr3 hr_odd 4 h16

private lemma case3_hcaseD {q r : ℕ} (hq4r : q = 4 * r) (hr3 : 3 ≤ r) (hr_odd : r % 2 = 1)
    (u v : (ZMod q)ˣ) (xu yu zu wu xv yv zv wv : ℕ)
    (hxu : ((u : ZMod q) - 1) = (4 : ZMod q) * (xu : ZMod q))
    (hyu : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (yu : ZMod q))
    (hzu : ((u : ZMod q) + 1) = (2 : ZMod q) * (zu : ZMod q))
    (hwu : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (wu : ZMod q))
    (hxv : ((v : ZMod q) - 1) = (4 : ZMod q) * (xv : ZMod q))
    (hyv : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (yv : ZMod q))
    (hzv : ((v : ZMod q) + 1) = (2 : ZMod q) * (zv : ZMod q))
    (hwv : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (wv : ZMod q))
    (h1 : (xu : ZMod r) = -(zv : ZMod r))
    (h2 : (yu : ZMod r) = -(wv : ZMod r))
    (h3 : (xv : ZMod r) = -(zu : ZMod r))
    (h4 : (yv : ZMod r) = -(wu : ZMod r)) : False := by
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hq1 : ((u : ZMod q) - 1) = -(2 : ZMod q) * ((v : ZMod q) + 1) := by
    linear_combination hxu + 2 * hzv + case3_hscale4_neg_nat hq4r xu zv h1
  have hq2 : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(2 : ZMod q) * (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
    linear_combination hyu + 2 * hwv + case3_hscale4_neg_nat hq4r yu wv h2
  have hq3 : ((v : ZMod q) - 1) = -(2 : ZMod q) * ((u : ZMod q) + 1) := by
    linear_combination hxv + 2 * hzu + case3_hscale4_neg_nat hq4r xv zu h3
  have hq4 : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(2 : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
    linear_combination hyv + 2 * hwu + case3_hscale4_neg_nat hq4r yv wu h4
  have h3u : 3 * (u : ZMod q) + 1 = 0 := by linear_combination 2 * hq3 - hq1
  have h3s : 3 * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1 = 0 := by linear_combination 2 * hq4 - hq2
  have h8 : ((2 ^ 3 : ℕ) : ZMod q) = 0 := by
    have : (8 : ZMod q) = 0 := by
      linear_combination -9 * huinv + 3 * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * h3u - h3s
    simpa using this
  exact case3_hpow2_ne_zero hq4r hr3 hr_odd 3 h8

private lemma case3_hcaseE {q r : ℕ} (hq4r : q = 4 * r) (hr3 : 3 ≤ r) (hr_odd : r % 2 = 1)
    (u v : (ZMod q)ˣ) (xu yu zu wu xv yv zv wv : ℕ)
    (hxu : ((u : ZMod q) - 1) = (4 : ZMod q) * (xu : ZMod q))
    (_hyu : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (yu : ZMod q))
    (hzu : ((u : ZMod q) + 1) = (2 : ZMod q) * (zu : ZMod q))
    (hwu : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (wu : ZMod q))
    (hxv : ((v : ZMod q) - 1) = (4 : ZMod q) * (xv : ZMod q))
    (hyv : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (yv : ZMod q))
    (hzv : ((v : ZMod q) + 1) = (2 : ZMod q) * (zv : ZMod q))
    (_hwv : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (wv : ZMod q))
    (h1 : (xu : ZMod r) = -(zv : ZMod r))
    (h2 : (xv : ZMod r) = -(wu : ZMod r))
    (h3 : (yv : ZMod r) = -(zu : ZMod r)) : False := by
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hvinv : (v : ZMod q) * ((v⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hq1 : ((u : ZMod q) - 1) = -(2 : ZMod q) * ((v : ZMod q) + 1) := by
    linear_combination hxu + 2 * hzv + case3_hscale4_neg_nat hq4r xu zv h1
  have hq2 : ((v : ZMod q) - 1) = -(2 : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
    linear_combination hxv + 2 * hwu + case3_hscale4_neg_nat hq4r xv wu h2
  have hq3 : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(2 : ZMod q) * ((u : ZMod q) + 1) := by
    linear_combination hyv + 2 * hzu + case3_hscale4_neg_nat hq4r yv zu h3
  have hm2 : (u : ZMod q) * (v : ZMod q) + 2 + (u : ZMod q) = 0 := by
    have hm := congrArg ((u : ZMod q) * ·) hq2
    linear_combination hm - 2 * huinv
  have hm3 : 2 * (u : ZMod q) * (v : ZMod q) + 1 + (v : ZMod q) = 0 := by
    have hm := congrArg ((v : ZMod q) * ·) hq3
    linear_combination hm - hvinv
  have h54 : 2 * (u : ZMod q) - (v : ZMod q) + 3 = 0 := by linear_combination 2 * hm2 - hm3
  have h55 : (u : ZMod q) + 2 * (v : ZMod q) + 1 = 0 := by linear_combination hq1
  have h5u : 5 * (u : ZMod q) + 7 = 0 := by linear_combination 2 * h54 + h55
  have h5v : 5 * (v : ZMod q) - 1 = 0 := by linear_combination 2 * h55 - h54
  have h8 : ((2 ^ 3 : ℕ) : ZMod q) = 0 := by
    have : (8 : ZMod q) = 0 := by
      linear_combination 25 * hm2 - (5 * (v : ZMod q) + 5) * h5u + 7 * h5v
    simpa using this
  exact case3_hpow2_ne_zero hq4r hr3 hr_odd 3 h8

theorem yamamoto_case3 {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p')
    (hu₁ : D.u₁ = 2) (hu₂ : D.u₂ = 1) (hr_odd : D.r % 2 = 1) :
    p' = p ∨ p' = -p ∨ p' = p⁻¹ ∨ p' = -p⁻¹ := by
  have h2q : 2 ∣ q := ⟨D.eps * D.u₂ * D.r, by
    calc q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
      _ = 2 * (D.eps * D.u₂ * D.r) := by rw [hu₁]; ring⟩
  have heps2 : D.eps = 2 := by rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
  have hq4r : q = 4 * D.r := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = 4 * D.r := by simp [heps2, hu₁, hu₂]
  have hr3 : 3 ≤ D.r := by have := D.hq5; omega
  have : NeZero D.r := ⟨by omega⟩
  have hcop4r : Nat.Coprime 4 D.r := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
  obtain ⟨a, b, a', b', c, d, c', d', ha, hb, ha', hb', hc, hd, hc', hd',
    hac, hbc, ha'c, hb'c, hcc, hdc, hc'c, hd'c⟩ := yamamoto_quotients D
  simp only [heps2, hu₁, hu₂, one_mul, mul_one] at ha hb ha' hb' hc hd hc' hd' hac hbc ha'c hb'c hcc hdc hc'c hd'c
  have hc_odd : c % 2 = 1 :=
    Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 D.r) hcc))
  have hd_odd : d % 2 = 1 :=
    Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 D.r) hdc))
  have hc'_odd : c' % 2 = 1 :=
    Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 D.r) hc'c))
  have hd'_odd : d' % 2 = 1 :=
    Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 D.r) hd'c))
  have hcc_r : Nat.Coprime c D.r := Nat.Coprime.coprime_dvd_right (dvd_mul_left D.r 2) hcc
  have hdc_r : Nat.Coprime d D.r := Nat.Coprime.coprime_dvd_right (dvd_mul_left D.r 2) hdc
  have hc'c_r : Nat.Coprime c' D.r := Nat.Coprime.coprime_dvd_right (dvd_mul_left D.r 2) hc'c
  have hd'c_r : Nat.Coprime d' D.r := Nat.Coprime.coprime_dvd_right (dvd_mul_left D.r 2) hd'c
  have hnot_zero : ∀ k : ℤ, ¬ (D.r ∣ k.natAbs) → ¬ (2 * D.r ∣ k.natAbs) →
      (k : ZMod q) * ((p : ZMod q) - 1) ≠ 0 ∧ (k : ZMod q) * ((p : ZMod q) + 1) ≠ 0 := by
    intro k hkr hk2r
    constructor <;> intro h0
    · have hcast : ((k * (((p : ZMod q) - 1).val : ℤ) : ℤ) : ZMod q) = 0 := by simpa using h0
      have hdvd : (q : ℤ) ∣ k * (4 * (a : ℤ)) := by
        have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
        have haZ : (((p : ZMod q) - 1).val : ℤ) = 4 * (a : ℤ) := by exact_mod_cast ha
        rwa [haZ] at h1
      have hr_dvd : D.r ∣ k.natAbs * a := by
        have hnat : 4 * D.r ∣ 4 * (k.natAbs * a) := by
          have h1 : (4 * D.r : ℕ) ∣ (k * (4 * (a : ℤ))).natAbs := by
            rw [← hq4r]; exact Int.natCast_dvd.mp hdvd
          have h2 : (k * (4 * (a : ℤ))).natAbs = 4 * (k.natAbs * a) := by
            rw [Int.natAbs_mul, Int.natAbs_mul]; norm_num; ring
          rwa [h2] at h1
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp hnat
      exact hkr (hac.symm.dvd_of_dvd_mul_right hr_dvd)
    · have hcast : ((k * (((p : ZMod q) + 1).val : ℤ) : ℤ) : ZMod q) = 0 := by simpa using h0
      have hdvd : (q : ℤ) ∣ k * (2 * (c : ℤ)) := by
        have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
        have hcZ : (((p : ZMod q) + 1).val : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hc
        rwa [hcZ] at h1
      have h2r_dvd : 2 * D.r ∣ k.natAbs * c := by
        have hnat : 2 * (2 * D.r) ∣ 2 * (k.natAbs * c) := by
          have h1 : (4 * D.r : ℕ) ∣ (k * (2 * (c : ℤ))).natAbs := by
            rw [← hq4r]; exact Int.natCast_dvd.mp hdvd
          have h2 : (k * (2 * (c : ℤ))).natAbs = 2 * (k.natAbs * c) := by
            rw [Int.natAbs_mul, Int.natAbs_mul]; norm_num; ring
          rw [h2] at h1
          simpa [show (4 : ℕ) * D.r = 2 * (2 * D.r) by ring] using h1
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hnat
      exact hk2r (hcc.symm.dvd_of_dvd_mul_right h2r_dvd)
  have h1_ok := hnot_zero 1 (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
    (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
  have hr1_ok := hnot_zero ((D.r + 1 : ℕ) : ℤ)
    (by
      intro h
      rw [Int.natAbs_natCast] at h
      have h1 : D.r ∣ 1 := (Nat.dvd_add_right (dvd_refl D.r)).mp h
      have := Nat.le_of_dvd (by norm_num) h1; omega)
    (by
      intro h
      rw [Int.natAbs_natCast] at h
      have h1 : D.r ∣ D.r + 1 := dvd_trans (dvd_mul_left D.r 2) h
      have h2 : D.r ∣ 1 := (Nat.dvd_add_right (dvd_refl D.r)).mp h1
      have := Nat.le_of_dvd (by norm_num) h2; omega)
  have hI1 := D.hI ((1 : ℤ) : ZMod q) h1_ok.1 h1_ok.2
  have hIr1 := D.hI (((D.r + 1 : ℕ) : ℤ) : ZMod q) hr1_ok.1 hr1_ok.2
  have hdup_cot : ∀ (t : ℕ), t % 2 = 1 → Nat.Coprime t D.r →
      Real.cot (Real.pi * (t : ℝ) / ((2 * D.r : ℕ) : ℝ)) +
      Real.cot (Real.pi * (((D.r + 1 : ℕ) : ℤ) * (t : ℤ) : ℝ) / ((2 * D.r : ℕ) : ℝ)) =
      2 * Real.cot (Real.pi * (t : ℝ) / (D.r : ℝ)) := by
    intro t ht_odd ht_cop
    have hrR : (D.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set half := t / 2
    have hshift : Real.pi * (((D.r + 1 : ℕ) : ℤ) * (t : ℤ) : ℝ) / ((2 * D.r : ℕ) : ℝ) =
        (Real.pi * (t : ℝ) / ((2 * D.r : ℕ) : ℝ) + Real.pi / 2) + (half : ℤ) * Real.pi := by
      have ht2 : (t : ℝ) = 2 * (half : ℝ) + 1 := by exact_mod_cast (by omega : t = 2 * half + 1)
      push_cast
      rw [ht2]
      field_simp [hrR]
      ring
    rw [hshift, cot_real_add_int_mul_pi]
    have hsin : Real.sin (Real.pi * (t : ℝ) / ((2 * D.r : ℕ) : ℝ)) ≠ 0 := by
      rw [Real.sin_ne_zero_iff]
      intro k hk
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1 : (t : ℝ) = (k : ℝ) * (2 * (D.r : ℝ)) := by
        push_cast at hk
        apply mul_left_cancel₀ hpi
        field_simp [hrR] at hk ⊢
        linarith
      have hZ : (t : ℤ) = k * (2 * (D.r : ℤ)) := by exact_mod_cast h1
      have h2Z : (2 : ℤ) ∣ (t : ℤ) := ⟨k * (D.r : ℤ), by linear_combination hZ⟩
      have : 2 ∣ t := Int.natCast_dvd_natCast.mp h2Z
      omega
    have hcos : Real.cos (Real.pi * (t : ℝ) / ((2 * D.r : ℕ) : ℝ)) ≠ 0 := by
      intro h0
      rw [Real.cos_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1 : (t : ℝ) = (2 * (k : ℝ) + 1) * (D.r : ℝ) := by
        push_cast at hk
        apply mul_left_cancel₀ hpi
        field_simp [hrR] at hk ⊢
        linarith
      have hZ : (t : ℤ) = (2 * k + 1) * (D.r : ℤ) := by exact_mod_cast h1
      have hdvd : D.r ∣ t := Int.natCast_dvd_natCast.mp ⟨2 * k + 1, by linarith⟩
      have h1' : D.r ∣ Nat.gcd t D.r := Nat.dvd_gcd hdvd (dvd_refl D.r)
      rw [ht_cop] at h1'
      have := Nat.le_of_dvd (by norm_num) h1'; omega
    have hdup := cot_duplication (Real.pi * (t : ℝ) / ((2 * D.r : ℕ) : ℝ)) hsin hcos
    have h2arg : 2 * (Real.pi * (t : ℝ) / ((2 * D.r : ℕ) : ℝ)) = Real.pi * (t : ℝ) / (D.r : ℝ) := by
      push_cast; field_simp [hrR]
    rwa [h2arg] at hdup
  have hshift_r : ∀ (t : ℕ),
      Real.cot (Real.pi * (((D.r + 1 : ℕ) : ℤ) * (t : ℤ) : ℝ) / (D.r : ℝ)) =
      Real.cot (Real.pi * (t : ℝ) / (D.r : ℝ)) := by
    intro t
    have hrR : (D.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : Real.pi * (((D.r + 1 : ℕ) : ℤ) * (t : ℤ) : ℝ) / (D.r : ℝ) =
        Real.pi * (t : ℝ) / (D.r : ℝ) + (t : ℤ) * Real.pi := by
      push_cast; field_simp [hrR]; ring
    rw [harg, cot_real_add_int_mul_pi]
  have hsum_I := congrArg₂ (· + ·) hI1 hIr1
  have heps_pos : 0 < D.eps := by omega
  rw [yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p
        (by simpa [heps2, hu₁] using ha) (by simpa [heps2, hu₁] using hb)
        (by simpa [heps2, hu₂] using hc) (by simpa [heps2, hu₂] using hd) 1,
      yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p
        (by simpa [heps2, hu₁] using ha) (by simpa [heps2, hu₁] using hb)
        (by simpa [heps2, hu₂] using hc) (by simpa [heps2, hu₂] using hd) (D.r + 1 : ℕ),
      yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p'
        (by simpa [heps2, hu₁] using ha') (by simpa [heps2, hu₁] using hb')
        (by simpa [heps2, hu₂] using hc') (by simpa [heps2, hu₂] using hd') 1,
      yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p'
        (by simpa [heps2, hu₁] using ha') (by simpa [heps2, hu₁] using hb')
        (by simpa [heps2, hu₂] using hc') (by simpa [heps2, hu₂] using hd') (D.r + 1 : ℕ)] at hsum_I
  simp only [hu₁, hu₂, one_mul, Int.cast_one, Int.cast_natCast] at hsum_I
  -- Rewrite into 4-vs-4 cotangent equality on (ZMod r)ˣ
  let ua : (ZMod D.r)ˣ := ZMod.unitOfCoprime a hac
  let ub : (ZMod D.r)ˣ := ZMod.unitOfCoprime b hbc
  let uc : (ZMod D.r)ˣ := ZMod.unitOfCoprime c hcc_r
  let ud : (ZMod D.r)ˣ := ZMod.unitOfCoprime d hdc_r
  let ua' : (ZMod D.r)ˣ := ZMod.unitOfCoprime a' ha'c
  let ub' : (ZMod D.r)ˣ := ZMod.unitOfCoprime b' hb'c
  let uc' : (ZMod D.r)ˣ := ZMod.unitOfCoprime c' hc'c_r
  let ud' : (ZMod D.r)ˣ := ZMod.unitOfCoprime d' hd'c_r
  have hcot_eq : cotZ D.r ua + cotZ D.r ub + cotZ D.r (-uc) + cotZ D.r (-ud) =
      cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-uc') + cotZ D.r (-ud') := by
    have hrew : ∀ (t : ℕ) (ht : Nat.Coprime t D.r),
        Real.cot (Real.pi * (t : ℝ) / (D.r : ℝ)) = cotZ D.r (ZMod.unitOfCoprime t ht) := by
      intro t ht
      have := cot_div_eq_of_int_modEq (m := D.r) (t : ℤ) (ZMod.unitOfCoprime t ht) (by simp [ZMod.unitOfCoprime])
      simpa using this
    have hc_d := hdup_cot c hc_odd hcc_r
    have hd_d := hdup_cot d hd_odd hdc_r
    have hc'_d := hdup_cot c' hc'_odd hc'c_r
    have hd'_d := hdup_cot d' hd'_odd hd'c_r
    have ha_s := hshift_r a; have hb_s := hshift_r b
    have ha'_s := hshift_r a'; have hb'_s := hshift_r b'
    simp only [Int.cast_natCast] at ha_s hb_s ha'_s hb'_s hc_d hd_d hc'_d hd'_d
    rw [ha_s, hb_s, ha'_s, hb'_s] at hsum_I
    have h2eq : 2 * (Real.cot (Real.pi * (a : ℝ) / (D.r : ℝ)) +
        Real.cot (Real.pi * (b : ℝ) / (D.r : ℝ)) -
        Real.cot (Real.pi * (c : ℝ) / (D.r : ℝ)) -
        Real.cot (Real.pi * (d : ℝ) / (D.r : ℝ))) =
        2 * (Real.cot (Real.pi * (a' : ℝ) / (D.r : ℝ)) +
        Real.cot (Real.pi * (b' : ℝ) / (D.r : ℝ)) -
        Real.cot (Real.pi * (c' : ℝ) / (D.r : ℝ)) -
        Real.cot (Real.pi * (d' : ℝ) / (D.r : ℝ))) := by
      linear_combination hsum_I + hc_d + hd_d - hc'_d - hd'_d
    rw [hrew a hac, hrew b hbc, hrew c hcc_r, hrew d hdc_r,
        hrew a' ha'c, hrew b' hb'c, hrew c' hc'c_r, hrew d' hd'c_r] at h2eq
    rw [cotZ_neg hr3 uc, cotZ_neg hr3 ud, cotZ_neg hr3 uc', cotZ_neg hr3 ud']
    linarith
  -- Congruences in ZMod q (= ZMod (4 * r)):
  -- p - 1 = 4a, s - 1 = 4b, p + 1 = 2c, s + 1 = 2d (so 4x ≡ 4y mod q iff x ≡ y mod r!)
  have hp_sub : ((p : ZMod q) - 1) = (4 : ZMod q) * (a : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p : ZMod q) - 1), ha]; push_cast; ring
  have hs_sub : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (b : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1), hb]; push_cast; ring
  have hp_add : ((p : ZMod q) + 1) = (2 : ZMod q) * (c : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p : ZMod q) + 1), hc]; push_cast; ring
  have hs_add : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (d : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1), hd]; push_cast; ring
  have hp'_sub : ((p' : ZMod q) - 1) = (4 : ZMod q) * (a' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p' : ZMod q) - 1), ha']; push_cast; ring
  have hs'_sub : (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (b' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) - 1), hb']; push_cast; ring
  have hp'_add : ((p' : ZMod q) + 1) = (2 : ZMod q) * (c' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p' : ZMod q) + 1), hc']; push_cast; ring
  have hs'_add : (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (d' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1), hd']; push_cast; ring
  have hscale4 : ∀ (x y : ℤ), (x : ZMod D.r) = (y : ZMod D.r) →
      ((4 : ZMod q) * (x : ZMod q)) = ((4 : ZMod q) * (y : ZMod q)) := by
    intro x y hxy
    have hdvd : (D.r : ℤ) ∣ (y - x) := (ZMod.intCast_eq_intCast_iff_dvd_sub x y D.r).mp hxy
    obtain ⟨w, hw⟩ := hdvd
    have hdvd_q : (q : ℤ) ∣ (4 * y - 4 * x) := by
      refine ⟨w, ?_⟩
      have hqZ : (q : ℤ) = 4 * (D.r : ℤ) := by exact_mod_cast hq4r
      rw [hqZ]
      linear_combination 4 * hw
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (4 * x) (4 * y) q).mpr hdvd_q
  have hscale4_nat : ∀ (x y : ℕ), (x : ZMod D.r) = (y : ZMod D.r) →
      ((4 : ZMod q) * (x : ZMod q)) = ((4 : ZMod q) * (y : ZMod q)) := by
    intro x y hxy; simpa using hscale4 x y (by simpa using hxy)
  have hscale4_neg_nat : ∀ (x y : ℕ), (x : ZMod D.r) = -(y : ZMod D.r) →
      ((4 : ZMod q) * (x : ZMod q)) = -((4 : ZMod q) * (y : ZMod q)) := by
    intro x y hxy; simpa using hscale4 x (-y) (by simpa using hxy)
  -- Also x ≡ y mod q if 4 ∣ (x - y) and r ∣ (x - y)!
  have hcrt_q : ∀ (x y : ZMod q), (4 : ZMod q) * (x - y) = 0 →
      (∃ t : ZMod q, x - y = (4 : ZMod q) * t) → x = y := by
    intro x y h4m ⟨t, ht⟩
    have h4x : (4 : ZMod q) * ((4 : ZMod q) * t) = 0 := by rw [← ht]; exact h4m
    have h16 : ((16 * t.val : ℕ) : ZMod q) = 0 := by
      have : (16 : ZMod q) * t = 0 := by linear_combination h4x
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using this
    have hdvd_q : 4 * D.r ∣ 16 * t.val := by
      rw [← hq4r]; exact (ZMod.natCast_eq_zero_iff _ q).mp h16
    have hr_dvd : D.r ∣ 4 * t.val := by
      have : 4 * D.r ∣ 4 * (4 * t.val) := by convert hdvd_q using 1; ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp this
    have hr_t : D.r ∣ t.val := hcop4r.symm.dvd_of_dvd_mul_left hr_dvd
    obtain ⟨w, hw⟩ := hr_t
    have hxy0 : x - y = 0 := by
      rw [ht, ← ZMod.natCast_zmod_val t, hw]
      have hmul_q : 4 * (D.r * w) = q * w := by
        rw [← mul_assoc]
        exact congrArg (· * w) hq4r.symm
      have : ((4 * (D.r * w) : ℕ) : ZMod q) = ((q * w : ℕ) : ZMod q) := by rw [hmul_q]
      simpa [Nat.cast_mul] using this
    exact sub_eq_zero.mp hxy0
  -- Helper: no nonzero multiple of 2^k can equal 0 in ZMod q when r ≥ 3 is odd!
  have hpow2_ne_zero : ∀ k : ℕ, ((2 ^ k : ℕ) : ZMod q) ≠ 0 := by
    intro k h0
    have hdvd : 4 * D.r ∣ 2 ^ k := by rw [← hq4r]; exact (ZMod.natCast_eq_zero_iff _ q).mp h0
    have hr_dvd : D.r ∣ 2 ^ k := dvd_trans (dvd_mul_left D.r 4) hdvd
    have hcop_2k : Nat.Coprime D.r (2 ^ k) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right k
    have hr1 : D.r ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl D.r) hr_dvd
      rwa [hcop_2k] at this
    have := Nat.le_of_dvd (by norm_num) hr1; omega
  -- Helper: any unit match among {ua, ub} = {ua', ub'} or {uc, ud} = {uc', ud'} gives p' ∈ {p, s}
  have hmatch_ac : ∀ (u v : (ZMod q)ˣ) (xu xv : ℕ),
      ((u : ZMod q) - 1) = (4 : ZMod q) * (xu : ZMod q) →
      ((v : ZMod q) - 1) = (4 : ZMod q) * (xv : ZMod q) →
      (xu : ZMod D.r) = (xv : ZMod D.r) → u = v := by
    intro u v xu xv hu hv hmod
    ext
    have h4 := hscale4_nat xu xv hmod
    linear_combination hu - hv + h4
  have hmatch_cd : ∀ (u v : (ZMod q)ˣ) (xu xv yu yv : ℕ),
      ((u : ZMod q) - 1) = (4 : ZMod q) * (xu : ZMod q) →
      ((v : ZMod q) - 1) = (4 : ZMod q) * (xv : ZMod q) →
      ((u : ZMod q) + 1) = (2 : ZMod q) * (yu : ZMod q) →
      ((v : ZMod q) + 1) = (2 : ZMod q) * (yv : ZMod q) →
      (yu : ZMod D.r) = (yv : ZMod D.r) → u = v := by
    intro u v xu xv yu yv hu hv hcu hcv hmod
    ext
    apply hcrt_q (u : ZMod q) (v : ZMod q)
    · have h4 := hscale4_nat yu yv hmod
      linear_combination 4 * hcu - 4 * hcv + 2 * h4
    · exact ⟨(xu : ZMod q) - (xv : ZMod q), by linear_combination hu - hv⟩
  -- Helper: Lemma 4(1), (2), (3) for any unit u with u-1 = 4x, u⁻¹-1 = 4y, u+1 = 2z, u⁻¹+1 = 2w
  have hlem4 : ∀ (u : (ZMod q)ˣ) (x y z w : ℕ),
      ((u : ZMod q) - 1) = (4 : ZMod q) * (x : ZMod q) →
      (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (y : ZMod q) →
      ((u : ZMod q) + 1) = (2 : ZMod q) * (z : ZMod q) →
      (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (w : ZMod q) →
      Nat.Coprime x D.r → Nat.Coprime z D.r →
      (x : ZMod D.r) ≠ -(y : ZMod D.r) ∧
      (z : ZMod D.r) ≠ -(w : ZMod D.r) ∧
      ¬ ((x : ZMod D.r) = (z : ZMod D.r) ∧ (y : ZMod D.r) = (w : ZMod D.r)) ∧
      ¬ ((x : ZMod D.r) = (w : ZMod D.r) ∧ (y : ZMod D.r) = (z : ZMod D.r)) := by
    intro u x y z w hx hy hz hw hx_cop hz_cop
    have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hxy
      have h4 := hscale4_neg_nat x y hxy
      have hsub : ((u : ZMod q) - 1) = -(((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) := by
        linear_combination hx + hy + h4
      have hsq : ((u : ZMod q) - 1) ^ 2 = 0 := by
        have hm := congrArg ((u : ZMod q) * ·) hsub
        linear_combination hm - huinv
      rw [hx] at hsq
      have hcast : (((16 * x ^ 2 : ℕ) : ZMod q)) = 0 := by
        have : (16 : ZMod q) * (x : ZMod q) ^ 2 = 0 := by linear_combination hsq
        simpa [Nat.cast_mul, Nat.cast_pow] using this
      have hdvd : 4 * D.r ∣ 16 * x ^ 2 := by
        rw [← hq4r]; exact (ZMod.natCast_eq_zero_iff _ q).mp hcast
      have hr_dvd : D.r ∣ 4 * x ^ 2 := by
        have : 4 * D.r ∣ 4 * (4 * x ^ 2) := by convert hdvd using 1; ring
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp this
      have hr_x : D.r ∣ x ^ 2 := hcop4r.symm.dvd_of_dvd_mul_left hr_dvd
      have hr_1 : D.r ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl D.r) hr_x
        rwa [(hx_cop.pow_left 2).symm] at this
      have := Nat.le_of_dvd (by norm_num) hr_1; omega
    · intro hzw
      have h4 := hscale4_neg_nat z w hzw
      have h2eq : (2 : ZMod q) * ((u : ZMod q) + 1) = -(2 : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
        linear_combination 2 * hz + 2 * hw + h4
      have hsq : (2 : ZMod q) * ((u : ZMod q) + 1) ^ 2 = 0 := by
        have hm := congrArg ((u : ZMod q) * ·) h2eq
        linear_combination hm - 2 * huinv
      rw [hz] at hsq
      have hcast : (((8 * z ^ 2 : ℕ) : ZMod q)) = 0 := by
        have : (8 : ZMod q) * (z : ZMod q) ^ 2 = 0 := by linear_combination hsq
        simpa [Nat.cast_mul, Nat.cast_pow] using this
      have hdvd : 4 * D.r ∣ 8 * z ^ 2 := by
        rw [← hq4r]; exact (ZMod.natCast_eq_zero_iff _ q).mp hcast
      have hr_dvd : D.r ∣ 2 * z ^ 2 := by
        have : 4 * D.r ∣ 4 * (2 * z ^ 2) := by convert hdvd using 1; ring
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp this
      have hcop2r : Nat.Coprime 2 D.r := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hr_z : D.r ∣ z ^ 2 := hcop2r.symm.dvd_of_dvd_mul_left hr_dvd
      have hr_1 : D.r ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl D.r) hr_z
        rwa [(hz_cop.pow_left 2).symm] at this
      have := Nat.le_of_dvd (by norm_num) hr_1; omega
    · rintro ⟨hxz, hyw⟩
      have h1 : ((u : ZMod q) - 1) = (2 : ZMod q) * ((u : ZMod q) + 1) := by
        linear_combination hx - 2 * hz + hscale4_nat x z hxz
      have h2 : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (2 : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
        linear_combination hy - 2 * hw + hscale4_nat y w hyw
      have hu3 : (u : ZMod q) = -3 := by linear_combination -h1
      have hiu3 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = -3 := by linear_combination -h2
      have h8 : ((2 ^ 3 : ℕ) : ZMod q) = 0 := by
        have : (8 : ZMod q) = 0 := by
          linear_combination huinv - ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * hu3 + 3 * hiu3
        simpa using this
      exact hpow2_ne_zero 3 h8
    · rintro ⟨hxw, hyz⟩
      have h1 : ((u : ZMod q) - 1) = (2 : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
        linear_combination hx - 2 * hw + hscale4_nat x w hxw
      have h2 : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (2 : ZMod q) * ((u : ZMod q) + 1) := by
        linear_combination hy - 2 * hz + hscale4_nat y z hyz
      have heq1 : (u : ZMod q) ^ 2 - 3 * (u : ZMod q) - 2 = 0 := by
        have hm := congrArg ((u : ZMod q) * ·) h1
        linear_combination hm + 2 * huinv
      have heq2 : 2 * (u : ZMod q) ^ 2 + 3 * (u : ZMod q) - 1 = 0 := by
        have hm := congrArg ((u : ZMod q) * ·) h2
        linear_combination -hm + huinv
      have h3sq : (3 : ZMod q) * ((u : ZMod q) - 1) * ((u : ZMod q) + 1) = 0 := by
        linear_combination heq1 + heq2
      rw [hx, hz] at h3sq
      have hcast : (((24 * (x * z) : ℕ) : ZMod q)) = 0 := by
        have : (24 : ZMod q) * ((x : ZMod q) * (z : ZMod q)) = 0 := by linear_combination h3sq
        simpa [Nat.cast_mul] using this
      have hdvd : 4 * D.r ∣ 24 * (x * z) := by
        rw [← hq4r]; exact (ZMod.natCast_eq_zero_iff _ q).mp hcast
      have hr_dvd : D.r ∣ 6 * (x * z) := by
        have : 4 * D.r ∣ 4 * (6 * (x * z)) := by convert hdvd using 1; ring
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp this
      have hcop_xz : Nat.Coprime (x * z) D.r := hx_cop.mul_left hz_cop
      have hr6 : D.r ∣ 6 := hcop_xz.symm.dvd_of_dvd_mul_right hr_dvd
      have hr3_dvd : D.r ∣ 3 := by
        have hcop2r : Nat.Coprime 2 D.r := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        exact hcop2r.symm.dvd_of_dvd_mul_left (by convert hr6 using 1)
      have hr3_eq : D.r = 3 := by
        have := Nat.le_of_dvd (by norm_num) hr3_dvd; omega
      have hq12 : q = 12 := by omega
      have h3_dvd_q : 3 ∣ q := by omega
      have hu_sq1 : (u : ZMod q) ^ 2 = 1 := by
        subst hq12; exact zmod12_unit_sq u
      have h3u : (3 : ZMod q) * (u : ZMod q) + 1 = 0 := by linear_combination -heq1 + hu_sq1
      have hcast3 : (((3 * (u : ZMod q).val + 1 : ℕ) : ZMod q)) = 0 := by
        simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using h3u
      have hdvd3 : 3 ∣ 3 * (u : ZMod q).val + 1 :=
        dvd_trans h3_dvd_q ((ZMod.natCast_eq_zero_iff _ q).mp hcast3)
      omega
  have hL4p := hlem4 p a b c d hp_sub hs_sub hp_add hs_add hac hcc_r
  have hL4p' := hlem4 p' a' b' c' d' hp'_sub hs'_sub hp'_add hs'_add ha'c hc'c_r
  have ueq : ∀ {x y : ℕ} {hx : Nat.Coprime x D.r} {hy : Nat.Coprime y D.r},
      ZMod.unitOfCoprime x hx = ZMod.unitOfCoprime y hy → (x : ZMod D.r) = (y : ZMod D.r) := by
    intro x y hx hy h; simpa [ZMod.unitOfCoprime] using congrArg Units.val h
  have uneg : ∀ {x y : ℕ} {hx : Nat.Coprime x D.r} {hy : Nat.Coprime y D.r},
      ZMod.unitOfCoprime x hx = -ZMod.unitOfCoprime y hy → (x : ZMod D.r) = -(y : ZMod D.r) := by
    intro x y hx hy h; simpa [ZMod.unitOfCoprime] using congrArg Units.val h
  -- Helper: if any of {ua, ub} hits {ua', ub'} or {uc, ud} hits {uc', ud'}, we win!
  by_cases hhit_easy : ua = ua' ∨ ua = ub' ∨ ub = ua' ∨ ub = ub' ∨
      uc = uc' ∨ uc = ud' ∨ ud = uc' ∨ ud = ud'
  · rcases hhit_easy with h | h | h | h | h | h | h | h
    · left; exact (hmatch_ac p p' a a' hp_sub hp'_sub (ueq h)).symm
    · right; right; left
      have h1 := hmatch_ac p p'⁻¹ a b' hp_sub hs'_sub (ueq h)
      simpa using congrArg Inv.inv h1.symm
    · right; right; left
      exact (hmatch_ac p⁻¹ p' b a' hs_sub hp'_sub (ueq h)).symm
    · left
      exact inv_injective (hmatch_ac p⁻¹ p'⁻¹ b b' hs_sub hs'_sub (ueq h)).symm
    · left
      exact (hmatch_cd p p' a a' c c' hp_sub hp'_sub hp_add hp'_add (ueq h)).symm
    · right; right; left
      have h1 := hmatch_cd p p'⁻¹ a b' c d' hp_sub hs'_sub hp_add hs'_add (ueq h)
      simpa using congrArg Inv.inv h1.symm
    · right; right; left
      exact (hmatch_cd p⁻¹ p' b a' d c' hs_sub hp'_sub hs_add hp'_add (ueq h)).symm
    · left
      exact inv_injective (hmatch_cd p⁻¹ p'⁻¹ b b' d d' hs_sub hs'_sub hs_add hs'_add (ueq h)).symm
  -- Now none of {ua, ub} equals {ua', ub'} and none of {uc, ud} equals {uc', ud'}.
  have hcaseA := case3_hcaseA hq4r
  have hcaseB := case3_hcaseB hq4r hr3 hr_odd
  have hcaseC := case3_hcaseC hq4r hr3 hr_odd
  have hcaseD := case3_hcaseD hq4r hr3 hr_odd
  have hcaseE := case3_hcaseE hq4r hr3 hr_odd
  -- Extract the exact matching cases from `cotangent_four_eq_four`!
  push Not at hhit_easy
  rcases hhit_easy with ⟨hnaa, hnab, hnba, hnbb, hncc, hncd, hndc, hndd⟩
  have hne_ab : ua ≠ -ub := fun h => hL4p.1 (uneg h)
  have hne_cd : uc ≠ -ud := fun h => hL4p.2.1 (uneg h)
  have hne_ab' : ua' ≠ -ub' := fun h => hL4p'.1 (uneg h)
  have hne_cd' : uc' ≠ -ud' := fun h => hL4p'.2.1 (uneg h)
  have hnot_acbd : ¬ (ua = uc ∧ ub = ud) := fun ⟨h1, h2⟩ => hL4p.2.2.1 ⟨ueq h1, ueq h2⟩
  have hnot_adbc : ¬ (ua = ud ∧ ub = uc) := fun ⟨h1, h2⟩ => hL4p.2.2.2 ⟨ueq h1, ueq h2⟩
  have hnot_acbd' : ¬ (ua' = uc' ∧ ub' = ud') := fun ⟨h1, h2⟩ => hL4p'.2.2.1 ⟨ueq h1, ueq h2⟩
  have hnot_adbc' : ¬ (ua' = ud' ∧ ub' = uc') := fun ⟨h1, h2⟩ => hL4p'.2.2.2 ⟨ueq h1, ueq h2⟩
  have htwo_eq := fun x₁ x₂ y₁ y₂ h1 h2 h3 => cotZ_two_eq_two hr3 (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) h1 h2 h3
  have h13_match := fun x y₁ y₂ z h1 h2 h3 => cotZ_one_eq_three hr3 (x := x) (y₁ := y₁) (y₂ := y₂) (z := z) h1 h2 h3
  -- Now classify ua using cot_four_mem_right!
  have hhit_a := cot_four_mem_right hr3 hcot_eq ua (Or.inl rfl)
  -- Rules out ua = -ua, -ub, ua', ub'
  have hua_cases : ua = uc ∨ ua = ud ∨ ua = -uc' ∨ ua = -ud' := by
    rcases hhit_a with h | h | h | h | h | h | h | h
    · exact False.elim (unit_ne_neg_self hr3 ua h)
    · exact False.elim (hne_ab (by rw [h, neg_neg]))
    · exact Or.inl (by simpa using h.symm)
    · exact Or.inr (Or.inl (by simpa using h.symm))
    · exact False.elim (hnaa h.symm)
    · exact False.elim (hnab h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  -- Also classify ub using cot_four_mem_right
  have hhit_b := cot_four_mem_right hr3 hcot_eq ub (Or.inr (Or.inl rfl))
  have hub_cases : ub = uc ∨ ub = ud ∨ ub = -uc' ∨ ub = -ud' := by
    rcases hhit_b with h | h | h | h | h | h | h | h
    · exact False.elim (hne_ab h)
    · exact False.elim (unit_ne_neg_self hr3 ub h)
    · exact Or.inl (by simpa using h.symm)
    · exact Or.inr (Or.inl (by simpa using h.symm))
    · exact False.elim (hnba h.symm)
    · exact False.elim (hnbb h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  have hua_ne_ub : ua ≠ ub := by
    intro hba
    have hp_eq_s : p = p⁻¹ := hmatch_ac p p⁻¹ a b hp_sub hs_sub (ueq hba)
    have hsq : (p : ZMod q) ^ 2 = 1 := by
      have hmul : (p : ZMod q) * (p : ZMod q) = (p : ZMod q) * ((p⁻¹ : (ZMod q)ˣ) : ZMod q) :=
        congrArg (fun u : (ZMod q)ˣ => (p : ZMod q) * (u : ZMod q)) hp_eq_s
      rw [show (p : ZMod q) * ((p⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 from by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]] at hmul
      rw [sq]; exact hmul
    have hprod0 : ((p : ZMod q) - 1) * ((p : ZMod q) + 1) = 0 := by linear_combination hsq
    rw [hp_sub, hp_add] at hprod0
    have h8ac : ((8 * (a * c) : ℕ) : ZMod q) = 0 := by
      have : (8 : ZMod q) * ((a : ZMod q) * (c : ZMod q)) = 0 := by linear_combination hprod0
      simpa [Nat.cast_mul] using this
    have hdvd : 4 * D.r ∣ 8 * (a * c) := by
      rw [← hq4r]; exact (ZMod.natCast_eq_zero_iff _ q).mp h8ac
    have hr2 : D.r ∣ 2 * (a * c) := by
      have : 4 * D.r ∣ 4 * (2 * (a * c)) := by convert hdvd using 1; ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp this
    have hr2' : D.r ∣ 2 := (hac.mul_left hcc_r).symm.dvd_of_dvd_mul_right hr2
    have := Nat.le_of_dvd (by norm_num) hr2'; omega
  have hp_sub_inv : (((p⁻¹⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (a : ZMod q) := by
    rw [inv_inv]; exact hp_sub
  have hp_add_inv : (((p⁻¹⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (c : ZMod q) := by
    rw [inv_inv]; exact hp_add
  have hp'_sub_inv : (((p'⁻¹⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (4 : ZMod q) * (a' : ZMod q) := by
    rw [inv_inv]; exact hp'_sub
  have hp'_add_inv : (((p'⁻¹⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (2 : ZMod q) * (c' : ZMod q) := by
    rw [inv_inv]; exact hp'_add
  rcases hua_cases with hac_eq | had_eq | ha_nc' | ha_nd'
  · -- Subcase 1: ua = uc (so cot ua + cot (-uc) = 0 cancels!)
    have hrem : cotZ D.r ub + cotZ D.r (-ud) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-uc') + cotZ D.r (-ud') := by
      rw [hac_eq, cotZ_neg hr3 uc] at hcot_eq; linarith
    have hub_ne_ud : ub ≠ ud := fun h => hnot_acbd ⟨hac_eq, h⟩
    have hub_ne_uc : ub ≠ uc := fun h => hua_ne_ub (hac_eq.trans h.symm)
    rcases hub_cases with hbc' | hbd' | hb_nc' | hb_nd'
    · exact False.elim (hub_ne_uc hbc')
    · exact False.elim (hub_ne_ud hbd')
    · have h13 : cotZ D.r (-ud) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-ud') := by
        rw [hb_nc'] at hrem; linarith
      have hnd_nd' : (-ud) ≠ -ud' := fun h => hndd (neg_injective h)
      rcases h13_match (-ud) ua' ub' ud' h13 hne_ab' hnd_nd' with ⟨ha'd', hb'nd⟩ | ⟨hb'd', ha'nd⟩
      · exact False.elim (hcaseC p p' a b c d a' b' c' d'
          hp_sub hs_sub hp_add hs_add hp'_sub hs'_sub hp'_add hs'_add
          (ueq hac_eq) (ueq ha'd') (uneg hb_nc') (uneg hb'nd.symm))
      · right; right; left
        have h1 := hcaseA p p'⁻¹ a b' c d' hp_sub hs'_sub hp_add hs'_add (ueq hac_eq) (ueq hb'd')
        simpa using congrArg Inv.inv h1.symm
    · have h13 : cotZ D.r (-ud) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-uc') := by
        rw [hb_nd'] at hrem; linarith
      have hnd_nc' : (-ud) ≠ -uc' := fun h => hndc (neg_injective h)
      rcases h13_match (-ud) ua' ub' uc' h13 hne_ab' hnd_nc' with ⟨ha'c', hb'nd⟩ | ⟨hb'c', ha'nd⟩
      · left
        exact (hcaseA p p' a a' c c' hp_sub hp'_sub hp_add hp'_add (ueq hac_eq) (ueq ha'c')).symm
      · exact False.elim (hcaseC p p'⁻¹ a b c d b' a' d' c'
          hp_sub hs_sub hp_add hs_add hs'_sub hp'_sub_inv hs'_add hp'_add_inv
          (ueq hac_eq) (ueq hb'c') (uneg hb_nd') (uneg ha'nd.symm))
  · -- Subcase 2: ua = ud (so cot ua + cot (-ud) = 0 cancels!)
    have hrem : cotZ D.r ub + cotZ D.r (-uc) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-uc') + cotZ D.r (-ud') := by
      rw [had_eq, cotZ_neg hr3 ud] at hcot_eq; linarith
    have hub_ne_uc : ub ≠ uc := fun h => hnot_adbc ⟨had_eq, h⟩
    have hub_ne_ud : ub ≠ ud := fun h => hua_ne_ub (had_eq.trans h.symm)
    rcases hub_cases with hbc' | hbd' | hb_nc' | hb_nd'
    · exact False.elim (hub_ne_uc hbc')
    · exact False.elim (hub_ne_ud hbd')
    · have h13 : cotZ D.r (-uc) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-ud') := by
        rw [hb_nc'] at hrem; linarith
      have hnc_nd' : (-uc) ≠ -ud' := fun h => hncd (neg_injective h)
      rcases h13_match (-uc) ua' ub' ud' h13 hne_ab' hnc_nd' with ⟨ha'd', hb'nc⟩ | ⟨hb'd', ha'nc⟩
      · exact False.elim (hcaseB p p' a b c d a' b' c' d'
          hp_sub hs_sub hp_add hs_add hp'_sub hs'_sub hp'_add hs'_add
          (ueq had_eq) (uneg hb_nc') (uneg hb'nc.symm))
      · exact False.elim (hcaseC p'⁻¹ p b' a' d' c' a b c d
          hs'_sub hp'_sub_inv hs'_add hp'_add_inv hp_sub hs_sub hp_add hs_add
          (ueq hb'd') (ueq had_eq) (uneg ha'nc.symm) (uneg hb_nc'))
    · have h13 : cotZ D.r (-uc) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-uc') := by
        rw [hb_nd'] at hrem; linarith
      have hnc_nc' : (-uc) ≠ -uc' := fun h => hncc (neg_injective h)
      rcases h13_match (-uc) ua' ub' uc' h13 hne_ab' hnc_nc' with ⟨ha'c', hb'nc⟩ | ⟨hb'c', ha'nc⟩
      · exact False.elim (hcaseC p' p a' b' c' d' a b c d
          hp'_sub hs'_sub hp'_add hs'_add hp_sub hs_sub hp_add hs_add
          (ueq ha'c') (ueq had_eq) (uneg hb'nc.symm) (uneg hb_nd'))
      · exact False.elim (hcaseB p p'⁻¹ a b c d b' a' d' c'
          hp_sub hs_sub hp_add hs_add hs'_sub hp'_sub_inv hs'_add hp'_add_inv
          (ueq had_eq) (uneg hb_nd') (uneg ha'nc.symm))
  · -- Subcase 3: ua = -uc'
    rcases hub_cases with hbc' | hbd' | hb_nc' | hb_nd'
    · have hrem : cotZ D.r (-ud) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-ud') := by
        rw [ha_nc', hbc', cotZ_neg hr3 uc] at hcot_eq; linarith
      have hnd_nd' : (-ud) ≠ -ud' := fun h => hndd (neg_injective h)
      rcases h13_match (-ud) ua' ub' ud' hrem hne_ab' hnd_nd' with ⟨ha'd', hb'nd⟩ | ⟨hb'd', ha'nd⟩
      · exact False.elim (hcaseB p⁻¹ p' b a d c a' b' c' d'
          hs_sub hp_sub_inv hs_add hp_add_inv hp'_sub hs'_sub hp'_add hs'_add
          (ueq hbc') (uneg ha_nc') (uneg hb'nd.symm))
      · exact False.elim (hcaseC p'⁻¹ p⁻¹ b' a' d' c' b a d c
          hs'_sub hp'_sub_inv hs'_add hp'_add_inv hs_sub hp_sub_inv hs_add hp_add_inv
          (ueq hb'd') (ueq hbc') (uneg ha'nd.symm) (uneg ha_nc'))
    · have hrem : cotZ D.r (-uc) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-ud') := by
        rw [ha_nc', hbd', cotZ_neg hr3 ud] at hcot_eq; linarith
      have hnc_nd' : (-uc) ≠ -ud' := fun h => hncd (neg_injective h)
      rcases h13_match (-uc) ua' ub' ud' hrem hne_ab' hnc_nd' with ⟨ha'd', hb'nc⟩ | ⟨hb'd', ha'nc⟩
      · exact False.elim (hcaseC p⁻¹ p' b a d c a' b' c' d'
          hs_sub hp_sub_inv hs_add hp_add_inv hp'_sub hs'_sub hp'_add hs'_add
          (ueq hbd') (ueq ha'd') (uneg ha_nc') (uneg hb'nc.symm))
      · left
        have h1 := hcaseA p⁻¹ p'⁻¹ b b' d d' hs_sub hs'_sub hs_add hs'_add (ueq hbd') (ueq hb'd')
        exact inv_injective h1.symm
    · exact False.elim (hua_ne_ub (ha_nc'.trans hb_nc'.symm))
    · have h22 : cotZ D.r (-uc) + cotZ D.r (-ud) = cotZ D.r ua' + cotZ D.r ub' := by
        rw [ha_nc', hb_nd'] at hcot_eq; linarith
      have hncd_neg : (-uc) ≠ -(-ud) := fun h => hne_cd (neg_eq_iff_eq_neg.mp (by rwa [neg_neg] at h))
      rcases htwo_eq (-uc) (-ud) ua' ub' h22 hncd_neg hne_ab' with ⟨ha'nc, hb'nd⟩ | ⟨hb'nc, ha'nd⟩
      · exact False.elim (hcaseD p p' a b c d a' b' c' d'
          hp_sub hs_sub hp_add hs_add hp'_sub hs'_sub hp'_add hs'_add
          (uneg ha_nc') (uneg hb_nd') (uneg ha'nc.symm) (uneg hb'nd.symm))
      · exact False.elim (hcaseE p p' a b c d a' b' c' d'
          hp_sub hs_sub hp_add hs_add hp'_sub hs'_sub hp'_add hs'_add
          (uneg ha_nc') (uneg ha'nd.symm) (uneg hb'nc.symm))
  · -- Subcase 4: ua = -ud'
    rcases hub_cases with hbc' | hbd' | hb_nc' | hb_nd'
    · have hrem : cotZ D.r (-ud) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-uc') := by
        rw [ha_nd', hbc', cotZ_neg hr3 uc] at hcot_eq; linarith
      have hnd_nc' : (-ud) ≠ -uc' := fun h => hndc (neg_injective h)
      rcases h13_match (-ud) ua' ub' uc' hrem hne_ab' hnd_nc' with ⟨ha'c', hb'nd⟩ | ⟨hb'c', ha'nd⟩
      · exact False.elim (hcaseC p' p⁻¹ a' b' c' d' b a d c
          hp'_sub hs'_sub hp'_add hs'_add hs_sub hp_sub_inv hs_add hp_add_inv
          (ueq ha'c') (ueq hbc') (uneg hb'nd.symm) (uneg ha_nd'))
      · exact False.elim (hcaseB p⁻¹ p'⁻¹ b a d c b' a' d' c'
          hs_sub hp_sub_inv hs_add hp_add_inv hs'_sub hp'_sub_inv hs'_add hp'_add_inv
          (ueq hbc') (uneg ha_nd') (uneg ha'nd.symm))
    · have hrem : cotZ D.r (-uc) = cotZ D.r ua' + cotZ D.r ub' + cotZ D.r (-uc') := by
        rw [ha_nd', hbd', cotZ_neg hr3 ud] at hcot_eq; linarith
      have hnc_nc' : (-uc) ≠ -uc' := fun h => hncc (neg_injective h)
      rcases h13_match (-uc) ua' ub' uc' hrem hne_ab' hnc_nc' with ⟨ha'c', hb'nc⟩ | ⟨hb'c', ha'nc⟩
      · right; right; left
        exact (hcaseA p⁻¹ p' b a' d c' hs_sub hp'_sub hs_add hp'_add (ueq hbd') (ueq ha'c')).symm
      · exact False.elim (hcaseC p⁻¹ p'⁻¹ b a d c b' a' d' c'
          hs_sub hp_sub_inv hs_add hp_add_inv hs'_sub hp'_sub_inv hs'_add hp'_add_inv
          (ueq hbd') (ueq hb'c') (uneg ha_nd') (uneg ha'nc.symm))
    · have h22 : cotZ D.r (-uc) + cotZ D.r (-ud) = cotZ D.r ua' + cotZ D.r ub' := by
        rw [ha_nd', hb_nc'] at hcot_eq; linarith
      have hncd_neg : (-uc) ≠ -(-ud) := fun h => hne_cd (neg_eq_iff_eq_neg.mp (by rwa [neg_neg] at h))
      rcases htwo_eq (-uc) (-ud) ua' ub' h22 hncd_neg hne_ab' with ⟨ha'nc, hb'nd⟩ | ⟨hb'nc, ha'nd⟩
      · exact False.elim (hcaseE p p'⁻¹ a b c d b' a' d' c'
          hp_sub hs_sub hp_add hs_add hs'_sub hp'_sub_inv hs'_add hp'_add_inv
          (uneg ha_nd') (uneg hb'nd.symm) (uneg ha'nc.symm))
      · exact False.elim (hcaseD p p'⁻¹ a b c d b' a' d' c'
          hp_sub hs_sub hp_add hs_add hs'_sub hp'_sub_inv hs'_add hp'_add_inv
          (uneg ha_nd') (uneg hb_nc') (uneg hb'nc.symm) (uneg ha'nd.symm))
    · exact False.elim (hua_ne_ub (ha_nd'.trans hb_nd'.symm))

end LauretLinowitz.Proofs
