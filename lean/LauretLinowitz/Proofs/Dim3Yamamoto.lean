module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Proofs.Dim3YamamotoSetup

@[expose] public section

/-!
# Yamamoto (1980) Case 2 and Complete 3-Dimensional Lens-Space Spectral Uniqueness

Completes the pure-Mathlib proof of the Ikeda--Yamamoto (1979) / Yamamoto (1980)
theorem: any two isospectral 3-dimensional lens spaces `L(q; s)` and `L(q; t)`
(`q ≥ 1`, `n = 2`) are isometric.

Sections:
1. Helper cotangent matching lemmas (3-vs-3 and 2-vs-4) and prime-power divisibility.
2. Yamamoto Section 4 (Case 2): Lemma 3, Cases (A), (B), (C/D), and `yamamoto_case2`.
3. Symmetry `p ↦ -p`, exhaustive Case 1 / Case 2 / Case 3 split, and
   `dim3_spectral_uniqueness_proved`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz
open scoped Real

/-! ### 1. Additional Cotangent Matching Helpers and Prime-Power Divisibility -/

private lemma cot_real_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  have hreal : ∀ y : ℝ, Real.cot y = Real.cos y / Real.sin y := fun y => by
    rw [Real.cot, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hreal, hreal, Real.cos_neg, Real.sin_neg, div_neg]

private lemma cot_three_mem_right {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {x₁ x₂ x₃ y₁ y₂ y₃ : (ZMod m)ˣ}
    (heq : cotZ m x₁ + cotZ m x₂ + cotZ m x₃ = cotZ m y₁ + cotZ m y₂ + cotZ m y₃)
    (u : (ZMod m)ˣ) (hu : x₁ = u ∨ x₂ = u ∨ x₃ = u) :
    x₁ = -u ∨ x₂ = -u ∨ x₃ = -u ∨ y₁ = u ∨ y₂ = u ∨ y₃ = u := by
  let f : (ZMod m)ˣ → ℚ := fun v =>
    (if x₁ = v then 1 else 0) + (if x₂ = v then 1 else 0) + (if x₃ = v then 1 else 0) -
    (if y₁ = v then 1 else 0) - (if y₂ = v then 1 else 0) - (if y₃ = v then 1 else 0)
  have hsum : ∑ v : (ZMod m)ˣ, (f v : ℝ) * Real.cot (Real.pi * ((v : ZMod m).val : ℝ) / (m : ℝ)) = 0 := by
    have hpt : ∀ a : (ZMod m)ˣ,
        ∑ v : (ZMod m)ˣ, (((if a = v then (1 : ℚ) else 0) : ℚ) : ℝ) * cotZ m v = cotZ m a := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro v _ hva; simp [hva.symm]
      · intro h; exact False.elim (h (Finset.mem_univ a))
    change ∑ v : (ZMod m)ˣ, (f v : ℝ) * cotZ m v = 0
    simp only [f, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hpt]
    linarith
  have heven := cotangent_sum_zero_imp_even hm f hsum u
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h1, h2, h3, h4, h5, h6⟩
  have hneg : f (-u) = -(if y₁ = -u then 1 else 0) - (if y₂ = -u then 1 else 0) - (if y₃ = -u then 1 else 0) := by
    simp only [f, h1, h2, h3, ↓reduceIte, zero_add, zero_sub]
  have hpos : f u = (if x₁ = u then 1 else 0) + (if x₂ = u then 1 else 0) + (if x₃ = u then 1 else 0) := by
    simp only [f, h4, h5, h6, ↓reduceIte, sub_zero]
  have hge1 : (1 : ℚ) ≤ f u := by
    rw [hpos]
    rcases hu with rfl | rfl | rfl <;> (simp only [↓reduceIte]; split_ifs <;> norm_num)
  have hle0 : f (-u) ≤ 0 := by
    rw [hneg]
    split_ifs <;> norm_num
  linarith

private lemma cot_two_eq_four_rhs_mem {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {x₁ x₂ y₁ y₂ y₃ y₄ : (ZMod m)ˣ}
    (heq : cotZ m x₁ + cotZ m x₂ = cotZ m y₁ + cotZ m y₂ + cotZ m y₃ + cotZ m y₄)
    (u : (ZMod m)ˣ) (hu : y₁ = u ∨ y₂ = u ∨ y₃ = u ∨ y₄ = u) :
    y₁ = -u ∨ y₂ = -u ∨ y₃ = -u ∨ y₄ = -u ∨ x₁ = u ∨ x₂ = u := by
  let f : (ZMod m)ˣ → ℚ := fun v =>
    (if y₁ = v then 1 else 0) + (if y₂ = v then 1 else 0) +
    (if y₃ = v then 1 else 0) + (if y₄ = v then 1 else 0) -
    (if x₁ = v then 1 else 0) - (if x₂ = v then 1 else 0)
  have hsum : ∑ v : (ZMod m)ˣ, (f v : ℝ) * Real.cot (Real.pi * ((v : ZMod m).val : ℝ) / (m : ℝ)) = 0 := by
    have hpt : ∀ a : (ZMod m)ˣ,
        ∑ v : (ZMod m)ˣ, (((if a = v then (1 : ℚ) else 0) : ℚ) : ℝ) * cotZ m v = cotZ m a := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro v _ hva; simp [hva.symm]
      · intro h; exact False.elim (h (Finset.mem_univ a))
    change ∑ v : (ZMod m)ˣ, (f v : ℝ) * cotZ m v = 0
    simp only [f, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hpt]
    linarith
  have heven := cotangent_sum_zero_imp_even hm f hsum u
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h1, h2, h3, h4, h5, h6⟩
  have hneg : f (-u) = -(if x₁ = -u then 1 else 0) - (if x₂ = -u then 1 else 0) := by
    simp only [f, h1, h2, h3, h4, ↓reduceIte, zero_add, zero_sub]
  have hpos : f u = (if y₁ = u then 1 else 0) + (if y₂ = u then 1 else 0) +
      (if y₃ = u then 1 else 0) + (if y₄ = u then 1 else 0) := by
    simp only [f, h5, h6, ↓reduceIte, sub_zero]
  have hge1 : (1 : ℚ) ≤ f u := by
    rw [hpos]
    rcases hu with rfl | rfl | rfl | rfl <;> (simp only [↓reduceIte]; split_ifs <;> norm_num)
  have hle0 : f (-u) ≤ 0 := by
    rw [hneg]
    split_ifs <;> norm_num
  linarith

private lemma dvd_of_prime_pows (m a : ℕ) (hm : 0 < m)
    (hpp : ∀ l : ℕ, l.Prime → l ∣ m → l ^ padicValNat l m ∣ a) : m ∣ a := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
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

private lemma int_dvd_of_prime_pows (m : ℕ) (a : ℤ) (hm : 0 < m)
    (hpp : ∀ l : ℕ, l.Prime → l ∣ m → ((l ^ padicValNat l m : ℕ) : ℤ) ∣ a) :
    (m : ℤ) ∣ a := by
  have hnat : m ∣ a.natAbs := dvd_of_prime_pows m a.natAbs hm fun l hlp hlm =>
    Int.natCast_dvd.mp (hpp l hlp hlm)
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnat)

/-- Scaling a congruence mod `M` by `d` gives a congruence mod `q = d * M`. -/
private lemma zmod_scale {q d M : ℕ} (hq : q = d * M) (x y : ℤ)
    (h : (x : ZMod M) = (y : ZMod M)) :
    ((d : ZMod q) * (x : ZMod q)) = ((d : ZMod q) * (y : ZMod q)) := by
  have hdvd : (M : ℤ) ∣ (y - x) := (ZMod.intCast_eq_intCast_iff_dvd_sub x y M).mp h
  obtain ⟨w, hw⟩ := hdvd
  have hdvd_q : (q : ℤ) ∣ ((d : ℤ) * y - (d : ℤ) * x) := by
    refine ⟨w, ?_⟩
    have hqZ : (q : ℤ) = (d : ℤ) * (M : ℤ) := by exact_mod_cast hq
    rw [hqZ]
    linear_combination (d : ℤ) * hw
  simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub ((d : ℤ) * x) ((d : ℤ) * y) q).mpr hdvd_q

/-- Cancellation of `d * t` in `ZMod q` when `q = d * M` and `gcd(t, M) = 1`:
if `x * (d * t) = 0` in `ZMod q`, then `M ∣ x`. -/
private lemma zmod_cancel_coprime_mul {q d M : ℕ} (hd : 0 < d) (hq : q = d * M)
    {t : ℕ} (ht : Nat.Coprime t M) (x : ℤ)
    (h0 : (x : ZMod q) * ((d : ZMod q) * (t : ZMod q)) = 0) :
    (M : ℤ) ∣ x := by
  have hcast : ((x * ((d * t : ℕ) : ℤ) : ℤ) : ZMod q) = 0 := by
    simpa [Nat.cast_mul, mul_assoc] using h0
  have hdvd_q : (q : ℤ) ∣ x * ((d * t : ℕ) : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
  have hnat : d * M ∣ d * (x.natAbs * t) := by
    have h1 : (d * M : ℕ) ∣ (x * ((d * t : ℕ) : ℤ)).natAbs := by
      rw [← hq]; exact Int.natCast_dvd.mp hdvd_q
    have h2 : (x * ((d * t : ℕ) : ℤ)).natAbs = d * (x.natAbs * t) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; ring
    rwa [h2] at h1
  have hM : M ∣ x.natAbs * t := (Nat.mul_dvd_mul_iff_left hd).mp hnat
  have hMx : M ∣ x.natAbs := ht.symm.dvd_of_dvd_mul_right hM
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hMx)

private lemma hgcd_inv_sub_eq {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    Nat.gcd (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1).val q = Nat.gcd ((u : ZMod q) - 1).val q := by
  apply annihilator_eq_imp_gcd_eq
  intro k
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor <;> intro hk
  · have h1 : (u : ZMod q) * (k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)) = 0 := by rw [hk, mul_zero]
    linear_combination -h1 + k * huinv
  · have h1 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (k * ((u : ZMod q) - 1)) = 0 := by rw [hk, mul_zero]
    linear_combination -h1 + k * huinv

private lemma hgcd_inv_add_eq {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    Nat.gcd (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1).val q = Nat.gcd ((u : ZMod q) + 1).val q := by
  apply annihilator_eq_imp_gcd_eq
  intro k
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor <;> intro hk
  · have h1 : (u : ZMod q) * (k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)) = 0 := by rw [hk, mul_zero]
    linear_combination h1 - k * huinv
  · have h1 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (k * ((u : ZMod q) + 1)) = 0 := by rw [hk, mul_zero]
    linear_combination h1 - k * huinv

/-! ### 2. Yamamoto Section 4 (Case 2): Lemma 3 and Cases (A), (B), (C/D) -/

/-- Lemma 3(1) of Yamamoto (1980): `c ≡ -d (mod u₁ * r)` is impossible in Case 2. -/
private lemma case2_lem3_part1 {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p')
    (hcase2 : (∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ D.u₁) ∨
      (8 ∣ q ∧ 2 ∣ D.u₁ ∧ 4 ∣ D.u₁ * D.r ∧ D.u₂ % 2 = 1))
    {u : (ZMod q)ˣ} {c d : ℕ}
    (hc : ((u : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c : ZMod q))
    (hd : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d : ZMod q))
    (hcc : Nat.Coprime c (D.u₁ * D.r))
    (hbad : (c : ZMod (D.u₁ * D.r)) = -(d : ZMod (D.u₁ * D.r))) : False := by
  have heps_pos : 0 < D.eps := by rw [D.heps]; split_ifs <;> omega
  have heps_le : D.eps ≤ 2 := by rw [D.heps]; split_ifs <;> omega
  have hq_split : q = (D.eps * D.u₂) * (D.u₁ * D.r) := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (D.eps * D.u₂) * (D.u₁ * D.r) := by ring
  have hscale := zmod_scale hq_split (c : ℤ) (-(d : ℤ)) (by simpa using hbad)
  have hadd : ((u : ZMod q) + 1) = -(((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
    have hsc : (D.eps * D.u₂ : ZMod q) * (c : ZMod q) = -((D.eps * D.u₂ : ZMod q) * (d : ZMod q)) := by
      simpa [Nat.cast_mul, mul_neg] using hscale
    rw [hc, hd, hsc]
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hsq : ((u : ZMod q) + 1) ^ 2 = 0 := by
    have hm := congrArg ((u : ZMod q) * ·) hadd
    linear_combination hm - huinv
  rw [hc] at hsq
  have hdvd_q : (D.eps * D.u₂) * (D.u₁ * D.r) ∣ (D.eps * D.u₂) * (D.eps * D.u₂ * c ^ 2) := by
    rw [← hq_split]
    have hcast : (((D.eps * D.u₂) * (D.eps * D.u₂ * c ^ 2) : ℕ) : ZMod q) = 0 := by
      have : ((D.eps * D.u₂ : ZMod q) * (c : ZMod q)) ^ 2 =
          ((D.eps * D.u₂ : ZMod q) * ((D.eps * D.u₂ : ZMod q) * (c : ZMod q) ^ 2)) := by ring
      rw [this] at hsq
      simpa [Nat.cast_mul, Nat.cast_pow] using hsq
    exact (ZMod.natCast_eq_zero_iff _ q).mp hcast
  have hu1r_dvd : D.u₁ * D.r ∣ D.eps * D.u₂ * c ^ 2 :=
    (Nat.mul_dvd_mul_iff_left (Nat.mul_pos heps_pos D.hu₂_pos)).mp hdvd_q
  have hu1r_epsu2 : D.u₁ * D.r ∣ D.eps * D.u₂ :=
    (hcc.pow_left 2).symm.dvd_of_dvd_mul_right hu1r_dvd
  have hu1_epsu2 : D.u₁ ∣ D.eps * D.u₂ := dvd_trans (dvd_mul_right D.u₁ D.r) hu1r_epsu2
  have hu1_eps : D.u₁ ∣ D.eps := D.hcop_u.dvd_of_dvd_mul_right hu1_epsu2
  rcases hcase2 with ⟨l, hlp, hl2, hlu1⟩ | ⟨h8q, h2u1, h4u1r, hu2_odd⟩
  · have hl_eps : l ∣ D.eps := dvd_trans hlu1 hu1_eps
    have hle : l ≤ D.eps := Nat.le_of_dvd heps_pos hl_eps
    have h2l := hlp.two_le
    omega
  · have heps2 : D.eps = 2 := by
      have h2q : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 8) h8q
      rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
    rw [heps2] at hu1_eps hu1r_epsu2
    have hu1_eq2 : D.u₁ = 2 := Nat.dvd_antisymm hu1_eps h2u1
    rw [hu1_eq2] at hu1r_epsu2 h4u1r
    have hr_u2 : D.r ∣ D.u₂ := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hu1r_epsu2
    have h2_r : 2 ∣ D.r := by
      have : 2 * 2 ∣ 2 * D.r := h4u1r
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp this
    have h2_u2 : 2 ∣ D.u₂ := dvd_trans h2_r hr_u2
    omega

/-- From `c ≡ -d * k (mod u₁ * r)`, deduce `u ≡ -k (mod u₁ * r)`. -/
private lemma case2_p_eq_neg_k {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p')
    {u : (ZMod q)ˣ} {c d : ℕ} {k : ℤ}
    (hc : ((u : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c : ZMod q))
    (hd : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d : ZMod q))
    (hcc : Nat.Coprime c (D.u₁ * D.r))
    (hrel : (c : ZMod (D.u₁ * D.r)) = -((d : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r)))) :
    ((u : ZMod q).val : ℤ) ≡ -k [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] := by
  have heps_pos : 0 < D.eps := by rw [D.heps]; split_ifs <;> omega
  have hq_split : q = (D.eps * D.u₂) * (D.u₁ * D.r) := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (D.eps * D.u₂) * (D.u₁ * D.r) := by ring
  have hscale := zmod_scale hq_split (c : ℤ) (-(d : ℤ) * k) (by simpa [neg_mul] using hrel)
  have hqrel : ((u : ZMod q) + 1) = -(((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) * (k : ZMod q) := by
    have hsc : (D.eps * D.u₂ : ZMod q) * (c : ZMod q) =
        -((D.eps * D.u₂ : ZMod q) * (d : ZMod q)) * (k : ZMod q) := by
      simpa [Nat.cast_mul, mul_assoc, neg_mul, mul_neg] using hscale
    rw [hc, hd, hsc]
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmul0 : ((u : ZMod q) + (k : ZMod q)) * ((u : ZMod q) + 1) = 0 := by
    have hm := congrArg ((u : ZMod q) * ·) hqrel
    linear_combination hm - (k : ZMod q) * huinv
  rw [hc] at hmul0
  have hcast : ((((u : ZMod q).val : ℤ) + k : ℤ) : ZMod q) *
      (((D.eps * D.u₂ : ℕ) : ZMod q) * (c : ZMod q)) = 0 := by
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hmul0
  have hdvd : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (((u : ZMod q).val : ℤ) + k) :=
    zmod_cancel_coprime_mul (Nat.mul_pos heps_pos D.hu₂_pos) hq_split hcc _ hcast
  rw [Int.modEq_iff_dvd]
  simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr hdvd

/-- Yamamoto Section 4, Case (A):
`c ≡ -dk`, `d ≡ -ck`, `c' ≡ -d'k` `(mod u₁ * r)` forces `p' = p ∨ p' = p⁻¹`. -/
private lemma case2_caseA {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p')
    (hcase2 : (∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ D.u₁) ∨
      (8 ∣ q ∧ 2 ∣ D.u₁ ∧ 4 ∣ D.u₁ * D.r ∧ D.u₂ % 2 = 1))
    {c d c' d' : ℕ} {k : ℤ}
    (hc : ((p : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c : ZMod q))
    (hd : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d : ZMod q))
    (hc' : ((p' : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c' : ZMod q))
    (hd' : (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d' : ZMod q))
    (hcc : Nat.Coprime c (D.u₁ * D.r)) (hc'c : Nat.Coprime c' (D.u₁ * D.r))
    (hk_u2r : k ≡ -1 [ZMOD ((D.u₂ * D.r : ℕ) : ℤ)])
    (hk_odd : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ D.u₁ →
      ¬ (k ≡ -1 [ZMOD ((l ^ padicValNat l (D.u₁ * D.r) : ℕ) : ℤ)]))
    (hk_two : 2 ∣ D.u₁ → 4 ∣ D.u₁ * D.r →
      ¬ (k ≡ -1 [ZMOD ((2 ^ padicValNat 2 (D.u₁ * D.r) : ℕ) : ℤ)]))
    (h1 : (c : ZMod (D.u₁ * D.r)) = -((d : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r))))
    (h2 : (d : ZMod (D.u₁ * D.r)) = -((c : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r))))
    (h3 : (c' : ZMod (D.u₁ * D.r)) = -((d' : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r)))) :
    p' = p ∨ p' = p⁻¹ := by
  have hp_negk : ((p : ZMod q).val : ℤ) ≡ -k [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] :=
    case2_p_eq_neg_k D hc hd hcc h1
  have hp'_negk : ((p' : ZMod q).val : ℤ) ≡ -k [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] :=
    case2_p_eq_neg_k D hc' hd' hc'c h3
  have hk2 : k ^ 2 ≡ 1 [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] := by
    have hck : (c : ZMod (D.u₁ * D.r)) = (c : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r)) ^ 2 := by
      calc (c : ZMod (D.u₁ * D.r))
          = -((d : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r))) := h1
        _ = -(-((c : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r))) * (k : ZMod (D.u₁ * D.r))) := by rw [h2]
        _ = (c : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r)) ^ 2 := by ring
    have hunit : IsUnit (c : ZMod (D.u₁ * D.r)) := (ZMod.isUnit_iff_coprime c (D.u₁ * D.r)).mpr hcc
    obtain ⟨uc, huc⟩ := hunit
    have h1eq : (k : ZMod (D.u₁ * D.r)) ^ 2 = 1 := by
      have hm := congrArg (((uc⁻¹ : (ZMod (D.u₁ * D.r))ˣ) : ZMod (D.u₁ * D.r)) * ·) hck
      rw [← huc] at hm
      simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hm
      exact hm.symm
    have hdvd : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (1 - k ^ 2) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (k ^ 2) 1 (D.u₁ * D.r)).mp (by simpa using h1eq)
    rw [Int.modEq_iff_dvd]; exact hdvd
  have hp_mod_eu1 : ((p : ZMod q).val : ℤ) ≡ 1 [ZMOD ((D.eps * D.u₁ : ℕ) : ℤ)] := by
    have hdvd : D.eps * D.u₁ ∣ ((p : ZMod q) - 1).val := D.hd₁ ▸ Nat.gcd_dvd_left _ _
    have hq_dvd : D.eps * D.u₁ ∣ q := D.hd₁ ▸ Nat.gcd_dvd_right _ _
    have hcast : ((((p : ZMod q).val : ℤ) - 1 : ℤ) : ZMod q) = ((((p : ZMod q) - 1).val : ℤ) : ZMod q) := by simp
    have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
    have hsub : ((D.eps * D.u₁ : ℕ) : ℤ) ∣ (((p : ZMod q).val : ℤ) - 1) := by
      have := dvd_sub (Int.natCast_dvd_natCast.mpr hdvd) ((Int.natCast_dvd_natCast.mpr hq_dvd).trans hqd)
      simpa using this
    rw [Int.modEq_iff_dvd]; convert dvd_neg.mpr hsub using 1; ring
  have hp_mod_u1 : ((p : ZMod q).val : ℤ) ≡ 1 [ZMOD (D.u₁ : ℤ)] :=
    hp_mod_eu1.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left D.u₁ D.eps))
  -- No odd prime divides u₁!
  have hno_odd : ∀ l : ℕ, l.Prime → l ≠ 2 → ¬ (l ∣ D.u₁) := by
    intro l hlp hl2 hlu1
    have : Fact l.Prime := ⟨hlp⟩
    let e := padicValNat l (D.u₁ * D.r)
    have hle_dvd : l ^ e ∣ D.u₁ * D.r := pow_padicValNat_dvd
    have hk2_le : k ^ 2 ≡ 1 [ZMOD ((l ^ e : ℕ) : ℤ)] :=
      hk2.of_dvd (Int.natCast_dvd_natCast.mpr hle_dvd)
    have hprod : ((l ^ e : ℕ) : ℤ) ∣ (k - 1) * (k + 1) := by
      have hsub := Int.modEq_iff_dvd.mp hk2_le
      have : (k - 1) * (k + 1) = -(1 - k ^ 2) := by ring
      rw [this]; exact dvd_neg.mpr hsub
    have hl_k1 : (l : ℤ) ∣ (k + 1) := by
      have hp_l : ((p : ZMod q).val : ℤ) ≡ 1 [ZMOD (l : ℤ)] :=
        hp_mod_u1.of_dvd (Int.natCast_dvd_natCast.mpr hlu1)
      have hnk_l : ((p : ZMod q).val : ℤ) ≡ -k [ZMOD (l : ℤ)] :=
        hp_negk.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hlu1 D.r))
      have h1_nk : (1 : ℤ) ≡ -k [ZMOD (l : ℤ)] := hp_l.symm.trans hnk_l
      have := Int.modEq_iff_dvd.mp h1_nk
      convert dvd_neg.mpr this using 1; ring
    have hcop_l : Nat.Coprime (l ^ e) (k - 1).natAbs := by
      refine (hlp.coprime_iff_not_dvd.mpr ?_).pow_left e
      intro hl_km1
      have hZ : (l : ℤ) ∣ (k - 1) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hl_km1)
      have h2 : (l : ℤ) ∣ 2 := by
        have := dvd_sub hl_k1 hZ; convert this using 1; ring
      have h2nat : l ∣ 2 := Int.natCast_dvd_natCast.mp h2
      have hle := Nat.le_of_dvd (by norm_num) h2nat
      have h2l := hlp.two_le; omega
    have hle_kp1 : l ^ e ∣ (k + 1).natAbs := by
      have hnat : l ^ e ∣ (k - 1).natAbs * (k + 1).natAbs := by
        have h1 := Int.natCast_dvd.mp hprod
        rwa [Int.natAbs_mul] at h1
      exact hcop_l.dvd_of_dvd_mul_left hnat
    have hbad : k ≡ -1 [ZMOD ((l ^ e : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hZ : ((l ^ e : ℕ) : ℤ) ∣ (k + 1) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hle_kp1)
      convert dvd_neg.mpr hZ using 1; ring
    exact hk_odd l hlp hl2 hlu1 hbad
  have hiii : 8 ∣ q ∧ 2 ∣ D.u₁ ∧ 4 ∣ D.u₁ * D.r ∧ D.u₂ % 2 = 1 := by
    rcases hcase2 with ⟨l, hlp, hl2, hlu1⟩ | h
    · exact False.elim (hno_odd l hlp hl2 hlu1)
    · exact h
  rcases hiii with ⟨h8q, h2u1, h4u1r, hu2_odd⟩
  have heps2 : D.eps = 2 := by
    have h2q : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 8) h8q
    rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
  let f := padicValNat 2 (D.u₁ * D.r)
  have hf2 : 2 ≤ f := (padicValNat_dvd_iff_le (Nat.mul_pos D.hu₁_pos D.hr_pos).ne').mp
    ((show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ h4u1r)
  have hk_neg1_mod4 : k ≡ -1 [ZMOD 4] := by
    have h4_eu1 : 4 ∣ D.eps * D.u₁ := by rw [heps2]; obtain ⟨t, ht⟩ := h2u1; exact ⟨t, by linarith⟩
    have hp4 : ((p : ZMod q).val : ℤ) ≡ 1 [ZMOD 4] := hp_mod_eu1.of_dvd (Int.natCast_dvd_natCast.mpr h4_eu1)
    have hnk4 : ((p : ZMod q).val : ℤ) ≡ -k [ZMOD 4] := hp_negk.of_dvd (Int.natCast_dvd_natCast.mpr h4u1r)
    have h1 := hp4.symm.trans hnk4
    rw [Int.modEq_iff_dvd] at h1 ⊢
    convert h1 using 1; ring
  have h2f_prod : ((2 ^ f : ℕ) : ℤ) ∣ (k - 1) * (k + 1) := by
    have hk2_f : k ^ 2 ≡ 1 [ZMOD ((2 ^ f : ℕ) : ℤ)] :=
      hk2.of_dvd (Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd)
    have hsub := Int.modEq_iff_dvd.mp hk2_f
    have : (k - 1) * (k + 1) = -(1 - k ^ 2) := by ring
    rw [this]; exact dvd_neg.mpr hsub
  have h2fm1_kp1 : ((2 ^ (f - 1) : ℕ) : ℤ) ∣ (k + 1) := by
    have h4_ndvd : ¬ (4 ∣ (k - 1).natAbs) := by
      intro h4
      have h4Z : (4 : ℤ) ∣ (k - 1) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h4)
      have h4kp : (4 : ℤ) ∣ (k + 1) := by
        have := Int.modEq_iff_dvd.mp hk_neg1_mod4
        convert dvd_neg.mpr this using 1; ring
      have := dvd_sub h4kp h4Z
      simp at this
    have h2_km1 : 2 ∣ (k - 1).natAbs := by
      have h4kp : (4 : ℤ) ∣ (k + 1) := by
        have := Int.modEq_iff_dvd.mp hk_neg1_mod4
        convert dvd_neg.mpr this using 1; ring
      have h2kp : (2 : ℤ) ∣ (k + 1) := dvd_trans (by norm_num) h4kp
      have h2km : (2 : ℤ) ∣ (k - 1) := by
        have := dvd_sub h2kp (dvd_refl (2 : ℤ)); convert this using 1; ring
      exact Int.natCast_dvd.mp h2km
    obtain ⟨t, ht⟩ := h2_km1
    have ht_odd : t % 2 = 1 := by
      by_contra hev
      apply h4_ndvd
      rw [ht]; omega
    have hnat : 2 * 2 ^ (f - 1) ∣ 2 * (t * (k + 1).natAbs) := by
      have h1 : 2 ^ f ∣ (k - 1).natAbs * (k + 1).natAbs := by
        have := Int.natCast_dvd.mp h2f_prod; rwa [Int.natAbs_mul] at this
      rw [ht, mul_assoc] at h1
      have hpow : 2 ^ f = 2 * 2 ^ (f - 1) := by
        conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ, mul_comm]
      rwa [← hpow]
    have hdiv : 2 ^ (f - 1) ∣ t * (k + 1).natAbs := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hnat
    have hcop_t : Nat.Coprime (2 ^ (f - 1)) t :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (f - 1)
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hcop_t.dvd_of_dvd_mul_left hdiv))
  have hf3 : 3 ≤ f := by
    by_contra hlt
    have hf2eq : f = 2 := by omega
    have hbad : k ≡ -1 [ZMOD ((2 ^ f : ℕ) : ℤ)] := by
      rw [hf2eq]; simpa using hk_neg1_mod4
    exact hk_two h2u1 h4u1r hbad
  let H := D.u₁ * D.r / 2
  have h2H : 2 * H = D.u₁ * D.r := Nat.mul_div_cancel' (dvd_trans (by norm_num : 2 ∣ 4) h4u1r)
  have hH_pos : 0 < H := by
    have : 0 < D.u₁ * D.r := Nat.mul_pos D.hu₁_pos D.hr_pos; omega
  have hH_kp1 : (H : ℤ) ∣ (k + 1) := by
    apply int_dvd_of_prime_pows H (k + 1) hH_pos
    intro l hlp hlH
    have : Fact l.Prime := ⟨hlp⟩
    by_cases hl2 : l = 2
    · subst hl2
      have hv : padicValNat 2 H = f - 1 := by
        have h1 : padicValNat 2 (2 * H) = 1 + padicValNat 2 H := by
          rw [padicValNat.mul (by norm_num) hH_pos.ne', padicValNat.self (by norm_num)]
        rw [h2H] at h1; omega
      rw [hv]; exact h2fm1_kp1
    · have hl_u1r : l ∣ D.u₁ * D.r := dvd_trans hlH ⟨2, by linarith⟩
      have hl_ndvd_u1 : ¬ l ∣ D.u₁ := hno_odd l hlp hl2
      have hv_eq : padicValNat l H = padicValNat l D.r := by
        have h1 : padicValNat l (2 * H) = padicValNat l H := by
          rw [padicValNat.mul (by norm_num) hH_pos.ne',
            padicValNat.eq_zero_of_not_dvd (fun h => hl2 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp h)), zero_add]
        rw [← h1, h2H, padicValNat.mul D.hu₁_pos.ne' D.hr_pos.ne',
          padicValNat.eq_zero_of_not_dvd hl_ndvd_u1, zero_add]
      rw [hv_eq]
      have hdvd_u2r : l ^ padicValNat l D.r ∣ D.u₂ * D.r :=
        dvd_mul_of_dvd_right pow_padicValNat_dvd D.u₂
      have hk_l := hk_u2r.of_dvd (Int.natCast_dvd_natCast.mpr hdvd_u2r)
      have := Int.modEq_iff_dvd.mp hk_l
      convert dvd_neg.mpr this using 1; ring
  have hp_sub_p' : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (((p : ZMod q).val : ℤ) - ((p' : ZMod q).val : ℤ)) := by
    have hpp' := hp_negk.trans hp'_negk.symm
    have := Int.modEq_iff_dvd.mp hpp'
    convert dvd_neg.mpr this using 1; ring
  have hH_p1 : (H : ℤ) ∣ (((p : ZMod q).val : ℤ) - 1) := by
    have hp_H : ((p : ZMod q).val : ℤ) ≡ -k [ZMOD (H : ℤ)] :=
      hp_negk.of_dvd (Int.natCast_dvd_natCast.mpr ⟨2, by linarith⟩)
    have h1 := Int.modEq_iff_dvd.mp hp_H
    have : (((p : ZMod q).val : ℤ) - 1) = -(-k - ((p : ZMod q).val : ℤ)) - (k + 1) := by ring
    rw [this]; exact dvd_sub (dvd_neg.mpr h1) hH_kp1
  have h4_H : 4 ∣ H := by
    have h8_u1r : 8 ∣ D.u₁ * D.r := by
      have : 2 ^ 3 ∣ 2 ^ f := Nat.pow_dvd_pow 2 hf3
      exact dvd_trans this pow_padicValNat_dvd
    omega
  have hq_2u1r_u2 : q = (2 * (D.u₁ * D.r)) * D.u₂ := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (2 * (D.u₁ * D.r)) * D.u₂ := by rw [heps2]; ring
  have hcop_2u1r_u2 : Nat.Coprime (2 * (D.u₁ * D.r)) D.u₂ := by
    refine Nat.coprime_of_dvd fun l hlp hl1 hl2 => ?_
    have hl_odd : l ≠ 2 := by intro h2; subst h2; omega
    have hcop_l2 : Nat.Coprime l 2 :=
      hlp.coprime_iff_not_dvd.mpr fun h => hl_odd ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp h)
    have hl_u1r : l ∣ D.u₁ * D.r := hcop_l2.dvd_of_dvd_mul_left hl1
    have hl_ndvd_u1 : ¬ l ∣ D.u₁ := hno_odd l hlp hl_odd
    have hl_r : l ∣ D.r := (hlp.coprime_iff_not_dvd.mpr hl_ndvd_u1).dvd_of_dvd_mul_left hl_u1r
    have hp_1 : ((p : ZMod q).val : ℤ) ≡ 1 [ZMOD (l : ℤ)] := by
      have h1 := hp_negk.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hl_r D.u₁))
      have h2 := hk_u2r.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hl_r D.u₂))
      exact h1.trans (by simpa using h2.neg)
    have hp_neg1 : ((p : ZMod q).val : ℤ) ≡ -1 [ZMOD (l : ℤ)] := by
      have hd2 : D.eps * D.u₂ ∣ ((p : ZMod q) + 1).val := D.hd₂ ▸ Nat.gcd_dvd_left _ _
      have hq2 : D.eps * D.u₂ ∣ q := D.hd₂ ▸ Nat.gcd_dvd_right _ _
      have hl_p1 : l ∣ ((p : ZMod q) + 1).val := dvd_trans (dvd_mul_of_dvd_right hl2 D.eps) hd2
      have hl_q : l ∣ q := dvd_trans (dvd_mul_of_dvd_right hl2 D.eps) hq2
      have hcast : ((((p : ZMod q).val : ℤ) + 1 : ℤ) : ZMod q) = ((((p : ZMod q) + 1).val : ℤ) : ZMod q) := by simp
      have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
      have hsub : (l : ℤ) ∣ (((p : ZMod q).val : ℤ) + 1) := by
        have := dvd_sub (Int.natCast_dvd_natCast.mpr hl_p1) ((Int.natCast_dvd_natCast.mpr hl_q).trans hqd)
        simpa using this
      rw [Int.modEq_iff_dvd]; convert dvd_neg.mpr hsub using 1; ring
    have h1n1 := hp_1.symm.trans hp_neg1
    have hl_2 : (l : ℤ) ∣ 2 := by
      have := Int.modEq_iff_dvd.mp h1n1; convert dvd_neg.mpr this using 1; ring
    have hl_2_nat : l ∣ 2 := by exact_mod_cast hl_2
    have hle := Nat.le_of_dvd (by norm_num) hl_2_nat
    have h2l := hlp.two_le; omega
  have hmod_u2 : ∀ u : (ZMod q)ˣ, Nat.gcd ((u : ZMod q) + 1).val q = D.eps * D.u₂ →
      (D.u₂ : ℤ) ∣ (((u : ZMod q).val : ℤ) + 1) := by
    intro u hgu
    have hu2_d : D.u₂ ∣ ((u : ZMod q) + 1).val := dvd_trans (dvd_mul_left D.u₂ D.eps) (hgu ▸ Nat.gcd_dvd_left _ _)
    have hu2_q : D.u₂ ∣ q := dvd_trans (dvd_mul_left D.u₂ D.eps) (hgu ▸ Nat.gcd_dvd_right _ _)
    have hcast : ((((u : ZMod q).val : ℤ) + 1 : ℤ) : ZMod q) = ((((u : ZMod q) + 1).val : ℤ) : ZMod q) := by simp
    have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
    have := dvd_sub (Int.natCast_dvd_natCast.mpr hu2_d) ((Int.natCast_dvd_natCast.mpr hu2_q).trans hqd)
    simpa using this
  have hp_u2 := hmod_u2 p D.hd₂
  have hp'_u2 := hmod_u2 p' D.hd₂'
  obtain ⟨A, hA⟩ := hH_p1
  have hA_odd : ¬ ((2 : ℤ) ∣ A) := by
    intro ⟨A0, hA0⟩
    have h2H_p1 : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (((p : ZMod q).val : ℤ) - 1) := by
      refine ⟨A0, ?_⟩
      have h2HZ : ((D.u₁ * D.r : ℕ) : ℤ) = 2 * (H : ℤ) := by exact_mod_cast h2H.symm
      rw [h2HZ, hA, hA0]; ring
    have h2f_p1 : ((2 ^ f : ℕ) : ℤ) ∣ (((p : ZMod q).val : ℤ) - 1) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd) h2H_p1
    have h2f_nk : ((2 ^ f : ℕ) : ℤ) ∣ (-k - ((p : ZMod q).val : ℤ)) :=
      Int.modEq_iff_dvd.mp (hp_negk.of_dvd (Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd))
    have hbad : k ≡ -1 [ZMOD ((2 ^ f : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have := dvd_add h2f_nk h2f_p1
      convert this using 1; ring
    exact hk_two h2u1 h4u1r hbad
  obtain ⟨B, hB⟩ := hp_sub_p'
  by_cases hB_even : (2 : ℤ) ∣ B
  · left
    obtain ⟨B0, hB0⟩ := hB_even
    have h1_div : ((2 * (D.u₁ * D.r) : ℕ) : ℤ) ∣ (((p : ZMod q).val : ℤ) - ((p' : ZMod q).val : ℤ)) := by
      refine ⟨B0, ?_⟩; rw [hB, hB0]; push_cast; ring
    have h2_div : (D.u₂ : ℤ) ∣ (((p : ZMod q).val : ℤ) - ((p' : ZMod q).val : ℤ)) := by
      have := dvd_sub hp_u2 hp'_u2; convert this using 1; ring
    have hq_div : (q : ℤ) ∣ (((p : ZMod q).val : ℤ) - ((p' : ZMod q).val : ℤ)) := by
      have hnat : q ∣ (((p : ZMod q).val : ℤ) - ((p' : ZMod q).val : ℤ)).natAbs :=
        dvd_trans (dvd_of_eq hq_2u1r_u2)
          (hcop_2u1r_u2.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h1_div) (Int.natCast_dvd.mp h2_div))
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnat)
    have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub ((p' : ZMod q).val : ℤ) ((p : ZMod q).val : ℤ) q).mpr hq_div
    ext; simpa using hcast
  · right
    have hAB_even : (2 : ℤ) ∣ (A - B) := by omega
    obtain ⟨C, hC⟩ := hAB_even
    obtain ⟨H0, hH0⟩ := h4_H
    have h1_div : ((2 * (D.u₁ * D.r) : ℕ) : ℤ) ∣ (((p : ZMod q).val : ℤ) * ((p' : ZMod q).val : ℤ) - 1) := by
      have h2HZ : ((D.u₁ * D.r : ℕ) : ℤ) = 2 * (H : ℤ) := by exact_mod_cast h2H.symm
      have hHZ : (H : ℤ) = 4 * (H0 : ℤ) := by exact_mod_cast hH0
      have hp_eq : ((p : ZMod q).val : ℤ) = 1 + (H : ℤ) * A := by linarith
      have hp'_eq : ((p' : ZMod q).val : ℤ) = 1 + (H : ℤ) * A - 2 * (H : ℤ) * B := by
        rw [h2HZ] at hB; linarith
      refine ⟨C + (H0 : ℤ) * (A ^ 2 - 2 * A * B), ?_⟩
      rw [Nat.cast_mul, h2HZ, hp_eq, hp'_eq]
      calc (1 + (H : ℤ) * A) * (1 + (H : ℤ) * A - 2 * (H : ℤ) * B) - 1
          = 2 * (H : ℤ) * (A - B) + (H : ℤ) * (H : ℤ) * (A ^ 2 - 2 * A * B) := by ring
        _ = 2 * (H : ℤ) * (2 * C) + (H : ℤ) * (4 * (H0 : ℤ)) * (A ^ 2 - 2 * A * B) := by rw [hC, ← hHZ]
        _ = ((2 : ℕ) : ℤ) * (2 * (H : ℤ)) * (C + (H0 : ℤ) * (A ^ 2 - 2 * A * B)) := by push_cast; ring
    have h2_div : (D.u₂ : ℤ) ∣ (((p : ZMod q).val : ℤ) * ((p' : ZMod q).val : ℤ) - 1) := by
      have hident : ((p : ZMod q).val : ℤ) * ((p' : ZMod q).val : ℤ) - 1 =
          (((p : ZMod q).val : ℤ) + 1) * ((p' : ZMod q).val : ℤ) - (((p' : ZMod q).val : ℤ) + 1) := by ring
      rw [hident]
      exact dvd_sub (dvd_mul_of_dvd_left hp_u2 _) hp'_u2
    have hq_div : (q : ℤ) ∣ (((p : ZMod q).val : ℤ) * ((p' : ZMod q).val : ℤ) - 1) := by
      have hnat : q ∣ (((p : ZMod q).val : ℤ) * ((p' : ZMod q).val : ℤ) - 1).natAbs :=
        dvd_trans (dvd_of_eq hq_2u1r_u2)
          (hcop_2u1r_u2.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h1_div) (Int.natCast_dvd.mp h2_div))
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnat)
    have hmul1 : (p : ZMod q) * (p' : ZMod q) = 1 := by
      have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (((p : ZMod q).val : ℤ) * ((p' : ZMod q).val : ℤ)) q).mpr hq_div
      simpa using hcast.symm
    have hpp'1 : p * p' = 1 := Units.ext (by simpa using hmul1)
    exact eq_inv_of_mul_eq_one_right hpp'1

/-- Yamamoto Section 4, Case (B) (parameterized over any units `u, v` with the same `gcd`s):
`c ≡ -dk`, `c' ≡ -d'k`, `d ≡ c'k (mod u₁ * r)` is impossible. -/
private lemma case2_caseB {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p')
    (hcase2 : (∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ D.u₁) ∨
      (8 ∣ q ∧ 2 ∣ D.u₁ ∧ 4 ∣ D.u₁ * D.r ∧ D.u₂ % 2 = 1))
    {u v : (ZMod q)ˣ}
    (hdu1 : Nat.gcd ((u : ZMod q) - 1).val q = D.eps * D.u₁)
    {c d c' d' : ℕ} {k : ℤ}
    (hc : ((u : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c : ZMod q))
    (hd : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d : ZMod q))
    (hc' : ((v : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c' : ZMod q))
    (hd' : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d' : ZMod q))
    (hcc : Nat.Coprime c (D.u₁ * D.r)) (hc'c : Nat.Coprime c' (D.u₁ * D.r))
    (hk_two : 2 ∣ D.u₁ → 4 ∣ D.u₁ * D.r →
      ¬ (k ≡ -1 [ZMOD ((2 ^ padicValNat 2 (D.u₁ * D.r) : ℕ) : ℤ)]))
    (h1 : (c : ZMod (D.u₁ * D.r)) = -((d : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r))))
    (h2 : (c' : ZMod (D.u₁ * D.r)) = -((d' : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r))))
    (h3 : (d : ZMod (D.u₁ * D.r)) = (c' : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r))) :
    False := by
  have hq_split : q = (D.eps * D.u₂) * (D.u₁ * D.r) := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (D.eps * D.u₂) * (D.u₁ * D.r) := by ring
  have hu1r_dvd_q : D.u₁ * D.r ∣ q := dvd_trans (dvd_mul_left _ _) (dvd_of_eq hq_split.symm)
  have hu_negk : ((u : ZMod q).val : ℤ) ≡ -k [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] :=
    case2_p_eq_neg_k D hc hd hcc h1
  have hv_negk : ((v : ZMod q).val : ℤ) ≡ -k [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] :=
    case2_p_eq_neg_k D hc' hd' hc'c h2
  have hscale := zmod_scale hq_split (d : ℤ) ((c' : ℤ) * k) (by simpa using h3)
  have hq3 : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = ((v : ZMod q) + 1) * (k : ZMod q) := by
    have hsc : (D.eps * D.u₂ : ZMod q) * (d : ZMod q) =
        ((D.eps * D.u₂ : ZMod q) * (c' : ZMod q)) * (k : ZMod q) := by
      simpa [Nat.cast_mul, mul_assoc] using hscale
    rw [hd, hc', hsc]
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu_rel_q : ((u : ZMod q) + 1) = (u : ZMod q) * ((v : ZMod q) + 1) * (k : ZMod q) := by
    have hm := congrArg ((u : ZMod q) * ·) hq3
    linear_combination hm - huinv
  let pv : ℤ := ((u : ZMod q).val : ℤ)
  let p'v : ℤ := ((v : ZMod q).val : ℤ)
  have hu1r_dvd : ((D.u₁ * D.r : ℕ) : ℤ) ∣ ((D.eps * D.u₂ * c : ℕ) : ℤ) * (pv ^ 2 + 1) := by
    have hq_rel_Z : (q : ℤ) ∣ (pv + 1 - pv * (p'v + 1) * k) := by
      have hcast : ((pv + 1 - pv * (p'v + 1) * k : ℤ) : ZMod q) = 0 := by
        simp only [pv, p'v, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_one, ZMod.natCast_zmod_val]
        linear_combination hu_rel_q
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
    have hu1r_rel : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (pv + 1 - pv * (p'v + 1) * k) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hu1r_dvd_q) hq_rel_Z
    have hpp'_mod : p'v ≡ pv [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] := hv_negk.trans hu_negk.symm
    have hk_mod : k ≡ -pv [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] := by
      dsimp [pv]; simpa using hu_negk.symm.neg
    have hrhs_mod : pv * (p'v + 1) * k ≡ pv * (pv + 1) * (-pv) [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] :=
      ((Int.ModEq.refl pv).mul (hpp'_mod.add_right 1)).mul hk_mod
    have h1 : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (pv + 1) * (pv ^ 2 + 1) := by
      have hdiff : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (pv * (pv + 1) * (-pv) - pv * (p'v + 1) * k) :=
        Int.modEq_iff_dvd.mp hrhs_mod
      have hident : (pv + 1) * (pv ^ 2 + 1) =
          (pv + 1 - pv * (p'v + 1) * k) - (pv * (pv + 1) * (-pv) - pv * (p'v + 1) * k) := by ring
      rw [hident]; exact dvd_sub hu1r_rel hdiff
    have hp1_eq : (q : ℤ) ∣ (pv + 1 - ((D.eps * D.u₂ * c : ℕ) : ℤ)) := by
      have hcast : ((pv + 1 - ((D.eps * D.u₂ * c : ℕ) : ℤ) : ℤ) : ZMod q) = 0 := by
        dsimp [pv]; push_cast; rw [ZMod.natCast_zmod_val, hc]; ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
    have hu1r_p1 : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (pv + 1 - ((D.eps * D.u₂ * c : ℕ) : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hu1r_dvd_q) hp1_eq
    have hident2 : ((D.eps * D.u₂ * c : ℕ) : ℤ) * (pv ^ 2 + 1) =
        (pv + 1) * (pv ^ 2 + 1) - (pv + 1 - ((D.eps * D.u₂ * c : ℕ) : ℤ)) * (pv ^ 2 + 1) := by ring
    rw [hident2]
    exact dvd_sub h1 (dvd_mul_of_dvd_left hu1r_p1 _)
  have hp_mod_eu1 : pv ≡ 1 [ZMOD ((D.eps * D.u₁ : ℕ) : ℤ)] := by
    have hdvd : D.eps * D.u₁ ∣ ((u : ZMod q) - 1).val := hdu1 ▸ Nat.gcd_dvd_left _ _
    have hq_dvd : D.eps * D.u₁ ∣ q := hdu1 ▸ Nat.gcd_dvd_right _ _
    have hcast : ((pv - 1 : ℤ) : ZMod q) = ((((u : ZMod q) - 1).val : ℤ) : ZMod q) := by simp [pv]
    have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
    have hsub : ((D.eps * D.u₁ : ℕ) : ℤ) ∣ (pv - 1) := by
      have := dvd_sub (Int.natCast_dvd_natCast.mpr hdvd) ((Int.natCast_dvd_natCast.mpr hq_dvd).trans hqd)
      simpa using this
    rw [Int.modEq_iff_dvd]; convert dvd_neg.mpr hsub using 1; ring
  rcases hcase2 with ⟨l, hlp, hl2, hlu1⟩ | ⟨h8q, h2u1, h4u1r, hu2_odd⟩
  · have hl_dvd : (l : ℤ) ∣ ((D.eps * D.u₂ * c : ℕ) : ℤ) * (pv ^ 2 + 1) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hlu1 D.r)) hu1r_dvd
    have hl_ndvd_eps : ¬ l ∣ D.eps := by
      intro h; have heps_le : D.eps ≤ 2 := by rw [D.heps]; split_ifs <;> omega
      have heps_pos : 0 < D.eps := by rw [D.heps]; split_ifs <;> omega
      have hle := Nat.le_of_dvd heps_pos h; have h2l := hlp.two_le; omega
    have hl_ndvd_u2 : ¬ l ∣ D.u₂ := fun h => hlp.not_dvd_one (D.hcop_u ▸ Nat.dvd_gcd hlu1 h)
    have hl_ndvd_c : ¬ l ∣ c := fun h =>
      hlp.not_dvd_one (hcc ▸ Nat.dvd_gcd h (dvd_mul_of_dvd_left hlu1 D.r))
    have hcop_l : Nat.Coprime l (D.eps * D.u₂ * c) :=
      ((hlp.coprime_iff_not_dvd.mpr hl_ndvd_eps).mul_right
        (hlp.coprime_iff_not_dvd.mpr hl_ndvd_u2)).mul_right
        (hlp.coprime_iff_not_dvd.mpr hl_ndvd_c)
    have hl_p21 : (l : ℤ) ∣ (pv ^ 2 + 1) := by
      have hnat : l ∣ (D.eps * D.u₂ * c) * (pv ^ 2 + 1).natAbs := by
        have h1 := Int.natCast_dvd.mp hl_dvd
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hcop_l.dvd_of_dvd_mul_left hnat))
    have hp_l : pv ≡ 1 [ZMOD (l : ℤ)] :=
      hp_mod_eu1.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hlu1 D.eps))
    have hl_2 : (l : ℤ) ∣ 2 := by
      have hp2_l : pv ^ 2 + 1 ≡ 2 [ZMOD (l : ℤ)] := by
        simpa using (hp_l.pow 2).add_right 1
      have := dvd_add (Int.modEq_iff_dvd.mp hp2_l) hl_p21
      convert this using 1; ring
    have hl_2_nat : l ∣ 2 := by exact_mod_cast hl_2
    have hle := Nat.le_of_dvd (by norm_num) hl_2_nat
    have h2l := hlp.two_le; omega
  · have heps2 : D.eps = 2 := by
      have h2q : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 8) h8q
      rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
    let f := padicValNat 2 (D.u₁ * D.r)
    have hf2 : 2 ≤ f := (padicValNat_dvd_iff_le (Nat.mul_pos D.hu₁_pos D.hr_pos).ne').mp
      ((show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ h4u1r)
    have h2f_dvd : ((2 ^ f : ℕ) : ℤ) ∣ ((2 * (D.u₂ * c) : ℕ) : ℤ) * (pv ^ 2 + 1) := by
      have h1 := dvd_trans (Int.natCast_dvd_natCast.mpr (pow_padicValNat_dvd (p := 2) (n := D.u₁ * D.r))) hu1r_dvd
      simpa [heps2, mul_assoc] using h1
    have hc_odd : c % 2 = 1 :=
      Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_trans (by norm_num : 2 ∣ 4) h4u1r) hcc))
    have h2fm1_p21 : ((2 ^ (f - 1) : ℕ) : ℤ) ∣ (pv ^ 2 + 1) := by
      have hnat : 2 * 2 ^ (f - 1) ∣ 2 * ((D.u₂ * c) * (pv ^ 2 + 1).natAbs) := by
        have h1 := Int.natCast_dvd.mp h2f_dvd
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc] at h1
        have hpow : 2 ^ f = 2 * 2 ^ (f - 1) := by
          conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ, mul_comm]
        rwa [← hpow]
      have hdiv : 2 ^ (f - 1) ∣ (D.u₂ * c) * (pv ^ 2 + 1).natAbs :=
        (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hnat
      have hcop : Nat.Coprime (2 ^ (f - 1)) (D.u₂ * c) :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_right
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).pow_left (f - 1)
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hcop.dvd_of_dvd_mul_left hdiv))
    have h4_eu1 : 4 ∣ D.eps * D.u₁ := by rw [heps2]; obtain ⟨t, ht⟩ := h2u1; exact ⟨t, by linarith⟩
    have hp4 : pv ≡ 1 [ZMOD 4] := hp_mod_eu1.of_dvd (Int.natCast_dvd_natCast.mpr h4_eu1)
    have h4_ndvd : ¬ ((4 : ℤ) ∣ (pv ^ 2 + 1)) := by
      intro h4
      have hp2 : pv ^ 2 + 1 ≡ 2 [ZMOD 4] := by simpa using (hp4.pow 2).add_right 1
      have := dvd_add (Int.modEq_iff_dvd.mp hp2) h4
      simp at this
    have hf_eq2 : f = 2 := by
      by_contra hne
      have h3 : 3 ≤ f := by omega
      have h4_pow : ((4 : ℕ) : ℤ) ∣ ((2 ^ (f - 1) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ f - 1))
      exact h4_ndvd (dvd_trans h4_pow h2fm1_p21)
    have hnk4 : pv ≡ -k [ZMOD 4] := hu_negk.of_dvd (Int.natCast_dvd_natCast.mpr h4u1r)
    have hbad : k ≡ -1 [ZMOD ((2 ^ f : ℕ) : ℤ)] := by
      rw [hf_eq2]
      have h1 := hp4.symm.trans hnk4
      rw [Int.modEq_iff_dvd] at h1 ⊢
      convert h1 using 1; ring
    exact hk_two h2u1 h4u1r hbad

/-- Yamamoto Section 4, Case (C) and Case (D) (parameterized over any units `u, v` with the same `gcd`s):
`c ≡ c'k` and `d ≡ d'k (mod u₁ * r)` forces `v = u⁻¹`. -/
private lemma case2_caseCD {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p')
    (h8 : 8 ∣ q → 2 ∣ D.u₁ ∧ 4 ∣ D.u₁ * D.r ∧ D.u₂ % 2 = 1)
    {u v : (ZMod q)ˣ}
    (hdu1 : Nat.gcd ((u : ZMod q) - 1).val q = D.eps * D.u₁)
    (hdu2 : Nat.gcd ((u : ZMod q) + 1).val q = D.eps * D.u₂)
    (hdv1 : Nat.gcd ((v : ZMod q) - 1).val q = D.eps * D.u₁)
    (hdv2 : Nat.gcd ((v : ZMod q) + 1).val q = D.eps * D.u₂)
    {c d c' d' : ℕ} {k : ℤ}
    (hc : ((u : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c : ZMod q))
    (hd : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d : ZMod q))
    (hc' : ((v : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c' : ZMod q))
    (hd' : (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d' : ZMod q))
    (hcc : Nat.Coprime c (D.u₁ * D.r)) (hc'c : Nat.Coprime c' (D.u₁ * D.r))
    (hk_u2r : k ≡ -1 [ZMOD ((D.u₂ * D.r : ℕ) : ℤ)])
    (h1 : (c : ZMod (D.u₁ * D.r)) = (c' : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r)))
    (h2 : (d : ZMod (D.u₁ * D.r)) = (d' : ZMod (D.u₁ * D.r)) * (k : ZMod (D.u₁ * D.r))) :
    v = u⁻¹ := by
  have heps_pos : 0 < D.eps := by rw [D.heps]; split_ifs <;> omega
  have hq_pos : 0 < q := by have := D.hq5; omega
  have hq_split : q = (D.eps * D.u₂) * (D.u₁ * D.r) := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (D.eps * D.u₂) * (D.u₁ * D.r) := by ring
  have hu1r_dvd_q : D.u₁ * D.r ∣ q := dvd_trans (dvd_mul_left _ _) (dvd_of_eq hq_split.symm)
  let pv : ℤ := ((u : ZMod q).val : ℤ)
  let p'v : ℤ := ((v : ZMod q).val : ℤ)
  have hq1 : ((u : ZMod q) + 1) = ((v : ZMod q) + 1) * (k : ZMod q) := by
    have hsc := zmod_scale hq_split (c : ℤ) ((c' : ℤ) * k) (by simpa using h1)
    have hsc' : (D.eps * D.u₂ : ZMod q) * (c : ZMod q) =
        ((D.eps * D.u₂ : ZMod q) * (c' : ZMod q)) * (k : ZMod q) := by
      simpa [Nat.cast_mul, mul_assoc] using hsc
    rw [hc, hc', hsc']
  have hq2 : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (((v⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) * (k : ZMod q) := by
    have hsc := zmod_scale hq_split (d : ℤ) ((d' : ℤ) * k) (by simpa using h2)
    have hsc' : (D.eps * D.u₂ : ZMod q) * (d : ZMod q) =
        ((D.eps * D.u₂ : ZMod q) * (d' : ZMod q)) * (k : ZMod q) := by
      simpa [Nat.cast_mul, mul_assoc] using hsc
    rw [hd, hd', hsc']
  have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hvinv : (v : ZMod q) * ((v⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hpp'_u1r : pv ≡ p'v [ZMOD ((D.u₁ * D.r : ℕ) : ℤ)] := by
    have hm := congrArg (fun x => (u : ZMod q) * (v : ZMod q) * x) hq2
    have hdiff0 : ((u : ZMod q) - (v : ZMod q)) * ((u : ZMod q) + 1) = 0 := by
      linear_combination -hm + (v : ZMod q) * huinv - (u : ZMod q) * (k : ZMod q) * hvinv + (u : ZMod q) * hq1
    rw [hc] at hdiff0
    have hcast : ((pv - p'v : ℤ) : ZMod q) * (((D.eps * D.u₂ : ℕ) : ZMod q) * (c : ZMod q)) = 0 := by
      simpa [pv, p'v, Nat.cast_mul, ZMod.natCast_zmod_val] using hdiff0
    have hdvd := zmod_cancel_coprime_mul (Nat.mul_pos heps_pos D.hu₂_pos) hq_split hcc _ hcast
    rw [Int.modEq_iff_dvd]; convert dvd_neg.mpr hdvd using 1; ring
  have hmod_eu1 : ∀ w : (ZMod q)ˣ, Nat.gcd ((w : ZMod q) - 1).val q = D.eps * D.u₁ →
      ((w : ZMod q).val : ℤ) ≡ 1 [ZMOD ((D.eps * D.u₁ : ℕ) : ℤ)] := by
    intro w hgw
    have hd1 : D.eps * D.u₁ ∣ ((w : ZMod q) - 1).val := hgw ▸ Nat.gcd_dvd_left _ _
    have hq1' : D.eps * D.u₁ ∣ q := hgw ▸ Nat.gcd_dvd_right _ _
    have hcast : ((((w : ZMod q).val : ℤ) - 1 : ℤ) : ZMod q) = ((((w : ZMod q) - 1).val : ℤ) : ZMod q) := by simp
    have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
    have hsub : ((D.eps * D.u₁ : ℕ) : ℤ) ∣ (((w : ZMod q).val : ℤ) - 1) := by
      have := dvd_sub (Int.natCast_dvd_natCast.mpr hd1) ((Int.natCast_dvd_natCast.mpr hq1').trans hqd)
      simpa using this
    rw [Int.modEq_iff_dvd]; convert dvd_neg.mpr hsub using 1; ring
  have hmod_eu2 : ∀ w : (ZMod q)ˣ, Nat.gcd ((w : ZMod q) + 1).val q = D.eps * D.u₂ →
      ((w : ZMod q).val : ℤ) ≡ -1 [ZMOD ((D.eps * D.u₂ : ℕ) : ℤ)] := by
    intro w hgw
    have hd2 : D.eps * D.u₂ ∣ ((w : ZMod q) + 1).val := hgw ▸ Nat.gcd_dvd_left _ _
    have hq2' : D.eps * D.u₂ ∣ q := hgw ▸ Nat.gcd_dvd_right _ _
    have hcast : ((((w : ZMod q).val : ℤ) + 1 : ℤ) : ZMod q) = ((((w : ZMod q) + 1).val : ℤ) : ZMod q) := by simp
    have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
    have hsub : ((D.eps * D.u₂ : ℕ) : ℤ) ∣ (((w : ZMod q).val : ℤ) + 1) := by
      have := dvd_sub (Int.natCast_dvd_natCast.mpr hd2) ((Int.natCast_dvd_natCast.mpr hq2').trans hqd)
      simpa using this
    rw [Int.modEq_iff_dvd]; convert dvd_neg.mpr hsub using 1; ring
  have hp_eu1 : pv ≡ 1 [ZMOD ((D.eps * D.u₁ : ℕ) : ℤ)] := hmod_eu1 u hdu1
  have hp'_eu1 : p'v ≡ 1 [ZMOD ((D.eps * D.u₁ : ℕ) : ℤ)] := hmod_eu1 v hdv1
  have hp_eu2 : pv ≡ -1 [ZMOD ((D.eps * D.u₂ : ℕ) : ℤ)] := hmod_eu2 u hdu2
  have hp'_eu2 : p'v ≡ -1 [ZMOD ((D.eps * D.u₂ : ℕ) : ℤ)] := hmod_eu2 v hdv2
  have hk_mod_u1 : k ≡ 1 [ZMOD (D.u₁ : ℤ)] := by
    have hq_rel_Z : (q : ℤ) ∣ ((pv + 1) - (p'v + 1) * k) := by
      have hcast : (((pv + 1) - (p'v + 1) * k : ℤ) : ZMod q) = 0 := by
        simp only [pv, p'v, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_one, ZMod.natCast_zmod_val]
        linear_combination hq1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
    have heu1_q : D.eps * D.u₁ ∣ q := hdu1 ▸ Nat.gcd_dvd_right _ _
    have h1_rel : ((D.eps * D.u₁ : ℕ) : ℤ) ∣ ((pv + 1) - (p'v + 1) * k) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr heu1_q) hq_rel_Z
    have h2_rel : ((D.eps * D.u₁ : ℕ) : ℤ) ∣ (2 * (1 - k)) := by
      have hmod1 : pv + 1 ≡ 2 [ZMOD ((D.eps * D.u₁ : ℕ) : ℤ)] := by simpa using hp_eu1.add_right 1
      have hmod2 : (p'v + 1) * k ≡ 2 * k [ZMOD ((D.eps * D.u₁ : ℕ) : ℤ)] :=
        (by simpa using hp'_eu1.add_right 1 : p'v + 1 ≡ 2 [ZMOD ((D.eps * D.u₁ : ℕ) : ℤ)]).mul_right k
      have hdiff := Int.modEq_iff_dvd.mp (hmod1.sub hmod2)
      have := dvd_add h1_rel hdiff
      convert this using 1; ring
    rw [Int.modEq_iff_dvd]
    by_cases heven : q % 2 = 0
    · have heps2 : D.eps = 2 := by rw [D.heps]; simp [heven]
      rw [heps2] at h2_rel
      have hnat : 2 * D.u₁ ∣ 2 * (1 - k).natAbs := by
        have h := Int.natCast_dvd.mp h2_rel
        rwa [Int.natAbs_mul] at h
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ((Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hnat))
    · have heps1 : D.eps = 1 := by rw [D.heps]; simp [heven]
      rw [heps1, one_mul] at h2_rel
      have hu1_odd : D.u₁ % 2 = 1 := by
        have hu1_q : D.u₁ ∣ q := ⟨D.eps * D.u₂ * D.r, by
          calc q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
            _ = D.u₁ * (D.eps * D.u₂ * D.r) := by ring⟩
        by_contra h0
        have h2q : 2 ∣ q := dvd_trans (by omega : 2 ∣ D.u₁) hu1_q
        omega
      have hnat : D.u₁ ∣ 2 * (1 - k).natAbs := by
        have h := Int.natCast_dvd.mp h2_rel
        rwa [Int.natAbs_mul] at h
      have hcop2 : Nat.Coprime D.u₁ 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hcop2.dvd_of_dvd_mul_left hnat))
  have h42 : ((D.u₁ * D.r : ℕ) : ℤ) ∣ ((D.eps * D.u₂ * c' : ℕ) : ℤ) * (k - 1) := by
    have hq_p1 : (q : ℤ) ∣ (pv + 1 - ((D.eps * D.u₂ * c : ℕ) : ℤ)) := by
      have hcast : ((pv + 1 - ((D.eps * D.u₂ * c : ℕ) : ℤ) : ℤ) : ZMod q) = 0 := by
        dsimp [pv]; push_cast; rw [ZMod.natCast_zmod_val, hc]; ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
    have hq_p'1 : (q : ℤ) ∣ (p'v + 1 - ((D.eps * D.u₂ * c' : ℕ) : ℤ)) := by
      have hcast : ((p'v + 1 - ((D.eps * D.u₂ * c' : ℕ) : ℤ) : ℤ) : ZMod q) = 0 := by
        dsimp [p'v]; push_cast; rw [ZMod.natCast_zmod_val, hc']; ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
    have hc_rel : ((D.u₁ * D.r : ℕ) : ℤ) ∣ ((c : ℤ) - (c' : ℤ) * k) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub ((c' : ℤ) * k) (c : ℤ) (D.u₁ * D.r)).mp (by simpa using h1.symm)
    have hu1r_sub : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (pv - p'v) := by
      have := Int.modEq_iff_dvd.mp hpp'_u1r; convert dvd_neg.mpr this using 1; ring
    have hu1r_q : ((D.u₁ * D.r : ℕ) : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hu1r_dvd_q
    have hident : ((D.eps * D.u₂ * c' : ℕ) : ℤ) * (k - 1) =
        (pv - p'v) - (pv + 1 - ((D.eps * D.u₂ * c : ℕ) : ℤ)) +
        (p'v + 1 - ((D.eps * D.u₂ * c' : ℕ) : ℤ)) -
        ((D.eps * D.u₂ : ℕ) : ℤ) * ((c : ℤ) - (c' : ℤ) * k) := by push_cast; ring
    rw [hident]
    exact dvd_sub (dvd_add (dvd_sub hu1r_sub (hu1r_q.trans hq_p1)) (hu1r_q.trans hq_p'1))
      (dvd_mul_of_dvd_right hc_rel _)
  have hq_dvd_pp'1 : (q : ℤ) ∣ (pv * p'v - 1) := by
    apply int_dvd_of_prime_pows q (pv * p'v - 1) hq_pos
    intro l hlp hlq
    have : Fact l.Prime := ⟨hlp⟩
    have hvq_split : padicValNat l q = padicValNat l D.eps + padicValNat l D.u₁ +
        padicValNat l D.u₂ + padicValNat l D.r := by
      have heu : 0 < D.eps * D.u₁ := Nat.mul_pos heps_pos D.hu₁_pos
      have heuu : 0 < D.eps * D.u₁ * D.u₂ := Nat.mul_pos heu D.hu₂_pos
      have hstep : padicValNat l q = padicValNat l (D.eps * D.u₁ * D.u₂ * D.r) :=
        congrArg (padicValNat l) D.hq_eq
      rw [hstep, padicValNat.mul heuu.ne' D.hr_pos.ne', padicValNat.mul heu.ne' D.hu₂_pos.ne',
        padicValNat.mul heps_pos.ne' D.hu₁_pos.ne']
    by_cases hl2 : l = 2
    · subst hl2
      have h2q : 2 ∣ q := hlq
      have heps2 : D.eps = 2 := by rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
      by_cases h4q : 4 ∣ q
      · by_cases h8q : 8 ∣ q
        · obtain ⟨h2u1, h4u1r, hu2_odd⟩ := h8 h8q
          have hv_eps : padicValNat 2 D.eps = 1 := by rw [heps2]; exact padicValNat.self (by norm_num)
          have hv_u2 : padicValNat 2 D.u₂ = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
          have hv_u1_pos : 1 ≤ padicValNat 2 D.u₁ := one_le_padicValNat_of_dvd D.hu₁_pos.ne' h2u1
          have hvq_eq : padicValNat 2 q = 1 + padicValNat 2 D.u₁ + padicValNat 2 D.r := by
            rw [hvq_split, hv_eps, hv_u2]; omega
          have hvq_ge3 : 3 ≤ padicValNat 2 q := (padicValNat_dvd_iff_le hq_pos.ne').mp
            ((show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ h8q)
          have hmin : min (padicValNat 2 D.u₁) (padicValNat 2 D.r) ≤ 1 := by
            by_contra hgt
            have h4_u1 : 4 ∣ D.u₁ := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸
              (padicValNat_dvd_iff_le D.hu₁_pos.ne').mpr (by omega)
            have h4_r : 4 ∣ D.r := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸
              (padicValNat_dvd_iff_le D.hr_pos.ne').mpr (by omega)
            have h1 := hk_mod_u1.of_dvd (Int.natCast_dvd_natCast.mpr h4_u1)
            have h2 := hk_u2r.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right h4_r D.u₂))
            have := Int.modEq_iff_dvd.mp (h1.symm.trans h2)
            simp at this
          by_cases hvr0 : padicValNat 2 D.r = 0
          · have hpow_dvd : 2 ^ padicValNat 2 q ∣ D.eps * D.u₁ := by
              have hv : padicValNat 2 q = padicValNat 2 (D.eps * D.u₁) := by
                rw [hvq_eq, hvr0, add_zero, padicValNat.mul heps_pos.ne' D.hu₁_pos.ne', hv_eps]
              rw [hv]; exact pow_padicValNat_dvd
            have h1 := hp_eu1.of_dvd (Int.natCast_dvd_natCast.mpr hpow_dvd)
            have h2 := hp'_eu1.of_dvd (Int.natCast_dvd_natCast.mpr hpow_dvd)
            have hmul := Int.modEq_iff_dvd.mp (by simpa using h1.mul h2)
            push_cast at hmul ⊢
            convert dvd_neg.mpr hmul using 1; ring
          · by_cases hvr1 : padicValNat 2 D.r = 1
            · let m := padicValNat 2 q
              have hm_eq : m - 1 = padicValNat 2 (D.eps * D.u₁) := by
                rw [padicValNat.mul heps_pos.ne' D.hu₁_pos.ne', hv_eps]; omega
              have hhalf : ∀ w : (ZMod q)ˣ, Nat.gcd ((w : ZMod q) - 1).val q = D.eps * D.u₁ →
                  ∃ t : ℤ, ((w : ZMod q).val : ℤ) - 1 = ((2 ^ (m - 1) : ℕ) : ℤ) * t ∧ ¬ ((2 : ℤ) ∣ t) := by
                intro w hgw
                have hdiv_hm : ((2 ^ (m - 1) : ℕ) : ℤ) ∣ (((w : ZMod q).val : ℤ) - 1) := by
                  have hpow : 2 ^ (m - 1) ∣ D.eps * D.u₁ := by rw [hm_eq]; exact pow_padicValNat_dvd
                  have hu1 := (hmod_eu1 w hgw).of_dvd (Int.natCast_dvd_natCast.mpr hpow)
                  convert dvd_neg.mpr (Int.modEq_iff_dvd.mp hu1) using 1; ring
                obtain ⟨t, ht⟩ := hdiv_hm
                refine ⟨t, ht, ?_⟩
                intro ⟨t0, ht0⟩
                have h2m_u : ((2 ^ m : ℕ) : ℤ) ∣ (((w : ZMod q).val : ℤ) - 1) := by
                  refine ⟨t0, ?_⟩
                  have hpow : (2 ^ m : ℕ) = 2 ^ (m - 1) * 2 := by
                    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
                  rw [ht, ht0, hpow]; push_cast; ring
                have h2m_q : 2 ^ m ∣ q := pow_padicValNat_dvd
                have hcast : ((((w : ZMod q).val : ℤ) - 1 : ℤ) : ZMod q) = ((((w : ZMod q) - 1).val : ℤ) : ZMod q) := by simp
                have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
                have h2m_val : 2 ^ m ∣ ((w : ZMod q) - 1).val := by
                  have hZ := dvd_add h2m_u ((Int.natCast_dvd_natCast.mpr h2m_q).trans hqd)
                  exact Int.natCast_dvd_natCast.mp (by simpa using hZ)
                have h2m_eu1 : 2 ^ m ∣ D.eps * D.u₁ := hgw ▸ Nat.dvd_gcd h2m_val h2m_q
                have hle := (padicValNat_dvd_iff_le (Nat.mul_pos heps_pos D.hu₁_pos).ne').mp h2m_eu1
                omega
              obtain ⟨tp, htp, htp_odd⟩ := hhalf u hdu1
              obtain ⟨tp', htp', htp'_odd⟩ := hhalf v hdv1
              have hsum_even : (2 : ℤ) ∣ (tp + tp') := by omega
              obtain ⟨w, hw⟩ := hsum_even
              have hpow_m : ((2 ^ m : ℕ) : ℤ) = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by
                have : (2 ^ m : ℕ) = 2 * 2 ^ (m - 1) := by
                  conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
                exact_mod_cast this
              have h2m_sq : ((2 ^ m : ℕ) : ℤ) ∣ ((2 ^ (m - 1) : ℕ) : ℤ) ^ 2 := by
                have : (2 ^ m : ℕ) ∣ (2 ^ (m - 1)) ^ 2 := by
                  rw [← pow_mul]; exact Nat.pow_dvd_pow 2 (by omega)
                exact_mod_cast this
              have hp_eq : pv = 1 + ((2 ^ (m - 1) : ℕ) : ℤ) * tp := by linarith
              have hp'_eq : p'v = 1 + ((2 ^ (m - 1) : ℕ) : ℤ) * tp' := by linarith
              have hident : pv * p'v - 1 =
                  ((2 ^ m : ℕ) : ℤ) * w + ((2 ^ (m - 1) : ℕ) : ℤ) ^ 2 * (tp * tp') := by
                rw [hp_eq, hp'_eq]
                calc (1 + ((2 ^ (m - 1) : ℕ) : ℤ) * tp) * (1 + ((2 ^ (m - 1) : ℕ) : ℤ) * tp') - 1
                    = ((2 ^ (m - 1) : ℕ) : ℤ) * (tp + tp') + ((2 ^ (m - 1) : ℕ) : ℤ) ^ 2 * (tp * tp') := by ring
                  _ = ((2 ^ (m - 1) : ℕ) : ℤ) * (2 * w) + ((2 ^ (m - 1) : ℕ) : ℤ) ^ 2 * (tp * tp') := by rw [hw]
                  _ = ((2 ^ m : ℕ) : ℤ) * w + ((2 ^ (m - 1) : ℕ) : ℤ) ^ 2 * (tp * tp') := by rw [hpow_m]; ring
              rw [hident]
              exact dvd_add (dvd_mul_right _ w) (dvd_mul_of_dvd_left h2m_sq _)
            · have hvr2 : 2 ≤ padicValNat 2 D.r := by omega
              have hvu1 : padicValNat 2 D.u₁ = 1 := by omega
              let m := padicValNat 2 q
              have hm_eq : m = padicValNat 2 D.r + 2 := by omega
              have h2mm1_dvd_u1r : 2 ^ (m - 1) ∣ D.u₁ * D.r := by
                rw [padicValNat_dvd_iff_le (Nat.mul_pos D.hu₁_pos D.hr_pos).ne',
                  padicValNat.mul D.hu₁_pos.ne' D.hr_pos.ne']; omega
              have h2mm1_dvd_q : 2 ^ (m - 1) ∣ q := dvd_trans h2mm1_dvd_u1r hu1r_dvd_q
              have hpp'_m1 := hpp'_u1r.of_dvd (Int.natCast_dvd_natCast.mpr h2mm1_dvd_u1r)
              have hq1_Z : (q : ℤ) ∣ ((pv + 1) - (p'v + 1) * k) := by
                have hcast : (((pv + 1) - (p'v + 1) * k : ℤ) : ZMod q) = 0 := by
                  simp only [pv, p'v, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
                    Int.cast_one, ZMod.natCast_zmod_val]
                  linear_combination hq1
                exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
              have hdiv_m1 : ((2 ^ (m - 1) : ℕ) : ℤ) ∣ (pv + 1) * (1 - k) := by
                have h1 := dvd_trans (Int.natCast_dvd_natCast.mpr h2mm1_dvd_q) hq1_Z
                have h2 : ((2 ^ (m - 1) : ℕ) : ℤ) ∣ (p'v - pv) := Int.modEq_iff_dvd.mp hpp'_m1
                have hident : (pv + 1) * (1 - k) = ((pv + 1) - (p'v + 1) * k) + (p'v - pv) * k := by ring
                rw [hident]; exact dvd_add h1 (dvd_mul_of_dvd_left h2 k)
              have h4_ndvd_p1 : ¬ ((4 : ℤ) ∣ (pv + 1)) := by
                intro h4
                have h4_val : 4 ∣ ((u : ZMod q) + 1).val := by
                  have hcast : ((pv + 1 : ℤ) : ZMod q) = ((((u : ZMod q) + 1).val : ℤ) : ZMod q) := by simp [pv]
                  have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
                  have h4qZ : (4 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr h4q
                  have := dvd_add h4 (h4qZ.trans hqd); exact Int.natCast_dvd_natCast.mp (by simpa using this)
                have h4_eu2 : 4 ∣ D.eps * D.u₂ := hdu2 ▸ Nat.dvd_gcd h4_val h4q
                rw [heps2] at h4_eu2; omega
              have h2_p1 : 2 ∣ (pv + 1).natAbs := by
                have h2_eu2 : 2 ∣ D.eps * D.u₂ := by rw [heps2]; exact dvd_mul_right 2 D.u₂
                have h2d := hp_eu2.of_dvd (Int.natCast_dvd_natCast.mpr h2_eu2)
                have h2Z : (2 : ℤ) ∣ (pv + 1) := by
                  have := Int.modEq_iff_dvd.mp h2d; convert dvd_neg.mpr this using 1; ring
                exact Int.natCast_dvd.mp h2Z
              obtain ⟨t, ht⟩ := h2_p1
              have ht_odd : t % 2 = 1 := by
                by_contra hev
                apply h4_ndvd_p1
                have h4n : 4 ∣ (pv + 1).natAbs := by rw [ht]; omega
                exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h4n)
              have h2r_k1 : ((2 ^ (padicValNat 2 D.r) : ℕ) : ℤ) ∣ (1 - k) := by
                have hnat : 2 * 2 ^ (padicValNat 2 D.r) ∣ 2 * (t * (1 - k).natAbs) := by
                  have h1 := Int.natCast_dvd.mp hdiv_m1
                  rw [Int.natAbs_mul, ht, mul_assoc] at h1
                  have hpow : 2 ^ (m - 1) = 2 * 2 ^ (padicValNat 2 D.r) := by
                    rw [show m - 1 = padicValNat 2 D.r + 1 by omega, pow_succ, mul_comm]
                  rwa [← hpow]
                have hdiv := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hnat
                have hcop : Nat.Coprime (2 ^ padicValNat 2 D.r) t :=
                  (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
                exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hcop.dvd_of_dvd_mul_left hdiv))
              have h4_1k : (4 : ℤ) ∣ (1 - k) :=
                dvd_trans (Int.natCast_dvd_natCast.mpr (by simpa using Nat.pow_dvd_pow 2 hvr2)) h2r_k1
              have h4_r : 4 ∣ D.r := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸
                (padicValNat_dvd_iff_le D.hr_pos.ne').mpr hvr2
              have h4_kp1 : (4 : ℤ) ∣ (k + 1) := by
                have := Int.modEq_iff_dvd.mp (hk_u2r.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right h4_r D.u₂)))
                convert dvd_neg.mpr this using 1; ring
              have h4_2 : (4 : ℤ) ∣ 2 := by have := dvd_add h4_1k h4_kp1; convert this using 1; ring
              omega
        · have hvq2 : padicValNat 2 q = 2 := by
            have hge := (padicValNat_dvd_iff_le hq_pos.ne').mp ((show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ h4q)
            have hlt : ¬ (3 ≤ padicValNat 2 q) := fun h => h8q ((padicValNat_dvd_iff_le hq_pos.ne').mpr h)
            omega
          rw [hvq2]
          have hu_odd : (u : ZMod q).val % 2 = 1 := by
            have hcop := ZMod.val_coe_unit_coprime u
            by_contra hev
            have h2g : 2 ∣ Nat.gcd (u : ZMod q).val q := Nat.dvd_gcd (by omega) h2q
            rw [hcop] at h2g; omega
          have h2u1_or_u2 : 2 ∣ D.u₁ ∨ 2 ∣ D.u₂ := by
            by_cases hm4 : (u : ZMod q).val % 4 = 1
            · left
              have hcast : ((pv - 1 : ℤ) : ZMod q) = ((((u : ZMod q) - 1).val : ℤ) : ZMod q) := by simp [pv]
              have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
              have h4_val : 4 ∣ ((u : ZMod q) - 1).val := by
                have h4Z : (4 : ℤ) ∣ (pv - 1) := by omega
                have := dvd_add h4Z ((Int.natCast_dvd_natCast.mpr h4q).trans hqd)
                exact Int.natCast_dvd_natCast.mp (by simpa using this)
              have h4_eu1 : 4 ∣ D.eps * D.u₁ := hdu1 ▸ Nat.dvd_gcd h4_val h4q
              rw [heps2] at h4_eu1; omega
            · right
              have hcast : ((pv + 1 : ℤ) : ZMod q) = ((((u : ZMod q) + 1).val : ℤ) : ZMod q) := by simp [pv]
              have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
              have h4_val : 4 ∣ ((u : ZMod q) + 1).val := by
                have h4Z : (4 : ℤ) ∣ (pv + 1) := by omega
                have := dvd_add h4Z ((Int.natCast_dvd_natCast.mpr h4q).trans hqd)
                exact Int.natCast_dvd_natCast.mp (by simpa using this)
              have h4_eu2 : 4 ∣ D.eps * D.u₂ := hdu2 ▸ Nat.dvd_gcd h4_val h4q
              rw [heps2] at h4_eu2; omega
          rcases h2u1_or_u2 with h2u1 | h2u2
          · have h4_eu1 : 4 ∣ D.eps * D.u₁ := by rw [heps2]; obtain ⟨t, ht⟩ := h2u1; exact ⟨t, by linarith⟩
            have h1 := hp_eu1.of_dvd (Int.natCast_dvd_natCast.mpr h4_eu1)
            have h2 := hp'_eu1.of_dvd (Int.natCast_dvd_natCast.mpr h4_eu1)
            have hmul := Int.modEq_iff_dvd.mp (by simpa using h1.mul h2)
            push_cast at hmul ⊢
            convert dvd_neg.mpr hmul using 1; ring
          · have h4_eu2 : 4 ∣ D.eps * D.u₂ := by rw [heps2]; obtain ⟨t, ht⟩ := h2u2; exact ⟨t, by linarith⟩
            have h1 := hp_eu2.of_dvd (Int.natCast_dvd_natCast.mpr h4_eu2)
            have h2 := hp'_eu2.of_dvd (Int.natCast_dvd_natCast.mpr h4_eu2)
            have hmul := Int.modEq_iff_dvd.mp (by simpa using h1.mul h2)
            push_cast at hmul ⊢
            convert dvd_neg.mpr hmul using 1; ring
      · have hvq1 : padicValNat 2 q = 1 := by
          have hge := one_le_padicValNat_of_dvd hq_pos.ne' h2q
          have hlt : ¬ (2 ≤ padicValNat 2 q) := fun h => h4q ((padicValNat_dvd_iff_le hq_pos.ne').mpr h)
          omega
        rw [hvq1, pow_one]
        have h2_eu1 : 2 ∣ D.eps * D.u₁ := by rw [heps2]; exact dvd_mul_right 2 D.u₁
        have h1 := hp_eu1.of_dvd (Int.natCast_dvd_natCast.mpr h2_eu1)
        have h2 := hp'_eu1.of_dvd (Int.natCast_dvd_natCast.mpr h2_eu1)
        have hmul := Int.modEq_iff_dvd.mp (by simpa using h1.mul h2)
        convert dvd_neg.mpr hmul using 1; ring
    · have hv_eps : padicValNat l D.eps = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro h; have heps_le : D.eps ≤ 2 := by rw [D.heps]; split_ifs <;> omega
        have hle := Nat.le_of_dvd heps_pos h; have h2l := hlp.two_le; omega
      by_cases hlu1 : l ∣ D.u₁
      · have hlu2 : ¬ l ∣ D.u₂ := fun h => hlp.not_dvd_one (D.hcop_u ▸ Nat.dvd_gcd hlu1 h)
        have hlr : ¬ l ∣ D.r := by
          intro hlr
          have h1 := hk_mod_u1.of_dvd (Int.natCast_dvd_natCast.mpr hlu1)
          have h2 := hk_u2r.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hlr D.u₂))
          have hl2' : (l : ℤ) ∣ 2 := by
            have := Int.modEq_iff_dvd.mp (h1.symm.trans h2); convert dvd_neg.mpr this using 1; ring
          have hl2_nat : l ∣ 2 := by exact_mod_cast hl2'
          have hle := Nat.le_of_dvd (by norm_num) hl2_nat
          have h2l := hlp.two_le; omega
        have hvq_eq : padicValNat l q = padicValNat l (D.eps * D.u₁) := by
          rw [hvq_split, padicValNat.mul heps_pos.ne' D.hu₁_pos.ne',
            padicValNat.eq_zero_of_not_dvd hlu2, padicValNat.eq_zero_of_not_dvd hlr]; omega
        rw [hvq_eq]
        have h1 := hp_eu1.of_dvd (Int.natCast_dvd_natCast.mpr (pow_padicValNat_dvd (p := l)))
        have h2 := hp'_eu1.of_dvd (Int.natCast_dvd_natCast.mpr (pow_padicValNat_dvd (p := l)))
        have hmul := Int.modEq_iff_dvd.mp (by simpa using h1.mul h2)
        push_cast at hmul ⊢
        convert dvd_neg.mpr hmul using 1; ring
      · have hv_u1 : padicValNat l D.u₁ = 0 := padicValNat.eq_zero_of_not_dvd hlu1
        by_cases hlr : l ∣ D.r
        · have hl_ndvd_c' : ¬ l ∣ c' := fun h =>
            hlp.not_dvd_one (hc'c ▸ Nat.dvd_gcd h (dvd_mul_of_dvd_right hlr D.u₁))
          have hl_ndvd_km1 : ¬ ((l : ℤ) ∣ (k - 1)) := by
            intro h
            have hkp1 : (l : ℤ) ∣ (k + 1) := by
              have := Int.modEq_iff_dvd.mp (hk_u2r.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hlr D.u₂)))
              convert dvd_neg.mpr this using 1; ring
            have hl_2 : (l : ℤ) ∣ 2 := by have := dvd_sub hkp1 h; convert this using 1; ring
            have hl_2_nat : l ∣ 2 := by exact_mod_cast hl_2
            have hle := Nat.le_of_dvd (by norm_num) hl_2_nat
            have h2l := hlp.two_le; omega
          have hcop_rest : Nat.Coprime (l ^ padicValNat l D.r) (D.eps * c' * (k - 1).natAbs) := by
            have hl_ndvd_eps : ¬ l ∣ D.eps := by
              intro h; have heps_le : D.eps ≤ 2 := by rw [D.heps]; split_ifs <;> omega
              have hle := Nat.le_of_dvd heps_pos h; have h2l := hlp.two_le; omega
            have hl_ndvd_km1_nat : ¬ l ∣ (k - 1).natAbs := fun h =>
              hl_ndvd_km1 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
            exact (((hlp.coprime_iff_not_dvd.mpr hl_ndvd_eps).mul_right
              (hlp.coprime_iff_not_dvd.mpr hl_ndvd_c')).mul_right
              (hlp.coprime_iff_not_dvd.mpr hl_ndvd_km1_nat)).pow_left _
          have hvr_dvd_u2 : l ^ padicValNat l D.r ∣ D.u₂ := by
            have h1 : l ^ padicValNat l D.r ∣ (D.eps * D.u₂ * c') * (k - 1).natAbs := by
              have hlr_u1r : l ^ padicValNat l D.r ∣ D.u₁ * D.r := dvd_mul_of_dvd_right pow_padicValNat_dvd D.u₁
              have hZ := dvd_trans (Int.natCast_dvd_natCast.mpr hlr_u1r) h42
              have hN := Int.natCast_dvd.mp hZ
              rwa [Int.natAbs_mul, Int.natAbs_natCast] at hN
            have h2 : l ^ padicValNat l D.r ∣ (D.eps * c' * (k - 1).natAbs) * D.u₂ := by
              convert h1 using 1; ring
            exact hcop_rest.dvd_of_dvd_mul_left h2
          have hvr_le_vu2 : padicValNat l D.r ≤ padicValNat l D.u₂ :=
            (padicValNat_dvd_iff_le D.hu₂_pos.ne').mp hvr_dvd_u2
          have hvq_eq : padicValNat l q = padicValNat l D.u₂ + padicValNat l D.r := by
            rw [hvq_split, hv_eps, hv_u1]; omega
          have hq_p : (q : ℤ) ∣ (pv - (((D.eps * D.u₂ * c : ℕ) : ℤ) - 1)) := by
            have hcast : ((pv - (((D.eps * D.u₂ * c : ℕ) : ℤ) - 1) : ℤ) : ZMod q) = 0 := by
              dsimp [pv]; push_cast; rw [ZMod.natCast_zmod_val]
              linear_combination hc
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
          have hq_p' : (q : ℤ) ∣ (p'v - (((D.eps * D.u₂ * c' : ℕ) : ℤ) - 1)) := by
            have hcast : ((p'v - (((D.eps * D.u₂ * c' : ℕ) : ℤ) - 1) : ℤ) : ZMod q) = 0 := by
              dsimp [p'v]; push_cast; rw [ZMod.natCast_zmod_val]
              linear_combination hc'
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
          have hlvq_q : ((l ^ padicValNat l q : ℕ) : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
          have hterm1 : ((l ^ padicValNat l q : ℕ) : ℤ) ∣ (((D.eps * D.u₂ : ℕ) : ℤ) ^ 2 * ((c : ℤ) * (c' : ℤ))) := by
            have hpow : l ^ padicValNat l q ∣ D.u₂ ^ 2 := by
              rw [hvq_eq]
              have hle : padicValNat l D.u₂ + padicValNat l D.r ≤ 2 * padicValNat l D.u₂ := by omega
              exact dvd_trans (Nat.pow_dvd_pow l hle) (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd pow_padicValNat_dvd 2)
            have hpow2 : l ^ padicValNat l q ∣ (D.eps * D.u₂) ^ 2 :=
              dvd_trans hpow (by rw [mul_pow]; exact dvd_mul_left _ _)
            exact dvd_mul_of_dvd_left (by exact_mod_cast hpow2) _
          have hterm2 : ((l ^ padicValNat l q : ℕ) : ℤ) ∣ (((D.eps * D.u₂ : ℕ) : ℤ) * ((c : ℤ) + (c' : ℤ))) := by
            have hr_cc' : (D.r : ℤ) ∣ ((c : ℤ) + (c' : ℤ)) := by
              have hc_r : (D.r : ℤ) ∣ ((c : ℤ) - (c' : ℤ) * k) :=
                dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left D.r D.u₁))
                  ((ZMod.intCast_eq_intCast_iff_dvd_sub ((c' : ℤ) * k) (c : ℤ) (D.u₁ * D.r)).mp (by simpa using h1.symm))
              have hk_r : (D.r : ℤ) ∣ (k + 1) := by
                have := Int.modEq_iff_dvd.mp (hk_u2r.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left D.r D.u₂)))
                convert dvd_neg.mpr this using 1; ring
              have hident : (c : ℤ) + (c' : ℤ) = ((c : ℤ) - (c' : ℤ) * k) + (c' : ℤ) * (k + 1) := by ring
              rw [hident]; exact dvd_add hc_r (dvd_mul_of_dvd_right hk_r _)
            have hpow : ((l ^ padicValNat l q : ℕ) : ℤ) ∣ (D.u₂ : ℤ) * ((c : ℤ) + (c' : ℤ)) := by
              rw [hvq_eq, pow_add]; push_cast
              exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd)
                (dvd_trans (Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd) hr_cc')
            have : ((D.eps * D.u₂ : ℕ) : ℤ) * ((c : ℤ) + (c' : ℤ)) =
                (D.eps : ℤ) * ((D.u₂ : ℤ) * ((c : ℤ) + (c' : ℤ))) := by push_cast; ring
            rw [this]; exact dvd_mul_of_dvd_right hpow _
          have hcore : ((l ^ padicValNat l q : ℕ) : ℤ) ∣
              ((((D.eps * D.u₂ * c : ℕ) : ℤ) - 1) * (((D.eps * D.u₂ * c' : ℕ) : ℤ) - 1) - 1) := by
            have hident : (((D.eps * D.u₂ * c : ℕ) : ℤ) - 1) * (((D.eps * D.u₂ * c' : ℕ) : ℤ) - 1) - 1 =
                ((D.eps * D.u₂ : ℕ) : ℤ) ^ 2 * ((c : ℤ) * (c' : ℤ)) -
                ((D.eps * D.u₂ : ℕ) : ℤ) * ((c : ℤ) + (c' : ℤ)) := by push_cast; ring
            rw [hident]; exact dvd_sub hterm1 hterm2
          set A : ℤ := ((D.eps * D.u₂ * c : ℕ) : ℤ) - 1
          set B : ℤ := ((D.eps * D.u₂ * c' : ℕ) : ℤ) - 1
          have hident2 : pv * p'v - 1 = (A * B - 1) + (pv - A) * p'v + A * (p'v - B) := by ring
          rw [hident2]
          exact dvd_add (dvd_add hcore (dvd_mul_of_dvd_left (hlvq_q.trans hq_p) _))
            (dvd_mul_of_dvd_right (hlvq_q.trans hq_p') _)
        · have hvq_eq : padicValNat l q = padicValNat l (D.eps * D.u₂) := by
            rw [hvq_split, padicValNat.mul heps_pos.ne' D.hu₂_pos.ne',
              hv_u1, padicValNat.eq_zero_of_not_dvd hlr]; omega
          rw [hvq_eq]
          have h1 := hp_eu2.of_dvd (Int.natCast_dvd_natCast.mpr (pow_padicValNat_dvd (p := l)))
          have h2 := hp'_eu2.of_dvd (Int.natCast_dvd_natCast.mpr (pow_padicValNat_dvd (p := l)))
          have hmul := Int.modEq_iff_dvd.mp (by simpa using h1.mul h2)
          push_cast at hmul ⊢
          convert dvd_neg.mpr hmul using 1; ring
  have hmul1 : (u : ZMod q) * (v : ZMod q) = 1 := by
    have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (pv * p'v) q).mpr hq_dvd_pp'1
    simpa [pv, p'v] using hcast.symm
  have huv1 : u * v = 1 := Units.ext (by simpa using hmul1)
  exact eq_inv_of_mul_eq_one_right huv1

/-- Master Case 2 theorem (Yamamoto 1980, Section 4). -/
theorem yamamoto_case2 {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p')
    (hcase2 : (∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ D.u₁) ∨
      (8 ∣ q ∧ 2 ∣ D.u₁ ∧ 4 ∣ D.u₁ * D.r ∧ D.u₂ % 2 = 1))
    (h8 : 8 ∣ q → 2 ∣ D.u₁ ∧ 4 ∣ D.u₁ * D.r ∧ D.u₂ % 2 = 1) :
    p' = p ∨ p' = -p ∨ p' = p⁻¹ ∨ p' = -p⁻¹ := by
  have heps_pos : 0 < D.eps := by rw [D.heps]; split_ifs <;> omega
  let M := D.u₁ * D.r
  have hM3 : 3 ≤ M := by
    rcases hcase2 with ⟨l, hlp, hl2, hlu1⟩ | ⟨_, _, h4u1r, _⟩
    · have hl3 : 3 ≤ l := by have := hlp.two_le; omega
      have hu1_3 : 3 ≤ D.u₁ := le_trans hl3 (Nat.le_of_dvd D.hu₁_pos hlu1)
      have := D.hr_pos; dsimp [M]; nlinarith
    · have hpos : 0 < M := Nat.mul_pos D.hu₁_pos D.hr_pos
      have := Nat.le_of_dvd hpos h4u1r; omega
  have : NeZero M := ⟨by omega⟩
  have hq_split : q = (D.eps * D.u₂) * M := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (D.eps * D.u₂) * M := by dsimp [M]; ring
  have hq_split1 : q = (D.eps * D.u₁) * (D.u₂ * D.r) := calc
    q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
    _ = (D.eps * D.u₁) * (D.u₂ * D.r) := by ring
  obtain ⟨a, b, a', b', c, d, c', d', ha, hb, ha', hb', hc, hd, hc', hd',
    hac, hbc, ha'c, hb'c, hcc, hdc, hc'c, hd'c⟩ := yamamoto_quotients D
  have hp_add : ((p : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p : ZMod q) + 1), hc]; push_cast; ring
  have hs_add : (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1), hd]; push_cast; ring
  have hp'_add : ((p' : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val ((p' : ZMod q) + 1), hc']; push_cast; ring
  have hs'_add : (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (d' : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1), hd']; push_cast; ring
  by_cases hu2r1 : D.u₂ * D.r = 1
  · left
    have hq_eu1 : q = D.eps * D.u₁ := calc
      q = (D.eps * D.u₁) * (D.u₂ * D.r) := hq_split1
      _ = D.eps * D.u₁ := by rw [hu2r1, mul_one]
    have hp1 : (p : ZMod q) = 1 := by
      have hd1 : Nat.gcd ((p : ZMod q) - 1).val q = q := D.hd₁.trans hq_eu1.symm
      have hq_val : q ∣ ((p : ZMod q) - 1).val := dvd_trans (dvd_of_eq hd1.symm) (Nat.gcd_dvd_left _ _)
      have hlt := ZMod.val_lt ((p : ZMod q) - 1)
      have hv0 : ((p : ZMod q) - 1).val = 0 := Nat.eq_zero_of_dvd_of_lt hq_val hlt
      have hz : ((p : ZMod q) - 1) = 0 := by rw [← ZMod.natCast_zmod_val ((p : ZMod q) - 1), hv0, Nat.cast_zero]
      exact sub_eq_zero.mp hz
    have hp'1 : (p' : ZMod q) = 1 := by
      have hd1' : Nat.gcd ((p' : ZMod q) - 1).val q = q := D.hd₁'.trans hq_eu1.symm
      have hq_val : q ∣ ((p' : ZMod q) - 1).val := dvd_trans (dvd_of_eq hd1'.symm) (Nat.gcd_dvd_left _ _)
      have hlt := ZMod.val_lt ((p' : ZMod q) - 1)
      have hv0 : ((p' : ZMod q) - 1).val = 0 := Nat.eq_zero_of_dvd_of_lt hq_val hlt
      have hz : ((p' : ZMod q) - 1) = 0 := by rw [← ZMod.natCast_zmod_val ((p' : ZMod q) - 1), hv0, Nat.cast_zero]
      exact sub_eq_zero.mp hz
    exact Units.ext (hp'1.trans hp1.symm)
  have hu2r2 : 2 ≤ D.u₂ * D.r := by have := Nat.mul_pos D.hu₂_pos D.hr_pos; omega
  obtain ⟨k, hk_u2r, hk_unit, hk_odd, hk_two⟩ :=
    exists_case2_k D.hu₁_pos D.hu₂_pos D.hr_pos D.hcop_u
  obtain ⟨uk, huk⟩ := hk_unit
  have hnot_ann : ∀ t : ℤ, ¬ ((D.u₂ * D.r : ℕ) ∣ t.natAbs) → ¬ (M ∣ t.natAbs) →
      (t : ZMod q) * ((p : ZMod q) - 1) ≠ 0 ∧ (t : ZMod q) * ((p : ZMod q) + 1) ≠ 0 := by
    intro t ht1 ht2
    constructor <;> intro h0
    · have hcast : ((t * (((p : ZMod q) - 1).val : ℤ) : ℤ) : ZMod q) = 0 := by simpa using h0
      have hdvd_q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
      have hnat : (D.eps * D.u₁) * (D.u₂ * D.r) ∣ (D.eps * D.u₁) * (t.natAbs * a) := by
        have h1 : q ∣ (t * (((p : ZMod q) - 1).val : ℤ)).natAbs := Int.natCast_dvd.mp hdvd_q
        rw [Int.natAbs_mul, Int.natAbs_natCast, ha] at h1
        rw [← hq_split1]; convert h1 using 1; ring
      have hdiv := (Nat.mul_dvd_mul_iff_left (Nat.mul_pos heps_pos D.hu₁_pos)).mp hnat
      exact ht1 (hac.symm.dvd_of_dvd_mul_right hdiv)
    · have hcast : ((t * (((p : ZMod q) + 1).val : ℤ) : ℤ) : ZMod q) = 0 := by simpa using h0
      have hdvd_q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
      have hnat : (D.eps * D.u₂) * M ∣ (D.eps * D.u₂) * (t.natAbs * c) := by
        have h1 : q ∣ (t * (((p : ZMod q) + 1).val : ℤ)).natAbs := Int.natCast_dvd.mp hdvd_q
        rw [Int.natAbs_mul, Int.natAbs_natCast, hc] at h1
        rw [← hq_split]; convert h1 using 1; ring
      have hdiv := (Nat.mul_dvd_mul_iff_left (Nat.mul_pos heps_pos D.hu₂_pos)).mp hnat
      exact ht2 (hcc.symm.dvd_of_dvd_mul_right hdiv)
  have h1_ok := hnot_ann 1
    (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
  have hk_ok := hnot_ann k
    (fun h => by
      have hZ : ((D.u₂ * D.r : ℕ) : ℤ) ∣ k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
      have h1 : ((D.u₂ * D.r : ℕ) : ℤ) ∣ (-1 : ℤ) := by
        have := dvd_add (Int.modEq_iff_dvd.mp hk_u2r) hZ; convert this using 1; ring
      have hnat := Int.natCast_dvd.mp h1
      have := Nat.le_of_dvd (by norm_num) hnat; omega)
    (fun h => by
      have hku : IsUnit (k : ZMod M) := ⟨uk, huk⟩
      have hcop := (ZMod.isUnit_iff_coprime k.natAbs M).mp (by
        rcases Int.natAbs_eq k with hpos | hneg
        · have hcast : (k.natAbs : ZMod M) = (k : ZMod M) := by
            have := congrArg (Int.cast : ℤ → ZMod M) hpos; simpa using this.symm
          rw [hcast]; exact hku
        · have hneg' : (k.natAbs : ZMod M) = -(k : ZMod M) := by
            have := congrArg (Int.cast : ℤ → ZMod M) hneg
            have h1 : (k : ZMod M) = -(k.natAbs : ZMod M) := by simpa using this
            exact neg_eq_iff_eq_neg.mp h1.symm
          rw [hneg']; exact hku.neg)
      have hM1 : M ∣ 1 := by
        have := Nat.dvd_gcd h (dvd_refl M)
        rwa [hcop] at this
      have := Nat.le_of_dvd (by norm_num) hM1; omega)
  have hI1 := D.hI ((1 : ℤ) : ZMod q) h1_ok.1 h1_ok.2
  have hIk := D.hI ((k : ℤ) : ZMod q) hk_ok.1 hk_ok.2
  have hcancel_u2r : ∀ (t : ℕ),
      Real.cot (Real.pi * (t : ℝ) / ((D.u₂ * D.r : ℕ) : ℝ)) +
      Real.cot (Real.pi * ((k : ℝ) * (t : ℝ)) / ((D.u₂ * D.r : ℕ) : ℝ)) = 0 := by
    intro t
    have hu2R : (D.u₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hu₂_pos.ne'
    have hrR : (D.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hr_pos.ne'
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hk_u2r
    have hk_eq : k = -1 - ((D.u₂ * D.r : ℕ) : ℤ) * w := by linarith
    have harg : Real.pi * ((k : ℝ) * (t : ℝ)) / ((D.u₂ * D.r : ℕ) : ℝ) =
        -(Real.pi * (t : ℝ) / ((D.u₂ * D.r : ℕ) : ℝ)) + (-(w * (t : ℤ)) : ℤ) * Real.pi := by
      rw [hk_eq]; push_cast; field_simp [hu2R, hrR]; ring
    rw [harg, cot_real_add_int_mul_pi, cot_real_neg, add_neg_cancel]
  have hsum_I := congrArg₂ (· + ·) hI1 hIk
  rw [yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p ha hb hc hd 1,
      yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p ha hb hc hd k,
      yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p' ha' hb' hc' hd' 1,
      yamamotoI_eq_cot_reduced D.eps D.u₁ D.u₂ D.r heps_pos D.hu₁_pos D.hu₂_pos D.hq_eq p' ha' hb' hc' hd' k] at hsum_I
  simp only [Int.cast_one, one_mul, Int.cast_natCast] at hsum_I
  have h41_real :
      Real.cot (Real.pi * (c : ℝ) / (M : ℝ)) + Real.cot (Real.pi * (d : ℝ) / (M : ℝ)) +
      Real.cot (Real.pi * ((k : ℝ) * (c : ℝ)) / (M : ℝ)) + Real.cot (Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) =
      Real.cot (Real.pi * (c' : ℝ) / (M : ℝ)) + Real.cot (Real.pi * (d' : ℝ) / (M : ℝ)) +
      Real.cot (Real.pi * ((k : ℝ) * (c' : ℝ)) / (M : ℝ)) + Real.cot (Real.pi * ((k : ℝ) * (d' : ℝ)) / (M : ℝ)) := by
    have hca := hcancel_u2r a; have hcb := hcancel_u2r b
    have hca' := hcancel_u2r a'; have hcb' := hcancel_u2r b'
    dsimp [M]
    linear_combination -hsum_I + hca + hcb - hca' - hcb'
  let uc : (ZMod M)ˣ := ZMod.unitOfCoprime c hcc
  let ud : (ZMod M)ˣ := ZMod.unitOfCoprime d hdc
  let uc' : (ZMod M)ˣ := ZMod.unitOfCoprime c' hc'c
  let ud' : (ZMod M)ˣ := ZMod.unitOfCoprime d' hd'c
  have hcot_eq : cotZ M uc + cotZ M ud + cotZ M (uc * uk) + cotZ M (ud * uk) =
      cotZ M uc' + cotZ M ud' + cotZ M (uc' * uk) + cotZ M (ud' * uk) := by
    have hrew1 : ∀ (t : ℕ) (ht : Nat.Coprime t M),
        Real.cot (Real.pi * (t : ℝ) / (M : ℝ)) = cotZ M (ZMod.unitOfCoprime t ht) := by
      intro t ht
      simpa using cot_div_eq_of_int_modEq (m := M) (t : ℤ) (ZMod.unitOfCoprime t ht) (by simp [ZMod.unitOfCoprime])
    have hrewk : ∀ (t : ℕ) (ht : Nat.Coprime t M),
        Real.cot (Real.pi * ((k : ℝ) * (t : ℝ)) / (M : ℝ)) = cotZ M (ZMod.unitOfCoprime t ht * uk) := by
      intro t ht
      have hmod : ((k * (t : ℤ) : ℤ) : ZMod M) = ((ZMod.unitOfCoprime t ht * uk : (ZMod M)ˣ) : ZMod M) := by
        simp [ZMod.unitOfCoprime, huk, mul_comm]
      have h := cot_div_eq_of_int_modEq (m := M) (k * (t : ℤ)) (ZMod.unitOfCoprime t ht * uk) hmod
      simpa [Int.cast_mul, Int.cast_natCast] using h
    rw [hrew1 c hcc, hrew1 d hdc, hrewk c hcc, hrewk d hdc,
        hrew1 c' hc'c, hrew1 d' hd'c, hrewk c' hc'c, hrewk d' hd'c] at h41_real
    exact h41_real
  have hmatch_cd : ∀ (u v : (ZMod q)ˣ) (xu xv : ℕ),
      ((u : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (xu : ZMod q) →
      ((v : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (xv : ZMod q) →
      (xu : ZMod M) = (xv : ZMod M) → u = v := by
    intro u v xu xv hu hv hmod
    have hsc := zmod_scale hq_split (xu : ℤ) (xv : ℤ) (by simpa using hmod)
    have hsc' : (D.eps * D.u₂ : ZMod q) * (xu : ZMod q) = (D.eps * D.u₂ : ZMod q) * (xv : ZMod q) := by
      simpa [Nat.cast_mul] using hsc
    ext; linear_combination hu - hv + hsc'
  have ueq : ∀ {x y : ℕ} {hx : Nat.Coprime x M} {hy : Nat.Coprime y M},
      ZMod.unitOfCoprime x hx = ZMod.unitOfCoprime y hy → (x : ZMod M) = (y : ZMod M) := by
    intro x y hx hy h; simpa [ZMod.unitOfCoprime] using congrArg Units.val h
  have uneg : ∀ {x y : ℕ} {hx : Nat.Coprime x M} {hy : Nat.Coprime y M},
      ZMod.unitOfCoprime x hx = -ZMod.unitOfCoprime y hy → (x : ZMod M) = -(y : ZMod M) := by
    intro x y hx hy h; simpa [ZMod.unitOfCoprime] using congrArg Units.val h
  have umulk : ∀ {x y : ℕ} {hx : Nat.Coprime x M} {hy : Nat.Coprime y M},
      ZMod.unitOfCoprime x hx = ZMod.unitOfCoprime y hy * uk →
      (x : ZMod M) = (y : ZMod M) * (k : ZMod M) := by
    intro x y hx hy h; simpa [ZMod.unitOfCoprime, huk] using congrArg Units.val h
  have uneg_mulk : ∀ {x y : ℕ} {hx : Nat.Coprime x M} {hy : Nat.Coprime y M},
      ZMod.unitOfCoprime x hx = -(ZMod.unitOfCoprime y hy * uk) →
      (x : ZMod M) = -((y : ZMod M) * (k : ZMod M)) := by
    intro x y hx hy h; simpa [ZMod.unitOfCoprime, huk] using congrArg Units.val h
  by_cases hhit_easy : uc = uc' ∨ uc = ud' ∨ ud = uc' ∨ ud = ud'
  · rcases hhit_easy with h | h | h | h
    · left; exact (hmatch_cd p p' c c' hp_add hp'_add (ueq h)).symm
    · right; right; left
      have h1 := hmatch_cd p p'⁻¹ c d' hp_add hs'_add (ueq h)
      simpa using congrArg Inv.inv h1.symm
    · right; right; left
      exact (hmatch_cd p⁻¹ p' d c' hs_add hp'_add (ueq h)).symm
    · left
      exact inv_injective (hmatch_cd p⁻¹ p'⁻¹ d d' hs_add hs'_add (ueq h)).symm
  push Not at hhit_easy
  rcases hhit_easy with ⟨hncc, hncd, hndc, hndd⟩
  have hne_cd : uc ≠ -ud := fun h => case2_lem3_part1 D hcase2 hp_add hs_add hcc (uneg h)
  have hne_cd' : uc' ≠ -ud' := fun h => case2_lem3_part1 D hcase2 hp'_add hs'_add hc'c (uneg h)
  have hne_cdk : uc * uk ≠ -(ud * uk) := fun h => hne_cd (mul_right_cancel (by simpa [neg_mul] using h))
  have hne_cd'k : uc' * uk ≠ -(ud' * uk) := fun h => hne_cd' (mul_right_cancel (by simpa [neg_mul] using h))
  have huk_ne_neg1 : uk ≠ -1 := by
    intro h
    have hk_mod : k ≡ -1 [ZMOD (M : ℤ)] := by
      have hcast : (k : ZMod M) = (-1 : ZMod M) := by simpa [huk] using congrArg Units.val h
      have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub k (-1) M).mp (by simpa using hcast)
      rw [Int.modEq_iff_dvd]; exact hdvd
    rcases hcase2 with ⟨l, hlp, hl2, hlu1⟩ | ⟨_, h2u1, h4u1r, _⟩
    · exact hk_odd l hlp hl2 hlu1 (hk_mod.of_dvd (Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd))
    · exact hk_two h2u1 h4u1r (hk_mod.of_dvd (Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd))
  have hne_neg_mulk : ∀ x : (ZMod M)ˣ, x ≠ -(x * uk) := by
    intro x h
    have : x * 1 = x * (-uk) := by simpa [mul_neg] using h
    exact huk_ne_neg1 (neg_eq_iff_eq_neg.mp (mul_left_cancel this).symm)
  have hp_add_inv : (((p⁻¹⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c : ZMod q) := by
    rw [inv_inv]; exact hp_add
  have hp'_add_inv : (((p'⁻¹⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = (D.eps * D.u₂ : ZMod q) * (c' : ZMod q) := by
    rw [inv_inv]; exact hp'_add
  have hd1_pinv : Nat.gcd (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1).val q = D.eps * D.u₁ :=
    (hgcd_inv_sub_eq p).trans D.hd₁
  have hd1_p'inv : Nat.gcd (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) - 1).val q = D.eps * D.u₁ :=
    (hgcd_inv_sub_eq p').trans D.hd₁'
  have hd2_p'inv : Nat.gcd (((p'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1).val q = D.eps * D.u₂ :=
    (hgcd_inv_add_eq p').trans D.hd₂'
  have hhit_c := cot_four_mem_right hM3 hcot_eq uc (Or.inl rfl)
  have huc_cases : uc = -(ud * uk) ∨ uc = uc' * uk ∨ uc = ud' * uk := by
    rcases hhit_c with h | h | h | h | h | h | h | h
    · exact False.elim (unit_ne_neg_self hM3 uc h)
    · exact False.elim (hne_cd (by rw [h, neg_neg]))
    · exact False.elim (hne_neg_mulk uc (by rw [h, neg_neg]))
    · exact Or.inl (by rw [h, neg_neg])
    · exact False.elim (hncc h.symm)
    · exact False.elim (hncd h.symm)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  rcases huc_cases with hc_ndk | hc_c'k | hc_d'k
  · -- Branch 1: uc = -(ud * uk)
    have hrem : cotZ M ud + cotZ M (uc * uk) =
        cotZ M uc' + cotZ M ud' + cotZ M (uc' * uk) + cotZ M (ud' * uk) := by
      have h0 : cotZ M uc + cotZ M (ud * uk) = 0 := by rw [hc_ndk, cotZ_neg hM3]; ring
      linarith
    by_cases hd_nck : ud = -(uc * uk)
    · have hrhs0 : cotZ M uc' + cotZ M ud' = cotZ M (-(uc' * uk)) + cotZ M (-(ud' * uk)) := by
        have h0 : cotZ M ud + cotZ M (uc * uk) = 0 := by rw [hd_nck, cotZ_neg hM3]; ring
        rw [cotZ_neg hM3, cotZ_neg hM3]; linarith
      have hne_rhs : -(uc' * uk) ≠ -(-(ud' * uk)) := fun h =>
        hne_cd'k (neg_eq_iff_eq_neg.mp (by rwa [neg_neg] at h))
      rcases cotZ_two_eq_two hM3 hrhs0 hne_cd' hne_rhs with ⟨h1, _⟩ | ⟨hc'_nd'k, _⟩
      · exact False.elim (hne_neg_mulk uc' h1)
      · rcases case2_caseA D hcase2 hp_add hs_add hp'_add hs'_add hcc hc'c hk_u2r hk_odd hk_two
            (uneg_mulk hc_ndk) (uneg_mulk hd_nck) (uneg_mulk hc'_nd'k) with rfl | rfl
        · left; rfl
        · right; right; left; rfl
    · have hhit_c' := cot_two_eq_four_rhs_mem hM3 hrem uc' (Or.inl rfl)
      have hc'_cases : uc' = -(ud' * uk) ∨ uc' = uc * uk := by
        rcases hhit_c' with h | h | h | h | h | h
        · exact False.elim (unit_ne_neg_self hM3 uc' h)
        · exact False.elim (hne_cd' (by rw [h, neg_neg]))
        · exact False.elim (hne_neg_mulk uc' (by rw [h, neg_neg]))
        · exact Or.inl (by rw [h, neg_neg])
        · exact False.elim (hndc h)
        · exact Or.inr h.symm
      rcases hc'_cases with hc'_nd'k | hc'_ck
      · have h22 : cotZ M ud + cotZ M (uc * uk) = cotZ M ud' + cotZ M (uc' * uk) := by
          have h0 : cotZ M uc' + cotZ M (ud' * uk) = 0 := by rw [hc'_nd'k, cotZ_neg hM3]; ring
          linarith
        have hd'_nc'k : ud' ≠ -(uc' * uk) := by
          intro h
          have hr0 : cotZ M ud' + cotZ M (uc' * uk) = 0 := by rw [h, cotZ_neg hM3]; ring
          have hl0 : cotZ M ud = cotZ M (-(uc * uk)) := by rw [cotZ_neg hM3]; linarith
          exact hd_nck (cotZ_injective hM3 hl0)
        rcases cotZ_two_eq_two hM3 h22 hd_nck hd'_nc'k with ⟨hdd', _⟩ | ⟨hd_c'k, _⟩
        · exact False.elim (hndd hdd')
        · exact False.elim (case2_caseB D hcase2 D.hd₁ hp_add hs_add hp'_add hs'_add hcc hc'c hk_two
            (uneg_mulk hc_ndk) (uneg_mulk hc'_nd'k) (umulk hd_c'k))
      · have h13 : cotZ M ud + cotZ M (-(ud' * uk)) = cotZ M ud' + cotZ M (uc' * uk) := by
          have h0 : cotZ M uc' = cotZ M (uc * uk) := congrArg (cotZ M) hc'_ck
          rw [cotZ_neg hM3]; linarith
        by_cases hd_d'k : ud = ud' * uk
        · have hd'_nc'k : ud' = -(uc' * uk) := by
            have h0 : cotZ M ud' + cotZ M (uc' * uk) = 0 := by
              have h1 : cotZ M ud = cotZ M (ud' * uk) := congrArg (cotZ M) hd_d'k
              rw [cotZ_neg hM3] at h13; linarith
            exact cotZ_injective hM3 (by rw [cotZ_neg hM3]; linarith)
          exact False.elim (case2_caseB D hcase2 D.hd₁ hp_add hs_add hs'_add hp'_add_inv hcc hd'c hk_two
            (uneg_mulk hc_ndk) (uneg_mulk hd'_nc'k) (umulk hd_d'k))
        · have hne_l : ud ≠ -(-(ud' * uk)) := by rwa [neg_neg]
          have hne_r : ud' ≠ -(uc' * uk) := fun h => hd_d'k (by
            have h0 : cotZ M ud' + cotZ M (uc' * uk) = 0 := by rw [h, cotZ_neg hM3]; ring
            have : cotZ M ud = cotZ M (ud' * uk) := by rw [cotZ_neg hM3] at h13; linarith
            exact cotZ_injective hM3 this)
          rcases cotZ_two_eq_two hM3 h13 hne_l hne_r with ⟨hdd', _⟩ | ⟨_, hbad⟩
          · exact False.elim (hndd hdd')
          · exact False.elim (hne_neg_mulk ud' hbad.symm)
  · -- Branch 2: uc = uc' * uk
    have h33 : cotZ M ud + cotZ M (uc * uk) + cotZ M (ud * uk) =
        cotZ M uc' + cotZ M ud' + cotZ M (ud' * uk) := by
      have h0 : cotZ M uc = cotZ M (uc' * uk) := congrArg (cotZ M) hc_c'k
      linarith
    have hhit_d := cot_three_mem_right hM3 h33 ud (Or.inl rfl)
    have hud_cases : ud = -(uc * uk) ∨ ud = ud' * uk := by
      rcases hhit_d with h | h | h | h | h | h
      · exact False.elim (unit_ne_neg_self hM3 ud h)
      · exact Or.inl (by rw [h, neg_neg])
      · exact False.elim (hne_neg_mulk ud (by rw [h, neg_neg]))
      · exact False.elim (hndc h.symm)
      · exact False.elim (hndd h.symm)
      · exact Or.inr h.symm
    rcases hud_cases with hd_nck | hd_d'k
    · have h22 : cotZ M (ud * uk) + cotZ M (-(ud' * uk)) = cotZ M uc' + cotZ M ud' := by
        have h0 : cotZ M ud + cotZ M (uc * uk) = 0 := by rw [hd_nck, cotZ_neg hM3]; ring
        rw [cotZ_neg hM3]; linarith
      have hne_l : ud * uk ≠ -(-(ud' * uk)) := by
        rw [neg_neg]; intro h; exact hndd (mul_right_cancel h)
      rcases cotZ_two_eq_two hM3 h22 hne_l hne_cd' with ⟨_, hbad⟩ | ⟨_, hc'_nd'k⟩
      · exact False.elim (hne_neg_mulk ud' hbad.symm)
      · exact False.elim (case2_caseB D hcase2 hd1_pinv hs_add hp_add_inv hp'_add hs'_add hdc hc'c hk_two
          (uneg_mulk hd_nck) (uneg_mulk hc'_nd'k.symm) (umulk hc_c'k))
    · right; right; left
      exact case2_caseCD D h8 D.hd₁ D.hd₂ D.hd₁' D.hd₂' hp_add hs_add hp'_add hs'_add hcc hc'c hk_u2r
        (umulk hc_c'k) (umulk hd_d'k)
  · -- Branch 3: uc = ud' * uk
    have h33 : cotZ M ud + cotZ M (uc * uk) + cotZ M (ud * uk) =
        cotZ M uc' + cotZ M ud' + cotZ M (uc' * uk) := by
      have h0 : cotZ M uc = cotZ M (ud' * uk) := congrArg (cotZ M) hc_d'k
      linarith
    have hhit_d := cot_three_mem_right hM3 h33 ud (Or.inl rfl)
    have hud_cases : ud = -(uc * uk) ∨ ud = uc' * uk := by
      rcases hhit_d with h | h | h | h | h | h
      · exact False.elim (unit_ne_neg_self hM3 ud h)
      · exact Or.inl (by rw [h, neg_neg])
      · exact False.elim (hne_neg_mulk ud (by rw [h, neg_neg]))
      · exact False.elim (hndc h.symm)
      · exact False.elim (hndd h.symm)
      · exact Or.inr h.symm
    rcases hud_cases with hd_nck | hd_c'k
    · have h22 : cotZ M (ud * uk) + cotZ M (-(uc' * uk)) = cotZ M uc' + cotZ M ud' := by
        have h0 : cotZ M ud + cotZ M (uc * uk) = 0 := by rw [hd_nck, cotZ_neg hM3]; ring
        rw [cotZ_neg hM3]; linarith
      have hne_l : ud * uk ≠ -(-(uc' * uk)) := by
        rw [neg_neg]; intro h; exact hndc (mul_right_cancel h)
      rcases cotZ_two_eq_two hM3 h22 hne_l hne_cd' with ⟨_, hd'_nc'k⟩ | ⟨_, hbad⟩
      · exact False.elim (case2_caseB D hcase2 hd1_pinv hs_add hp_add_inv hs'_add hp'_add_inv hdc hd'c hk_two
          (uneg_mulk hd_nck) (uneg_mulk hd'_nc'k.symm) (umulk hc_d'k))
      · exact False.elim (hne_neg_mulk uc' hbad.symm)
    · left
      have h1 := case2_caseCD D h8 D.hd₁ D.hd₂ hd1_p'inv hd2_p'inv hp_add hs_add hs'_add hp'_add_inv hcc hd'c hk_u2r
        (umulk hc_d'k) (umulk hd_c'k)
      exact inv_injective h1

/-! ### 3. Symmetry `p ↦ -p`, Exhaustive Split, and Master 3-Dimensional Uniqueness -/

/-- Replacing `(p, p')` by `(-p, -p')` preserves `yamamotoI` and swaps `u₁ ↔ u₂`. -/
private lemma yamamoto_data_neg {q : ℕ} [NeZero q] {p p' : (ZMod q)ˣ} (D : YamamotoData q p p') :
    ∃ D' : YamamotoData q (-p) (-p'),
      D'.eps = D.eps ∧ D'.u₁ = D.u₂ ∧ D'.u₂ = D.u₁ ∧ D'.r = D.r := by
  have hgcd_neg : ∀ x : ZMod q, Nat.gcd (-x).val q = Nat.gcd x.val q := by
    intro x
    apply annihilator_eq_imp_gcd_eq
    intro k
    rw [mul_neg, neg_eq_zero]
  have hsub_neg : ∀ u : (ZMod q)ˣ, ((-u : (ZMod q)ˣ) : ZMod q) - 1 = -((u : ZMod q) + 1) := by
    intro u; simp; ring
  have hadd_neg : ∀ u : (ZMod q)ˣ, ((-u : (ZMod q)ˣ) : ZMod q) + 1 = -((u : ZMod q) - 1) := by
    intro u; simp; ring
  have hd1 : Nat.gcd (((-p : (ZMod q)ˣ) : ZMod q) - 1).val q = D.eps * D.u₂ := by
    rw [hsub_neg, hgcd_neg, D.hd₂]
  have hd2 : Nat.gcd (((-p : (ZMod q)ˣ) : ZMod q) + 1).val q = D.eps * D.u₁ := by
    rw [hadd_neg, hgcd_neg, D.hd₁]
  have hd1' : Nat.gcd (((-p' : (ZMod q)ˣ) : ZMod q) - 1).val q = D.eps * D.u₂ := by
    rw [hsub_neg, hgcd_neg, D.hd₂']
  have hd2' : Nat.gcd (((-p' : (ZMod q)ˣ) : ZMod q) + 1).val q = D.eps * D.u₁ := by
    rw [hadd_neg, hgcd_neg, D.hd₁']
  have hI_neg : ∀ u : (ZMod q)ˣ, ∀ k : ZMod q,
      k * ((u : ZMod q) - 1) ≠ 0 → k * ((u : ZMod q) + 1) ≠ 0 →
      yamamotoI (-u) k = yamamotoI u k := by
    intro u k hm hp
    have hcot_neg : ∀ x : ZMod q, x ≠ 0 →
        Real.cot (Real.pi * ((-x).val : ℝ) / (q : ℝ)) = -Real.cot (Real.pi * (x.val : ℝ) / (q : ℝ)) := by
      intro x hx
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      have hx_lt : x.val < q := ZMod.val_lt x
      have hx_pos : 0 < x.val := by
        by_contra h0
        have hv0 : x.val = 0 := by omega
        exact hx (by rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero])
      have hval : (-x).val = q - x.val := by
        have hcast : ((q - x.val : ℕ) : ZMod q) = -x := by
          rw [Nat.cast_sub hx_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [hval, Nat.cast_sub hx_lt.le]
      have harg : Real.pi * ((q : ℝ) - (x.val : ℝ)) / (q : ℝ) =
          -(Real.pi * (x.val : ℝ) / (q : ℝ)) + (1 : ℤ) * Real.pi := by
        push_cast; field_simp [hqR]; ring
      rw [harg, cot_real_add_int_mul_pi, cot_real_neg]
    have hm_inv : k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) ≠ 0 := by
      intro h
      have h1 : (u : ZMod q) * (k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)) = 0 := by rw [h, mul_zero]
      have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact hm (by linear_combination -h1 + k * huinv)
    have hp_inv : k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) ≠ 0 := by
      intro h
      have h1 : (u : ZMod q) * (k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)) = 0 := by rw [h, mul_zero]
      have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact hp (by linear_combination h1 - k * huinv)
    unfold yamamotoI
    have e1 : k * (((-u : (ZMod q)ˣ) : ZMod q) - 1) = -(k * ((u : ZMod q) + 1)) := by simp; ring
    have e2 : k * ((((-u)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = -(k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)) := by
      rw [inv_neg]; simp; ring
    have e3 : k * (((-u : (ZMod q)ˣ) : ZMod q) + 1) = -(k * ((u : ZMod q) - 1)) := by simp; ring
    have e4 : k * ((((-u)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) = -(k * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)) := by
      rw [inv_neg]; simp; ring
    rw [e1, e2, e3, e4, hcot_neg _ hp, hcot_neg _ hp_inv, hcot_neg _ hm, hcot_neg _ hm_inv]
    ring
  refine ⟨{
    eps := D.eps, u₁ := D.u₂, u₂ := D.u₁, r := D.r,
    hq5 := D.hq5, heps := D.heps,
    hu₁_pos := D.hu₂_pos, hu₂_pos := D.hu₁_pos, hr_pos := D.hr_pos,
    hcop_u := D.hcop_u.symm,
    hq_eq := calc
      q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
      _ = D.eps * D.u₂ * D.u₁ * D.r := by ring,
    hd₁ := hd1, hd₂ := hd2, hd₁' := hd1', hd₂' := hd2',
    hI := fun k hm hp => by
      have hp0 : k * ((p : ZMod q) + 1) ≠ 0 := by
        rwa [hsub_neg, mul_neg, neg_ne_zero] at hm
      have hm0 : k * ((p : ZMod q) - 1) ≠ 0 := by
        rwa [hadd_neg, mul_neg, neg_ne_zero] at hp
      have hp'0 : k * ((p' : ZMod q) + 1) ≠ 0 := by
        have h1 : Nat.gcd ((p' : ZMod q) + 1).val q = Nat.gcd ((p : ZMod q) + 1).val q := by
          rw [D.hd₂, D.hd₂']
        intro hbad
        have hdvd := (ZMod.natCast_eq_zero_iff (k.val * ((p' : ZMod q) + 1).val) q).mp (by simpa using hbad)
        have hq_div : q ∣ k.val * Nat.gcd ((p' : ZMod q) + 1).val q := by
          have := Nat.dvd_gcd hdvd (dvd_mul_left q k.val)
          rwa [Nat.gcd_mul_left] at this
        rw [h1] at hq_div
        have hd_p := Nat.gcd_dvd_left ((p : ZMod q) + 1).val q
        have hq_p : q ∣ k.val * ((p : ZMod q) + 1).val := dvd_trans hq_div (Nat.mul_dvd_mul_left k.val hd_p)
        exact hp0 (by
          have := (ZMod.natCast_eq_zero_iff _ q).mpr hq_p
          simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using this)
      have hm'0 : k * ((p' : ZMod q) - 1) ≠ 0 := by
        have h1 : Nat.gcd ((p' : ZMod q) - 1).val q = Nat.gcd ((p : ZMod q) - 1).val q := by
          rw [D.hd₁, D.hd₁']
        intro hbad
        have hdvd := (ZMod.natCast_eq_zero_iff (k.val * ((p' : ZMod q) - 1).val) q).mp (by simpa using hbad)
        have hq_div : q ∣ k.val * Nat.gcd ((p' : ZMod q) - 1).val q := by
          have := Nat.dvd_gcd hdvd (dvd_mul_left q k.val)
          rwa [Nat.gcd_mul_left] at this
        rw [h1] at hq_div
        have hd_p := Nat.gcd_dvd_left ((p : ZMod q) - 1).val q
        have hq_p : q ∣ k.val * ((p : ZMod q) - 1).val := dvd_trans hq_div (Nat.mul_dvd_mul_left k.val hd_p)
        exact hm0 (by
          have := (ZMod.natCast_eq_zero_iff _ q).mpr hq_p
          simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using this)
      rw [hI_neg p k hm0 hp0, hI_neg p' k hm'0 hp'0]
      exact D.hI k hm0 hp0
  }, rfl, rfl, rfl, rfl⟩

/-- Helper: lifting `-p' ∈ {-p, p, (-p)⁻¹, -(-p)⁻¹}` back to `p' ∈ {p, -p, p⁻¹, -p⁻¹}`. -/
private lemma rel_of_neg_rel {q : ℕ} {p p' : (ZMod q)ˣ}
    (h : -p' = -p ∨ -p' = -(-p) ∨ -p' = (-p)⁻¹ ∨ -p' = -(-p)⁻¹) :
    p' = p ∨ p' = -p ∨ p' = p⁻¹ ∨ p' = -p⁻¹ := by
  rcases h with h | h | h | h
  · left; exact neg_injective h
  · right; left; exact neg_injective (by simpa using h)
  · right; right; left; rw [inv_neg] at h; exact neg_injective h
  · right; right; right; rw [inv_neg, neg_neg] at h; exact neg_eq_iff_eq_neg.mp h

/-- Complete Yamamoto (1980) Theorem 3 for any `q ≥ 5` and units `p, p' : (ZMod q)ˣ`. -/
theorem yamamoto_unit_pair {q : ℕ} [NeZero q] (hq5 : 5 ≤ q) (p p' : (ZMod q)ˣ)
    (hd₁_eq : Nat.gcd ((p : ZMod q) - 1).val q = Nat.gcd ((p' : ZMod q) - 1).val q)
    (hd₂_eq : Nat.gcd ((p : ZMod q) + 1).val q = Nat.gcd ((p' : ZMod q) + 1).val q)
    (hI : ∀ k : ZMod q, k * ((p : ZMod q) - 1) ≠ 0 → k * ((p : ZMod q) + 1) ≠ 0 →
      yamamotoI p k = yamamotoI p' k) :
    p' = p ∨ p' = -p ∨ p' = p⁻¹ ∨ p' = -p⁻¹ := by
  let D := mk_yamamoto_data hq5 p p' hd₁_eq hd₂_eq hI
  by_cases h11 : D.u₁ = 1 ∧ D.u₂ = 1
  · exact yamamoto_case1 D h11.1 h11.2
  have h4_imp_even : 4 ∣ q → 2 ∣ D.u₁ ∨ 2 ∣ D.u₂ := by
    intro h4q
    have h2q : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 4) h4q
    have heps2 : D.eps = 2 := by rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
    have hp_odd : (p : ZMod q).val % 2 = 1 := by
      have hcop := ZMod.val_coe_unit_coprime p
      by_contra hev
      have h2g : 2 ∣ Nat.gcd (p : ZMod q).val q := Nat.dvd_gcd (by omega) h2q
      rw [hcop] at h2g; omega
    by_cases hm4 : (p : ZMod q).val % 4 = 1
    · left
      have hcast : ((((p : ZMod q).val : ℤ) - 1 : ℤ) : ZMod q) = ((((p : ZMod q) - 1).val : ℤ) : ZMod q) := by simp
      have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
      have h4_val : 4 ∣ ((p : ZMod q) - 1).val := by
        have h4Z : (4 : ℤ) ∣ (((p : ZMod q).val : ℤ) - 1) := by omega
        have := dvd_add h4Z ((Int.natCast_dvd_natCast.mpr h4q).trans hqd)
        exact Int.natCast_dvd_natCast.mp (by simpa using this)
      have h4_eu1 : 4 ∣ D.eps * D.u₁ := D.hd₁ ▸ Nat.dvd_gcd h4_val h4q
      rw [heps2] at h4_eu1; omega
    · right
      have hcast : ((((p : ZMod q).val : ℤ) + 1 : ℤ) : ZMod q) = ((((p : ZMod q) + 1).val : ℤ) : ZMod q) := by simp
      have hqd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
      have h4_val : 4 ∣ ((p : ZMod q) + 1).val := by
        have h4Z : (4 : ℤ) ∣ (((p : ZMod q).val : ℤ) + 1) := by omega
        have := dvd_add h4Z ((Int.natCast_dvd_natCast.mpr h4q).trans hqd)
        exact Int.natCast_dvd_natCast.mp (by simpa using this)
      have h4_eu2 : 4 ∣ D.eps * D.u₂ := D.hd₂ ▸ Nat.dvd_gcd h4_val h4q
      rw [heps2] at h4_eu2; omega
  have hex_odd_prime : ∀ n : ℕ, 3 ≤ n → ¬ (4 ∣ n) → ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ n := by
    intro n hn3 h4n
    by_cases hn_even : 2 ∣ n
    · obtain ⟨m, hm⟩ := hn_even
      have hm_odd : m % 2 = 1 := by omega
      have hm_ne1 : m ≠ 1 := by omega
      obtain ⟨l, hlp, hlm⟩ := Nat.exists_prime_and_dvd hm_ne1
      have hl2 : l ≠ 2 := by intro h2; subst h2; omega
      exact ⟨l, hlp, hl2, dvd_trans hlm (hm ▸ dvd_mul_left m 2)⟩
    · obtain ⟨l, hlp, hln⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hl2 : l ≠ 2 := fun h2 => hn_even (h2 ▸ hln)
      exact ⟨l, hlp, hl2, hln⟩
  by_cases h8q : 8 ∣ q
  · have h4q : 4 ∣ q := dvd_trans (by norm_num : 4 ∣ 8) h8q
    have heps2 : D.eps = 2 := by
      have h2q : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 8) h8q
      rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
    rcases h4_imp_even h4q with h2u1 | h2u2
    · have hu2_odd : D.u₂ % 2 = 1 := by
        by_contra hev
        have h2g : 2 ∣ Nat.gcd D.u₁ D.u₂ := Nat.dvd_gcd h2u1 (by omega)
        rw [D.hcop_u] at h2g; omega
      have h4u1r : 4 ∣ D.u₁ * D.r := by
        have hq2 : q = 2 * (D.u₂ * (D.u₁ * D.r)) := calc
          q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
          _ = 2 * (D.u₂ * (D.u₁ * D.r)) := by rw [heps2]; ring
        have h8' : 2 * 4 ∣ 2 * (D.u₂ * (D.u₁ * D.r)) := by rwa [← hq2]
        have h4' : 4 ∣ D.u₂ * (D.u₁ * D.r) := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h8'
        have hcop4 : Nat.Coprime 4 D.u₂ :=
          (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
        exact hcop4.dvd_of_dvd_mul_left h4'
      exact yamamoto_case2 D (Or.inr ⟨h8q, h2u1, h4u1r, hu2_odd⟩) (fun _ => ⟨h2u1, h4u1r, hu2_odd⟩)
    · obtain ⟨D', hDe, hDu1, hDu2, hDr⟩ := yamamoto_data_neg D
      have h2u1' : 2 ∣ D'.u₁ := hDu1 ▸ h2u2
      have hu2'_odd : D'.u₂ % 2 = 1 := by
        by_contra hev
        have h2g : 2 ∣ Nat.gcd D'.u₁ D'.u₂ := Nat.dvd_gcd h2u1' (by omega)
        rw [D'.hcop_u] at h2g; omega
      have h4u1r' : 4 ∣ D'.u₁ * D'.r := by
        have hq2 : q = 2 * (D'.u₂ * (D'.u₁ * D'.r)) := calc
          q = D'.eps * D'.u₁ * D'.u₂ * D'.r := D'.hq_eq
          _ = 2 * (D'.u₂ * (D'.u₁ * D'.r)) := by rw [hDe, heps2]; ring
        have h8' : 2 * 4 ∣ 2 * (D'.u₂ * (D'.u₁ * D'.r)) := by rwa [← hq2]
        have h4' : 4 ∣ D'.u₂ * (D'.u₁ * D'.r) := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h8'
        have hcop4 : Nat.Coprime 4 D'.u₂ :=
          (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
        exact hcop4.dvd_of_dvd_mul_left h4'
      exact rel_of_neg_rel (yamamoto_case2 D' (Or.inr ⟨h8q, h2u1', h4u1r', hu2'_odd⟩)
        (fun _ => ⟨h2u1', h4u1r', hu2'_odd⟩))
  · by_cases h4q : 4 ∣ q
    · have heps2 : D.eps = 2 := by
        have h2q : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 4) h4q
        rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
      have hnot4_u1 : ¬ (4 ∣ D.u₁) := by
        intro h4
        apply h8q
        obtain ⟨t, ht⟩ := h4
        exact ⟨t * D.u₂ * D.r, calc
          q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
          _ = 8 * (t * D.u₂ * D.r) := by rw [heps2, ht]; ring⟩
      have hnot4_u2 : ¬ (4 ∣ D.u₂) := by
        intro h4
        apply h8q
        obtain ⟨t, ht⟩ := h4
        exact ⟨D.u₁ * t * D.r, calc
          q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
          _ = 8 * (D.u₁ * t * D.r) := by rw [heps2, ht]; ring⟩
      by_cases hu1_3 : 3 ≤ D.u₁
      · exact yamamoto_case2 D (Or.inl (hex_odd_prime D.u₁ hu1_3 hnot4_u1)) (fun h => False.elim (h8q h))
      · by_cases hu2_3 : 3 ≤ D.u₂
        · obtain ⟨D', _, hDu1, _, _⟩ := yamamoto_data_neg D
          exact rel_of_neg_rel (yamamoto_case2 D'
            (Or.inl (hex_odd_prime D'.u₁ (hDu1 ▸ hu2_3) (hDu1 ▸ hnot4_u2)))
            (fun h => False.elim (h8q h)))
        · have hr_odd : D.r % 2 = 1 := by
            by_contra hev
            have h2r : 2 ∣ D.r := by omega
            apply h8q
            rcases h4_imp_even h4q with h2u1 | h2u2
            · obtain ⟨a, ha⟩ := h2u1; obtain ⟨b, hb⟩ := h2r
              exact ⟨a * D.u₂ * b, calc
                q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
                _ = 8 * (a * D.u₂ * b) := by rw [heps2, ha, hb]; ring⟩
            · obtain ⟨a, ha⟩ := h2u2; obtain ⟨b, hb⟩ := h2r
              exact ⟨D.u₁ * a * b, calc
                q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
                _ = 8 * (D.u₁ * a * b) := by rw [heps2, ha, hb]; ring⟩
          rcases h4_imp_even h4q with h2u1 | h2u2
          · have hu1_eq2 : D.u₁ = 2 := by have := D.hu₁_pos; omega
            have hu2_eq1 : D.u₂ = 1 := by
              have := D.hu₂_pos
              by_contra hne
              have hu2_2 : D.u₂ = 2 := by omega
              have hcop := D.hcop_u; rw [hu1_eq2, hu2_2] at hcop; norm_num at hcop
            exact yamamoto_case3 D hu1_eq2 hu2_eq1 hr_odd
          · obtain ⟨D', _, hDu1, hDu2, hDr⟩ := yamamoto_data_neg D
            have hu1'_eq2 : D'.u₁ = 2 := by rw [hDu1]; have := D.hu₂_pos; omega
            have hu2'_eq1 : D'.u₂ = 1 := by
              rw [hDu2]; have := D.hu₁_pos
              by_contra hne
              have hu1_2 : D.u₁ = 2 := by omega
              have hcop := D.hcop_u; rw [hu1_2, show D.u₂ = 2 by omega] at hcop; norm_num at hcop
            exact rel_of_neg_rel (yamamoto_case3 D' hu1'_eq2 hu2'_eq1 (hDr ▸ hr_odd))
    · have hu1_odd : D.u₁ % 2 = 1 := by
        by_contra hev
        have h2u1 : 2 ∣ D.u₁ := by omega
        have h2q : 2 ∣ q := by
          obtain ⟨t, ht⟩ := h2u1
          exact ⟨D.eps * t * D.u₂ * D.r, calc
            q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
            _ = 2 * (D.eps * t * D.u₂ * D.r) := by rw [ht]; ring⟩
        have heps2 : D.eps = 2 := by rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
        apply h4q
        obtain ⟨t, ht⟩ := h2u1
        exact ⟨t * D.u₂ * D.r, calc
          q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
          _ = 4 * (t * D.u₂ * D.r) := by rw [heps2, ht]; ring⟩
      have hu2_odd : D.u₂ % 2 = 1 := by
        by_contra hev
        have h2u2 : 2 ∣ D.u₂ := by omega
        have h2q : 2 ∣ q := by
          obtain ⟨t, ht⟩ := h2u2
          exact ⟨D.eps * D.u₁ * t * D.r, calc
            q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
            _ = 2 * (D.eps * D.u₁ * t * D.r) := by rw [ht]; ring⟩
        have heps2 : D.eps = 2 := by rw [D.heps]; simp [Nat.mod_eq_zero_of_dvd h2q]
        apply h4q
        obtain ⟨t, ht⟩ := h2u2
        exact ⟨D.u₁ * t * D.r, calc
          q = D.eps * D.u₁ * D.u₂ * D.r := D.hq_eq
          _ = 4 * (D.u₁ * t * D.r) := by rw [heps2, ht]; ring⟩
      by_cases hu1_3 : 3 ≤ D.u₁
      · exact yamamoto_case2 D (Or.inl (hex_odd_prime D.u₁ hu1_3 (by omega))) (fun h => False.elim (h8q h))
      · have hu2_3 : 3 ≤ D.u₂ := by have := D.hu₁_pos; have := D.hu₂_pos; omega
        obtain ⟨D', _, hDu1, _, _⟩ := yamamoto_data_neg D
        exact rel_of_neg_rel (yamamoto_case2 D'
          (Or.inl (hex_odd_prime D'.u₁ (hDu1 ▸ hu2_3) (by rw [hDu1]; omega)))
          (fun h => False.elim (h8q h)))

/-- Master 3-dimensional lens-space spectral uniqueness theorem (Ikeda--Yamamoto 1979 /
Yamamoto 1980): for every `q ≥ 1`, any two isospectral 3-dimensional lens spaces
`L(q; s)` and `L(q; t)` (`s, t : Omega 2 q`) are isometric. -/
theorem dim3_spectral_uniqueness_proved (q : ℕ) (hq : 1 ≤ q) (s t : Omega 2 q)
    (hiso : Isospectral s t) : Isometric s t := by
  by_cases hq4 : q ≤ 4
  · exact dim3_le_four hq hq4 s t
  · have hq5 : 5 ≤ q := by omega
    have : NeZero q := ⟨by omega⟩
    let p : (ZMod q)ˣ := s 1 * (s 0)⁻¹
    let p' : (ZMod q)ˣ := t 1 * (t 0)⁻¹
    have hs_iso : Isometric s (![1, p] : Omega 2 q) := omega2_isometric_unit_pair s
    have ht_iso : Isometric t (![1, p'] : Omega 2 q) := omega2_isometric_unit_pair t
    have hiso_pp' : Isospectral (![1, p] : Omega 2 q) (![1, p'] : Omega 2 q) := by
      have h1 := isometric_imp_isospectral _ _ ((isometric_equivalence 2 q).symm hs_iso)
      have h2 := isometric_imp_isospectral _ _ ht_iso
      intro z hz
      exact (h1 z hz).trans ((hiso z hz).trans (h2 z hz))
    obtain ⟨ε, _, _, hd₁_eq, hd₂_eq, hI⟩ := isospectral_imp_yamamoto_eqs hq p p' hiso_pp'
    let q' : (ZMod q)ˣ := signUnit ε * p'
    have hrel := yamamoto_unit_pair hq5 p q' hd₁_eq hd₂_eq hI
    have hmid : Isometric (![1, p] : Omega 2 q) (![1, q'] : Omega 2 q) :=
      isometric_unit_pair_of_rel p q' hrel
    have hq'_p' : Isometric (![1, q'] : Omega 2 q) (![1, p'] : Omega 2 q) := by
      apply (isometric_equivalence 2 q).symm
      apply isometric_unit_pair_of_rel
      cases ε <;> simp [q', signUnit]
    exact (isometric_equivalence 2 q).trans hs_iso
      ((isometric_equivalence 2 q).trans hmid
        ((isometric_equivalence 2 q).trans hq'_p' ((isometric_equivalence 2 q).symm ht_iso)))

end LauretLinowitz.Proofs
