module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import LauretLinowitz.Proofs.Residues
public import LauretLinowitz.Proofs.Dim3Cotangent

@[expose] public section

/-!
# Generating Function Bridge and Residue Extraction for 3-Dimensional Lens Spaces

Connects the Ikeda--Yamamoto spectral generating function `spectralGenFun q ![1, p] z`
to Yamamoto's (1980) rational function `G_p(z)` via an exact algebraic identity, and
extracts Yamamoto's equations (2-1) (equality of `gcd(p ± 1, q)`) and (2-5)
(equality of the cotangent residue sums `I_k(p) = I_k(p')`) from `Isospectral`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz Filter Topology Complex
open scoped Real

/-! ### 1. Reduction of `Omega 2 q` to `![1, p]` and `q ≤ 4` -/

lemma omega2_isometric_unit_pair {q : ℕ} (s : Omega 2 q) :
    Isometric s ![1, s 1 * (s 0)⁻¹] := by
  refine ⟨1, fun _ => true, (s 0)⁻¹, fun j => ?_⟩
  fin_cases j <;> simp [signUnit, mul_comm]

lemma isometric_unit_pair_of_rel {q : ℕ} (p p' : (ZMod q)ˣ)
    (h : p' = p ∨ p' = -p ∨ p' = p⁻¹ ∨ p' = -p⁻¹) :
    Isometric (![1, p] : Omega 2 q) ![1, p'] := by
  rcases h with rfl | rfl | rfl | rfl
  · exact (isometric_equivalence 2 q).refl _
  · refine ⟨1, ![true, false], 1, fun j => ?_⟩
    fin_cases j <;> simp [signUnit]
  · refine ⟨Equiv.swap 0 1, fun _ => true, p⁻¹, fun j => ?_⟩
    fin_cases j <;> simp [signUnit]
  · refine ⟨Equiv.swap 0 1, ![false, true], p⁻¹, fun j => ?_⟩
    fin_cases j <;> simp [signUnit]

lemma dim3_le_four {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (s t : Omega 2 q) :
    Isometric s t := by
  have hunit : ∀ u : (ZMod q)ˣ, u = 1 ∨ u = -1 := by
    intro u
    have hq0 : q ≠ 0 := by omega
    have : NeZero q := ⟨hq0⟩
    have hval := ZMod.val_lt (u : ZMod q)
    have hcop := ZMod.val_coe_unit_coprime u
    have hv : (u : ZMod q).val = 0 ∨ (u : ZMod q).val = 1 ∨ (u : ZMod q).val = q - 1 := by
      interval_cases q
      · omega
      · omega
      · omega
      · have hne2 : (u : ZMod 4).val ≠ 2 := by
          intro h2; rw [h2] at hcop; norm_num at hcop
        omega
    rcases hv with hv0 | hv1 | hvq
    · left
      ext
      have hq1' : q = 1 := by
        rw [hv0, Nat.coprime_zero_left] at hcop
        exact hcop
      subst hq1'
      exact Subsingleton.elim _ _
    · left
      ext
      rw [← ZMod.natCast_zmod_val (u : ZMod q), hv1]; simp
    · right
      ext
      rw [← ZMod.natCast_zmod_val (u : ZMod q), hvq, Nat.cast_sub hq1, ZMod.natCast_self]
      simp
  have hs := omega2_isometric_unit_pair s
  have ht := omega2_isometric_unit_pair t
  have hp := hunit (s 1 * (s 0)⁻¹)
  have hp' := hunit (t 1 * (t 0)⁻¹)
  have hmid : Isometric (![1, s 1 * (s 0)⁻¹] : Omega 2 q) ![1, t 1 * (t 0)⁻¹] := by
    apply isometric_unit_pair_of_rel
    rcases hp with h1 | h1 <;> rcases hp' with h2 | h2 <;> simp [h1, h2]
  exact (isometric_equivalence 2 q).trans hs
    ((isometric_equivalence 2 q).trans hmid ((isometric_equivalence 2 q).symm ht))

/-! ### 2. Yamamoto's rational function `G_p(z)` and algebraic identity with `spectralGenFun` -/

/-- Yamamoto's rational function `G_p(z)` summed over `ZMod q`. -/
noncomputable def yamamotoG (q : ℕ) [NeZero q] (p : (ZMod q)ˣ) (z : ℂ) : ℂ :=
  ∑ j : ZMod q,
    (((1 - xi q (j.val : ℤ) * z) * (1 - xi q (((p : ZMod q) * j).val : ℤ) * z))⁻¹ +
     ((1 - xi q (j.val : ℤ) * z) * (1 - xi q (((-(p : ZMod q)) * j).val : ℤ) * z))⁻¹)

private lemma one_sub_xi_mul_ne_zero {q : ℕ} [NeZero q] {z : ℂ} (hz : z ^ q ≠ 1) (a : ℤ) :
    1 - xi q a * z ≠ 0 := by
  intro h
  have h1 : xi q a * z = 1 := by linear_combination -h
  have hpow : (xi q a * z) ^ q = 1 := by rw [h1, one_pow]
  rw [mul_pow, xi_pow_q q (NeZero.ne q) a, one_mul] at hpow
  exact hz hpow

private lemma quad_factor_eq_one_sub {u z : ℂ} (hu : u ≠ 0) :
    (z - u) * (z - u⁻¹) = (1 - u * z) * (1 - u⁻¹ * z) := by
  field_simp [hu]
  ring

private lemma one_sub_sq_div_quad {u z : ℂ} (hu : u ≠ 0)
    (h1 : 1 - u * z ≠ 0) (h2 : 1 - u⁻¹ * z ≠ 0) :
    (1 - z ^ 2) * ((z - u) * (z - u⁻¹))⁻¹ = (1 - u * z)⁻¹ + (1 - u⁻¹ * z)⁻¹ - 1 := by
  have hv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  rw [quad_factor_eq_one_sub hu]
  set v := u⁻¹
  have h12 : (1 - u * z) * (1 - v * z) ≠ 0 := mul_ne_zero h1 h2
  rw [← div_eq_mul_inv, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ h1 h2, div_sub_one h12]
  congr 1
  linear_combination z ^ 2 * hv

lemma spectralGenFun_eq_yamamotoG {q : ℕ} [NeZero q] (p : (ZMod q)ˣ)
    {z : ℂ} (hz : z ^ q ≠ 1) :
    (q : ℂ) * (1 - z ^ 2) * spectralGenFun q (![1, p] : Omega 2 q) z =
      2 * yamamotoG q p z - 4 * (∑ j : ZMod q, (1 - xi q (j.val : ℤ) * z)⁻¹) + (q : ℂ) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  -- Rewrite spectralGenFun as sum over ZMod q
  have hgen : (q : ℂ) * (1 - z ^ 2) * spectralGenFun q (![1, p] : Omega 2 q) z =
      ∑ j : ZMod q, (1 - z ^ 2) ^ 2 * spectralTerm q j.val (![1, p] : Omega 2 q) z := by
    unfold spectralGenFun
    have hsum_zmod : ∑ h ∈ Finset.range q, spectralTerm q h (![1, p] : Omega 2 q) z =
        ∑ j : ZMod q, spectralTerm q j.val (![1, p] : Omega 2 q) z := by
      symm
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (ZMod.val_lt j)
      · intro j₁ _ j₂ _ h
        rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, h]
      · intro h hh
        rw [Finset.mem_range] at hh
        exact ⟨(h : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt hh⟩
      · intro _ _; rfl
    have hcoeff : (q : ℂ) * (1 - z ^ 2) * ((1 - z ^ 2) / (q : ℂ)) = (1 - z ^ 2) ^ 2 := by
      field_simp [hqC]
    rw [hsum_zmod, ← mul_assoc, hcoeff, Finset.mul_sum]
  rw [hgen]
  -- Expand each summand j : ZMod q
  have hterm : ∀ j : ZMod q,
      (1 - z ^ 2) ^ 2 * spectralTerm q j.val (![1, p] : Omega 2 q) z =
      ((1 - xi q (j.val : ℤ) * z)⁻¹ + (1 - xi q ((-j).val : ℤ) * z)⁻¹ - 1) *
      ((1 - xi q (((p : ZMod q) * j).val : ℤ) * z)⁻¹ +
       (1 - xi q (((-(p : ZMod q)) * j).val : ℤ) * z)⁻¹ - 1) := by
    intro j
    unfold spectralTerm
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one]
    have hj_xi : xi q ((j.val : ℤ) * (((1 : ZMod q).val : ℕ) : ℤ)) = xi q (j.val : ℤ) := by
      apply xi_eq_of_zmod_eq q hq0
      simp
    have hj_neg_xi : xi q (-((j.val : ℤ) * (((1 : ZMod q).val : ℕ) : ℤ))) =
        (xi q (j.val : ℤ))⁻¹ := by
      rw [xi_neg, hj_xi]
    have hpj_xi : xi q ((j.val : ℤ) * (((p : ZMod q).val : ℕ) : ℤ)) =
        xi q (((p : ZMod q) * j).val : ℤ) := by
      apply xi_eq_of_zmod_eq q hq0
      simp [mul_comm]
    have hpj_neg_xi : xi q (-((j.val : ℤ) * (((p : ZMod q).val : ℕ) : ℤ))) =
        (xi q (((p : ZMod q) * j).val : ℤ))⁻¹ := by
      rw [xi_neg, hpj_xi]
    have hinv_j : (xi q (j.val : ℤ))⁻¹ = xi q ((-j).val : ℤ) := by
      rw [← xi_neg]
      apply xi_eq_of_zmod_eq q hq0
      simp
    have hinv_pj : (xi q (((p : ZMod q) * j).val : ℤ))⁻¹ =
        xi q (((-(p : ZMod q)) * j).val : ℤ) := by
      rw [← xi_neg]
      apply xi_eq_of_zmod_eq q hq0
      simp
    rw [hj_xi, hj_neg_xi, hpj_xi, hpj_neg_xi]
    have hsplit : (1 - z ^ 2) ^ 2 *
        (((z - xi q (j.val : ℤ)) * (z - (xi q (j.val : ℤ))⁻¹))⁻¹ *
         ((z - xi q (((p : ZMod q) * j).val : ℤ)) *
          (z - (xi q (((p : ZMod q) * j).val : ℤ))⁻¹))⁻¹) =
        ((1 - z ^ 2) * ((z - xi q (j.val : ℤ)) * (z - (xi q (j.val : ℤ))⁻¹))⁻¹) *
        ((1 - z ^ 2) * ((z - xi q (((p : ZMod q) * j).val : ℤ)) *
          (z - (xi q (((p : ZMod q) * j).val : ℤ))⁻¹))⁻¹) := by ring
    rw [hsplit]
    have h1 := one_sub_sq_div_quad (xi_ne_zero q (j.val : ℤ))
      (one_sub_xi_mul_ne_zero hz (j.val : ℤ))
      (by rw [hinv_j]; exact one_sub_xi_mul_ne_zero hz ((-j).val : ℤ))
    have h2 := one_sub_sq_div_quad (xi_ne_zero q (((p : ZMod q) * j).val : ℤ))
      (one_sub_xi_mul_ne_zero hz (((p : ZMod q) * j).val : ℤ))
      (by rw [hinv_pj]; exact one_sub_xi_mul_ne_zero hz (((-(p : ZMod q)) * j).val : ℤ))
    rw [h1, h2, hinv_j, hinv_pj]
  simp_rw [hterm]
  -- Define shorthands and sum each piece using ZMod q bijections
  let A : ZMod q → ℂ := fun j => (1 - xi q (j.val : ℤ) * z)⁻¹
  have hexpand : ∀ j : ZMod q,
      (A j + A (-j) - 1) * (A ((p : ZMod q) * j) + A ((-(p : ZMod q)) * j) - 1) =
      (A j * A ((p : ZMod q) * j) + A j * A ((-(p : ZMod q)) * j)) +
      (A (-j) * A ((p : ZMod q) * j) + A (-j) * A ((-(p : ZMod q)) * j)) -
      (A j + A (-j) + A ((p : ZMod q) * j) + A ((-(p : ZMod q)) * j)) + 1 := by
    intro j; ring
  change ∑ j : ZMod q, (A j + A (-j) - 1) * (A ((p : ZMod q) * j) + A ((-(p : ZMod q)) * j) - 1) =
    2 * yamamotoG q p z - 4 * (∑ j : ZMod q, A j) + (q : ℂ)
  simp_rw [hexpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hG1 : ∑ j : ZMod q, (A j * A ((p : ZMod q) * j) + A j * A ((-(p : ZMod q)) * j)) =
      yamamotoG q p z := by
    unfold yamamotoG
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, mul_inv]
  have hG2 : ∑ j : ZMod q, (A (-j) * A ((p : ZMod q) * j) + A (-j) * A ((-(p : ZMod q)) * j)) =
      yamamotoG q p z := by
    rw [← hG1]
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun j => ?_
    simp only [Equiv.neg_apply, neg_neg, mul_neg, neg_mul]
    ring
  have hneg : ∑ j : ZMod q, A (-j) = ∑ j : ZMod q, A j :=
    Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun _ => rfl
  have hp_bij : Function.Bijective (fun j : ZMod q => (p : ZMod q) * j) :=
    (Units.mulLeft p).bijective
  have hnp_bij : Function.Bijective (fun j : ZMod q => (-(p : ZMod q)) * j) := by
    have : (fun j : ZMod q => (-(p : ZMod q)) * j) = (fun j : ZMod q => ((-p : (ZMod q)ˣ) : ZMod q) * j) := by
      ext j; simp
    rw [this]
    exact (Units.mulLeft (-p)).bijective
  have hAp : ∑ j : ZMod q, A ((p : ZMod q) * j) = ∑ j : ZMod q, A j :=
    Fintype.sum_bijective _ hp_bij _ _ fun _ => rfl
  have hAnp : ∑ j : ZMod q, A ((-(p : ZMod q)) * j) = ∑ j : ZMod q, A j :=
    Fintype.sum_bijective _ hnp_bij _ _ fun _ => rfl
  have h1s : ∑ _j : ZMod q, (1 : ℂ) = (q : ℂ) := by
    simp [ZMod.card]
  have hG1' : ∑ j : ZMod q, A j * A ((p : ZMod q) * j) +
      ∑ j : ZMod q, A j * A ((-(p : ZMod q)) * j) = yamamotoG q p z := by
    rw [← Finset.sum_add_distrib]; exact hG1
  have hG2' : ∑ j : ZMod q, A (-j) * A ((p : ZMod q) * j) +
      ∑ j : ZMod q, A (-j) * A ((-(p : ZMod q)) * j) = yamamotoG q p z := by
    rw [← Finset.sum_add_distrib]; exact hG2
  linear_combination hG1' + hG2' - hneg - hAp - hAnp + h1s

lemma isospectral_imp_yamamotoG_eq {q : ℕ} [NeZero q] (p p' : (ZMod q)ˣ)
    (hiso : Isospectral (![1, p] : Omega 2 q) (![1, p'] : Omega 2 q)) :
    ∀ z : ℂ, z ^ q ≠ 1 → yamamotoG q p z = yamamotoG q p' z := by
  intro z hz
  have h1 := spectralGenFun_eq_yamamotoG p hz
  have h2 := spectralGenFun_eq_yamamotoG p' hz
  rw [hiso z hz] at h1
  have hdiff : 2 * yamamotoG q p z = 2 * yamamotoG q p' z := by
    linear_combination h2 - h1
  linear_combination hdiff / 2

/-! ### 3. Double-pole limits and equality of `gcd(p ± 1, q)` (Yamamoto 2-1) -/

private lemma xi_mul_xi_neg_eq_one_iff {q : ℕ} [NeZero q] (hq : 1 ≤ q) (m k : ZMod q) :
    1 - xi q (m.val : ℤ) * xi q (-(k.val : ℤ)) = 0 ↔ m = k := by
  rw [sub_eq_zero, ← xi_add]
  have h1 : (1 : ℂ) = xi q 0 := (xi_zero q).symm
  rw [h1, eq_comm, xi_eq_xi_iff q hq]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_neg, ZMod.natCast_zmod_val, Int.cast_zero]
  rw [← sub_eq_add_neg, sub_eq_zero]

private lemma tendsto_linear_ratio_same {q : ℕ} [NeZero q] (k : ZMod q) :
    Tendsto (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) * (1 - xi q (k.val : ℤ) * z)⁻¹)
      (𝓝[≠] (xi q (-(k.val : ℤ)))) (𝓝 1) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : 1 - xi q (k.val : ℤ) * z ≠ 0 := by
    intro h0
    have hmul : xi q (k.val : ℤ) * z = 1 := by linear_combination -h0
    have hz_eq : z = xi q (-(k.val : ℤ)) := by
      calc z = xi q (-(k.val : ℤ)) * (xi q (k.val : ℤ) * z) := by
                rw [← mul_assoc, ← xi_add, neg_add_cancel, xi_zero, one_mul]
        _ = xi q (-(k.val : ℤ)) * 1 := by rw [hmul]
        _ = xi q (-(k.val : ℤ)) := mul_one _
    exact hz hz_eq
  exact (mul_inv_cancel₀ hne).symm

private lemma tendsto_linear_ratio_ne {q : ℕ} [NeZero q] (hq : 1 ≤ q) {k m : ZMod q} (hmk : m ≠ k) :
    Tendsto (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) * (1 - xi q (m.val : ℤ) * z)⁻¹)
      (𝓝[≠] (xi q (-(k.val : ℤ)))) (𝓝 0) := by
  have hnum : Tendsto (fun z : ℂ => 1 - xi q (k.val : ℤ) * z)
      (𝓝[≠] (xi q (-(k.val : ℤ)))) (𝓝 0) := by
    have hcont : Continuous (fun z : ℂ => 1 - xi q (k.val : ℤ) * z) := by fun_prop
    have hval : 1 - xi q (k.val : ℤ) * xi q (-(k.val : ℤ)) = 0 :=
      (xi_mul_xi_neg_eq_one_iff hq k k).mpr rfl
    rw [← hval]
    exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  have hden_ne : 1 - xi q (m.val : ℤ) * xi q (-(k.val : ℤ)) ≠ 0 :=
    (xi_mul_xi_neg_eq_one_iff hq m k).not.mpr hmk
  have hden : Tendsto (fun z : ℂ => (1 - xi q (m.val : ℤ) * z)⁻¹)
      (𝓝[≠] (xi q (-(k.val : ℤ)))) (𝓝 (1 - xi q (m.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹) := by
    have hcont : ContinuousAt (fun z : ℂ => (1 - xi q (m.val : ℤ) * z)⁻¹)
        (xi q (-(k.val : ℤ))) :=
      ContinuousAt.inv₀ (by fun_prop) hden_ne
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul] using hnum.mul hden

private lemma tendsto_double_pole_pair {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k m₁ m₂ : ZMod q) :
    Tendsto (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) ^ 2 *
        ((1 - xi q (m₁.val : ℤ) * z) * (1 - xi q (m₂.val : ℤ) * z))⁻¹)
      (𝓝[≠] (xi q (-(k.val : ℤ))))
      (𝓝 (if m₁ = k ∧ m₂ = k then (1 : ℂ) else 0)) := by
  have hrew : ∀ z : ℂ, (1 - xi q (k.val : ℤ) * z) ^ 2 *
        ((1 - xi q (m₁.val : ℤ) * z) * (1 - xi q (m₂.val : ℤ) * z))⁻¹ =
      ((1 - xi q (k.val : ℤ) * z) * (1 - xi q (m₁.val : ℤ) * z)⁻¹) *
      ((1 - xi q (k.val : ℤ) * z) * (1 - xi q (m₂.val : ℤ) * z)⁻¹) := by
    intro z; rw [mul_inv]; ring
  simp_rw [hrew]
  by_cases h1 : m₁ = k <;> by_cases h2 : m₂ = k
  · rw [h1, h2]
    simpa using (tendsto_linear_ratio_same k).mul (tendsto_linear_ratio_same k)
  · rw [h1]
    simpa [h2] using (tendsto_linear_ratio_same k).mul (tendsto_linear_ratio_ne hq h2)
  · rw [h2]
    simpa [h1] using (tendsto_linear_ratio_ne hq h1).mul (tendsto_linear_ratio_same k)
  · simpa [h1, h2] using (tendsto_linear_ratio_ne hq h1).mul (tendsto_linear_ratio_ne hq h2)

lemma tendsto_double_pole_yamamotoG {q : ℕ} [NeZero q] (hq : 1 ≤ q) (p : (ZMod q)ˣ) (k : ZMod q) :
    Tendsto (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) ^ 2 * yamamotoG q p z)
      (𝓝[≠] (xi q (-(k.val : ℤ))))
      (𝓝 ((if k * ((p : ZMod q) - 1) = 0 then (1 : ℂ) else 0) +
          (if k * ((p : ZMod q) + 1) = 0 then (1 : ℂ) else 0))) := by
  have hrew : ∀ z : ℂ, (1 - xi q (k.val : ℤ) * z) ^ 2 * yamamotoG q p z =
      ∑ j : ZMod q,
        ((1 - xi q (k.val : ℤ) * z) ^ 2 *
          ((1 - xi q (j.val : ℤ) * z) * (1 - xi q (((p : ZMod q) * j).val : ℤ) * z))⁻¹ +
         (1 - xi q (k.val : ℤ) * z) ^ 2 *
          ((1 - xi q (j.val : ℤ) * z) * (1 - xi q (((-(p : ZMod q)) * j).val : ℤ) * z))⁻¹) := by
    intro z
    unfold yamamotoG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hrew]
  have hsum := tendsto_finsetSum (Finset.univ : Finset (ZMod q)) fun j _ =>
    (tendsto_double_pole_pair hq k j ((p : ZMod q) * j)).add
    (tendsto_double_pole_pair hq k j ((-(p : ZMod q)) * j))
  have hval : (∑ j : ZMod q,
      ((if j = k ∧ (p : ZMod q) * j = k then (1 : ℂ) else 0) +
       (if j = k ∧ (-(p : ZMod q)) * j = k then (1 : ℂ) else 0))) =
      (if k * ((p : ZMod q) - 1) = 0 then (1 : ℂ) else 0) +
      (if k * ((p : ZMod q) + 1) = 0 then (1 : ℂ) else 0) := by
    rw [Finset.sum_eq_single k]
    · congr 1
      · refine if_congr ?_ rfl rfl
        simp only [true_and]
        constructor <;> intro h <;> linear_combination h
      · refine if_congr ?_ rfl rfl
        simp only [true_and]
        constructor <;> intro h <;> linear_combination -h
    · intro j _ hjk
      simp [hjk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rwa [hval] at hsum

/-- Subgroup multiplicity equality on `ZMod q` forces `{H₁, H₂} = {H₁', H₂'}` for
annihilator subgroups `{k | k * a = 0}`. -/
private lemma cyclic_annihilator_pair_eq {q : ℕ} [NeZero q] (a₁ a₂ b₁ b₂ : ZMod q)
    (h : ∀ k : ZMod q,
      (if k * a₁ = 0 then (1 : ℕ) else 0) + (if k * a₂ = 0 then 1 else 0) =
      (if k * b₁ = 0 then 1 else 0) + (if k * b₂ = 0 then 1 else 0)) :
    ((∀ k : ZMod q, k * a₁ = 0 ↔ k * b₁ = 0) ∧ (∀ k : ZMod q, k * a₂ = 0 ↔ k * b₂ = 0)) ∨
    ((∀ k : ZMod q, k * a₁ = 0 ↔ k * b₂ = 0) ∧ (∀ k : ZMod q, k * a₂ = 0 ↔ k * b₁ = 0)) := by
  -- Helper: any subgroup {k | k * a = 0} of ZMod q is generated by (q / gcd(a.val, q))
  have hgen : ∀ a : ZMod q, ∃ g : ZMod q, ∀ k : ZMod q, k * a = 0 ↔ ∃ m : ℤ, k = m * g := by
    intro a
    let d := Nat.gcd a.val q
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a.val (NeZero.pos q)
    have hd_a : d ∣ a.val := Nat.gcd_dvd_left a.val q
    have hd_q : d ∣ q := Nat.gcd_dvd_right a.val q
    let r := q / d
    have hdr : d * r = q := Nat.mul_div_cancel' hd_q
    refine ⟨(r : ZMod q), fun k => ?_⟩
    constructor
    · intro hka
      have hdvd_q : q ∣ k.val * a.val := by
        have hcast : ((k.val * a.val : ℕ) : ZMod q) = 0 := by
          simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hka
        exact (ZMod.natCast_eq_zero_iff _ q).mp hcast
      obtain ⟨a0, ha0⟩ := hd_a
      have hcop : Nat.Coprime a0 r := by
        have hg : Nat.gcd (d * a0) (d * r) = d := by rw [← ha0, hdr]
        rw [Nat.gcd_mul_left] at hg
        have : d * Nat.gcd a0 r = d * 1 := by simpa using hg
        exact Nat.eq_of_mul_eq_mul_left hd_pos this
      have hr_dvd : r ∣ k.val * a0 := by
        have hdvd' : d * r ∣ d * (k.val * a0) := by
          rw [hdr]
          simpa [ha0, mul_assoc, mul_left_comm] using hdvd_q
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd'
      have hr_k : r ∣ k.val := hcop.symm.dvd_of_dvd_mul_right hr_dvd
      obtain ⟨m, hm⟩ := hr_k
      refine ⟨(m : ℤ), ?_⟩
      rw [← ZMod.natCast_zmod_val k, hm]
      push_cast
      ring
    · rintro ⟨m, rfl⟩
      obtain ⟨a0, ha0⟩ := hd_a
      rw [mul_assoc]
      have hra : (r : ZMod q) * a = 0 := by
        rw [← ZMod.natCast_zmod_val a, ha0]
        have : (r : ZMod q) * ((d * a0 : ℕ) : ZMod q) = ((q * a0 : ℕ) : ZMod q) := by
          push_cast
          have hdr' : ((d * r : ℕ) : ZMod q) = (q : ZMod q) := by rw [hdr]
          push_cast at hdr'
          linear_combination a0 * hdr'
        rw [this]
        simp
      rw [hra, mul_zero]
  -- Helper: if g generates H_a and g ∈ H_b then H_a ⊆ H_b
  have hsub_of_mem : ∀ (a b g : ZMod q),
      (∀ k : ZMod q, k * a = 0 ↔ ∃ m : ℤ, k = m * g) → g * b = 0 →
      ∀ k : ZMod q, k * a = 0 → k * b = 0 := by
    intro a b g hg hgb k hka
    obtain ⟨m, rfl⟩ := (hg k).mp hka
    rw [mul_assoc, hgb, mul_zero]
  obtain ⟨g₁, hg₁⟩ := hgen a₁
  obtain ⟨g₂, hg₂⟩ := hgen a₂
  obtain ⟨h₁, hh₁⟩ := hgen b₁
  obtain ⟨h₂, hh₂⟩ := hgen b₂
  -- Union and intersection are equal
  have hunion : ∀ k : ZMod q, (k * a₁ = 0 ∨ k * a₂ = 0) ↔ (k * b₁ = 0 ∨ k * b₂ = 0) := by
    intro k; have hk := h k
    by_cases h1 : k * a₁ = 0 <;> by_cases h2 : k * a₂ = 0 <;>
    by_cases h3 : k * b₁ = 0 <;> by_cases h4 : k * b₂ = 0 <;>
    simp [h1, h2, h3, h4] at hk ⊢
  have hinter : ∀ k : ZMod q, (k * a₁ = 0 ∧ k * a₂ = 0) ↔ (k * b₁ = 0 ∧ k * b₂ = 0) := by
    intro k; have hk := h k
    by_cases h1 : k * a₁ = 0 <;> by_cases h2 : k * a₂ = 0 <;>
    by_cases h3 : k * b₁ = 0 <;> by_cases h4 : k * b₂ = 0 <;>
    simp [h1, h2, h3, h4] at hk ⊢
  -- Check containment cases
  by_cases h12 : ∀ k : ZMod q, k * a₁ = 0 → k * a₂ = 0
  · -- H_a₁ ⊆ H_a₂, so H_a₁ ∪ H_a₂ = H_a₂ and H_a₁ ∩ H_a₂ = H_a₁
    have hg2_in : g₂ * b₁ = 0 ∨ g₂ * b₂ = 0 :=
      (hunion g₂).mp (Or.inr ((hg₂ g₂).mpr ⟨1, by simp⟩))
    rcases hg2_in with hgb1 | hgb2
    · -- H_a₂ ⊆ H_b₁ ⊆ H_a₂, so H_b₁ = H_a₂ and H_b₂ = H_a₁
      have h_a2_eq_b1 : ∀ k : ZMod q, k * a₂ = 0 ↔ k * b₁ = 0 := by
        intro k
        constructor
        · exact hsub_of_mem a₂ b₁ g₂ hg₂ hgb1 k
        · intro hkb1
          rcases (hunion k).mpr (Or.inl hkb1) with h1 | h2
          · exact h12 k h1
          · exact h2
      have h_a1_eq_b2 : ∀ k : ZMod q, k * a₁ = 0 ↔ k * b₂ = 0 := by
        intro k
        have hk := h k
        have h21 := h_a2_eq_b1 k
        by_cases h1 : k * a₁ = 0 <;> by_cases h2 : k * a₂ = 0 <;>
        by_cases h3 : k * b₁ = 0 <;> by_cases h4 : k * b₂ = 0 <;>
        simp [h1, h2, h3, h4] at hk h21 ⊢
      exact Or.inr ⟨h_a1_eq_b2, h_a2_eq_b1⟩
    · have h_a2_eq_b2 : ∀ k : ZMod q, k * a₂ = 0 ↔ k * b₂ = 0 := by
        intro k
        constructor
        · exact hsub_of_mem a₂ b₂ g₂ hg₂ hgb2 k
        · intro hkb2
          rcases (hunion k).mpr (Or.inr hkb2) with h1 | h2
          · exact h12 k h1
          · exact h2
      have h_a1_eq_b1 : ∀ k : ZMod q, k * a₁ = 0 ↔ k * b₁ = 0 := by
        intro k
        have hk := h k
        have h22 := h_a2_eq_b2 k
        by_cases h1 : k * a₁ = 0 <;> by_cases h2 : k * a₂ = 0 <;>
        by_cases h3 : k * b₁ = 0 <;> by_cases h4 : k * b₂ = 0 <;>
        simp [h1, h2, h3, h4] at hk h22 ⊢
      exact Or.inl ⟨h_a1_eq_b1, h_a2_eq_b2⟩
  · by_cases h21 : ∀ k : ZMod q, k * a₂ = 0 → k * a₁ = 0
    · have hg1_in : g₁ * b₁ = 0 ∨ g₁ * b₂ = 0 :=
        (hunion g₁).mp (Or.inl ((hg₁ g₁).mpr ⟨1, by simp⟩))
      rcases hg1_in with hgb1 | hgb2
      · have h_a1_eq_b1 : ∀ k : ZMod q, k * a₁ = 0 ↔ k * b₁ = 0 := by
          intro k
          constructor
          · exact hsub_of_mem a₁ b₁ g₁ hg₁ hgb1 k
          · intro hkb1
            rcases (hunion k).mpr (Or.inl hkb1) with h1 | h2
            · exact h1
            · exact h21 k h2
        have h_a2_eq_b2 : ∀ k : ZMod q, k * a₂ = 0 ↔ k * b₂ = 0 := by
          intro k
          have hk := h k
          have h11 := h_a1_eq_b1 k
          by_cases h1 : k * a₁ = 0 <;> by_cases h2 : k * a₂ = 0 <;>
          by_cases h3 : k * b₁ = 0 <;> by_cases h4 : k * b₂ = 0 <;>
          simp [h1, h2, h3, h4] at hk h11 ⊢
        exact Or.inl ⟨h_a1_eq_b1, h_a2_eq_b2⟩
      · have h_a1_eq_b2 : ∀ k : ZMod q, k * a₁ = 0 ↔ k * b₂ = 0 := by
          intro k
          constructor
          · exact hsub_of_mem a₁ b₂ g₁ hg₁ hgb2 k
          · intro hkb2
            rcases (hunion k).mpr (Or.inr hkb2) with h1 | h2
            · exact h1
            · exact h21 k h2
        have h_a2_eq_b1 : ∀ k : ZMod q, k * a₂ = 0 ↔ k * b₁ = 0 := by
          intro k
          have hk := h k
          have h12' := h_a1_eq_b2 k
          by_cases h1 : k * a₁ = 0 <;> by_cases h2 : k * a₂ = 0 <;>
          by_cases h3 : k * b₁ = 0 <;> by_cases h4 : k * b₂ = 0 <;>
          simp [h1, h2, h3, h4] at hk h12' ⊢
        exact Or.inr ⟨h_a1_eq_b2, h_a2_eq_b1⟩
    · -- Neither H_a₁ ⊆ H_a₂ nor H_a₂ ⊆ H_a₁: g₁ ∉ H_a₂ and g₂ ∉ H_a₁
      have hg1_not_a2 : g₁ * a₂ ≠ 0 := fun h0 => h12 (hsub_of_mem a₁ a₂ g₁ hg₁ h0)
      have hg2_not_a1 : g₂ * a₁ ≠ 0 := fun h0 => h21 (hsub_of_mem a₂ a₁ g₂ hg₂ h0)
      have hg1_a1 : g₁ * a₁ = 0 := (hg₁ g₁).mpr ⟨1, by simp⟩
      have hg2_a2 : g₂ * a₂ = 0 := (hg₂ g₂).mpr ⟨1, by simp⟩
      -- Note g₁ + g₂ is in neither H_a₁ nor H_a₂
      have hsum_not : ¬ ((g₁ + g₂) * a₁ = 0 ∨ (g₁ + g₂) * a₂ = 0) := by
        rintro (h0 | h0)
        · rw [add_mul, hg1_a1, zero_add] at h0; exact hg2_not_a1 h0
        · rw [add_mul, hg2_a2, add_zero] at h0; exact hg1_not_a2 h0
      have hsum_not_b : (g₁ + g₂) * b₁ ≠ 0 ∧ (g₁ + g₂) * b₂ ≠ 0 := by
        have := (hunion (g₁ + g₂)).not.mp hsum_not
        push Not at this
        exact this
      have hg1_b : g₁ * b₁ = 0 ∨ g₁ * b₂ = 0 := (hunion g₁).mp (Or.inl hg1_a1)
      have hg2_b : g₂ * b₁ = 0 ∨ g₂ * b₂ = 0 := (hunion g₂).mp (Or.inr hg2_a2)
      rcases hg1_b with hg1b1 | hg1b2
      · -- g₁ ∈ H_b₁ => g₂ ∉ H_b₁ (else g₁ + g₂ ∈ H_b₁), so g₂ ∈ H_b₂
        have hg2_not_b1 : g₂ * b₁ ≠ 0 := by
          intro h0; exact hsum_not_b.1 (by rw [add_mul, hg1b1, h0, add_zero])
        have hg2b2 : g₂ * b₂ = 0 := hg2_b.resolve_left hg2_not_b1
        -- Now H_a₁ ⊆ H_b₁ and H_a₂ ⊆ H_b₂
        -- Also h₁ ∈ H_a₁ ∪ H_a₂; if h₁ ∈ H_a₂ then H_b₁ ⊆ H_a₂, so g₁ ∈ H_a₂, contradiction!
        have hh1_a : h₁ * a₁ = 0 ∨ h₁ * a₂ = 0 := (hunion h₁).mpr (Or.inl ((hh₁ h₁).mpr ⟨1, by simp⟩))
        have hh1_a1 : h₁ * a₁ = 0 := hh1_a.resolve_right fun h0 =>
          hg1_not_a2 (hsub_of_mem b₁ a₂ h₁ hh₁ h0 g₁ hg1b1)
        have hh2_a : h₂ * a₁ = 0 ∨ h₂ * a₂ = 0 := (hunion h₂).mpr (Or.inr ((hh₂ h₂).mpr ⟨1, by simp⟩))
        have hh2_a2 : h₂ * a₂ = 0 := hh2_a.resolve_left fun h0 =>
          hg2_not_a1 (hsub_of_mem b₂ a₁ h₂ hh₂ h0 g₂ hg2b2)
        exact Or.inl
          ⟨fun k => ⟨hsub_of_mem a₁ b₁ g₁ hg₁ hg1b1 k, hsub_of_mem b₁ a₁ h₁ hh₁ hh1_a1 k⟩,
           fun k => ⟨hsub_of_mem a₂ b₂ g₂ hg₂ hg2b2 k, hsub_of_mem b₂ a₂ h₂ hh₂ hh2_a2 k⟩⟩
      · have hg2_not_b2 : g₂ * b₂ ≠ 0 := by
          intro h0; exact hsum_not_b.2 (by rw [add_mul, hg1b2, h0, add_zero])
        have hg2b1 : g₂ * b₁ = 0 := hg2_b.resolve_right hg2_not_b2
        have hh1_a : h₁ * a₁ = 0 ∨ h₁ * a₂ = 0 := (hunion h₁).mpr (Or.inl ((hh₁ h₁).mpr ⟨1, by simp⟩))
        have hh1_a2 : h₁ * a₂ = 0 := hh1_a.resolve_left fun h0 =>
          hg2_not_a1 (hsub_of_mem b₁ a₁ h₁ hh₁ h0 g₂ hg2b1)
        have hh2_a : h₂ * a₁ = 0 ∨ h₂ * a₂ = 0 := (hunion h₂).mpr (Or.inr ((hh₂ h₂).mpr ⟨1, by simp⟩))
        have hh2_a1 : h₂ * a₁ = 0 := hh2_a.resolve_right fun h0 =>
          hg1_not_a2 (hsub_of_mem b₂ a₂ h₂ hh₂ h0 g₁ hg1b2)
        exact Or.inr
          ⟨fun k => ⟨hsub_of_mem a₁ b₂ g₁ hg₁ hg1b2 k, hsub_of_mem b₂ a₁ h₂ hh₂ hh2_a1 k⟩,
           fun k => ⟨hsub_of_mem a₂ b₁ g₂ hg₂ hg2b1 k, hsub_of_mem b₁ a₂ h₁ hh₁ hh1_a2 k⟩⟩

lemma annihilator_eq_imp_gcd_eq {q : ℕ} [NeZero q] (a b : ZMod q)
    (h : ∀ k : ZMod q, k * a = 0 ↔ k * b = 0) :
    Nat.gcd a.val q = Nat.gcd b.val q := by
  have hq_pos : 0 < q := NeZero.pos q
  have hdvd : ∀ x y : ZMod q, (∀ k : ZMod q, k * x = 0 → k * y = 0) →
      Nat.gcd x.val q ∣ Nat.gcd y.val q := by
    intro x y hxy
    let dx := Nat.gcd x.val q
    have hdx_pos : 0 < dx := Nat.gcd_pos_of_pos_right x.val hq_pos
    have hdx_q : dx ∣ q := Nat.gcd_dvd_right x.val q
    have hdx_x : dx ∣ x.val := Nat.gcd_dvd_left x.val q
    let rx := q / dx
    have hrx : dx * rx = q := Nat.mul_div_cancel' hdx_q
    have hkx : (rx : ZMod q) * x = 0 := by
      obtain ⟨x0, hx0⟩ := hdx_x
      rw [← ZMod.natCast_zmod_val x, hx0]
      have : ((rx * (dx * x0) : ℕ) : ZMod q) = ((q * x0 : ℕ) : ZMod q) := by
        congr 1; nlinarith
      simpa [Nat.cast_mul] using this
    have hky : (rx : ZMod q) * y = 0 := hxy (rx : ZMod q) hkx
    have hq_dvd : q ∣ rx * y.val := by
      have : ((rx * y.val : ℕ) : ZMod q) = 0 := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hky
      exact (ZMod.natCast_eq_zero_iff _ q).mp this
    have hdx_y : dx ∣ y.val := by
      have hrx_pos : 0 < rx := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hrx
        exact (NeZero.ne q) hrx.symm
      have hdvd' : rx * dx ∣ rx * y.val := by
        rw [mul_comm, hrx]
        exact hq_dvd
      exact (Nat.mul_dvd_mul_iff_left hrx_pos).mp hdvd'
    exact Nat.dvd_gcd hdx_y hdx_q
  exact Nat.dvd_antisymm (hdvd a b fun k hk => (h k).mp hk) (hdvd b a fun k hk => (h k).mpr hk)

/-! ### 4. Simple-pole residue extraction (Yamamoto 2-2 and 2-5) -/

/-- The real cotangent residue combination `I_k(p)` of Yamamoto (2-5). -/
noncomputable def yamamotoI {q : ℕ} [NeZero q] (p : (ZMod q)ˣ) (k : ZMod q) : ℝ :=
  Real.cot (Real.pi * ((k * ((p : ZMod q) - 1)).val : ℝ) / (q : ℝ)) +
  Real.cot (Real.pi * ((k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) -
  Real.cot (Real.pi * ((k * ((p : ZMod q) + 1)).val : ℝ) / (q : ℝ)) -
  Real.cot (Real.pi * ((k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))

private lemma tendsto_simple_pole_pair {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k m₁ m₂ : ZMod q)
    (hnotboth : ¬ (m₁ = k ∧ m₂ = k)) :
    Tendsto (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) *
        ((1 - xi q (m₁.val : ℤ) * z) * (1 - xi q (m₂.val : ℤ) * z))⁻¹)
      (𝓝[≠] (xi q (-(k.val : ℤ))))
      (𝓝 (if m₁ = k then (1 - xi q (m₂.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
          else if m₂ = k then (1 - xi q (m₁.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
          else 0)) := by
  by_cases h1 : m₁ = k
  · rw [h1]
    have h2 : m₂ ≠ k := fun h => hnotboth ⟨h1, h⟩
    have hrew : ∀ z : ℂ, (1 - xi q (k.val : ℤ) * z) *
        ((1 - xi q (k.val : ℤ) * z) * (1 - xi q (m₂.val : ℤ) * z))⁻¹ =
        ((1 - xi q (k.val : ℤ) * z) * (1 - xi q (k.val : ℤ) * z)⁻¹) *
        (1 - xi q (m₂.val : ℤ) * z)⁻¹ := by
      intro z; rw [mul_inv]; ring
    simp_rw [hrew]
    simp only [↓reduceIte]
    have hden_ne : 1 - xi q (m₂.val : ℤ) * xi q (-(k.val : ℤ)) ≠ 0 :=
      (xi_mul_xi_neg_eq_one_iff hq m₂ k).not.mpr h2
    have hden : Tendsto (fun z : ℂ => (1 - xi q (m₂.val : ℤ) * z)⁻¹)
        (𝓝[≠] (xi q (-(k.val : ℤ)))) (𝓝 (1 - xi q (m₂.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹) :=
      (show ContinuousAt (fun z : ℂ => (1 - xi q (m₂.val : ℤ) * z)⁻¹) (xi q (-(k.val : ℤ))) from
        ContinuousAt.inv₀ (by fun_prop) hden_ne).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [one_mul] using (tendsto_linear_ratio_same k).mul hden
  · by_cases h2 : m₂ = k
    · rw [h2]
      have hrew : ∀ z : ℂ, (1 - xi q (k.val : ℤ) * z) *
          ((1 - xi q (m₁.val : ℤ) * z) * (1 - xi q (k.val : ℤ) * z))⁻¹ =
          ((1 - xi q (k.val : ℤ) * z) * (1 - xi q (k.val : ℤ) * z)⁻¹) *
          (1 - xi q (m₁.val : ℤ) * z)⁻¹ := by
        intro z; rw [mul_inv]; ring
      simp_rw [hrew]
      simp only [h1, ↓reduceIte]
      have hden_ne : 1 - xi q (m₁.val : ℤ) * xi q (-(k.val : ℤ)) ≠ 0 :=
        (xi_mul_xi_neg_eq_one_iff hq m₁ k).not.mpr h1
      have hden : Tendsto (fun z : ℂ => (1 - xi q (m₁.val : ℤ) * z)⁻¹)
          (𝓝[≠] (xi q (-(k.val : ℤ)))) (𝓝 (1 - xi q (m₁.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹) :=
        (show ContinuousAt (fun z : ℂ => (1 - xi q (m₁.val : ℤ) * z)⁻¹) (xi q (-(k.val : ℤ))) from
          ContinuousAt.inv₀ (by fun_prop) hden_ne).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [one_mul] using (tendsto_linear_ratio_same k).mul hden
    · simp only [h1, h2, ↓reduceIte]
      have hrew : ∀ z : ℂ, (1 - xi q (k.val : ℤ) * z) *
          ((1 - xi q (m₁.val : ℤ) * z) * (1 - xi q (m₂.val : ℤ) * z))⁻¹ =
          ((1 - xi q (k.val : ℤ) * z) * (1 - xi q (m₁.val : ℤ) * z)⁻¹) *
          (1 - xi q (m₂.val : ℤ) * z)⁻¹ := by
        intro z; rw [mul_inv]; ring
      simp_rw [hrew]
      have hden_ne : 1 - xi q (m₂.val : ℤ) * xi q (-(k.val : ℤ)) ≠ 0 :=
        (xi_mul_xi_neg_eq_one_iff hq m₂ k).not.mpr h2
      have hden : Tendsto (fun z : ℂ => (1 - xi q (m₂.val : ℤ) * z)⁻¹)
          (𝓝[≠] (xi q (-(k.val : ℤ)))) (𝓝 (1 - xi q (m₂.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹) :=
        (show ContinuousAt (fun z : ℂ => (1 - xi q (m₂.val : ℤ) * z)⁻¹) (xi q (-(k.val : ℤ))) from
          ContinuousAt.inv₀ (by fun_prop) hden_ne).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using (tendsto_linear_ratio_ne hq h1).mul hden

private lemma inv_one_sub_xi_zmod_eq_cot {q : ℕ} [NeZero q] (hq : 1 ≤ q) {x : ZMod q} (hx : x ≠ 0) :
    (1 - xi q (x.val : ℤ))⁻¹ =
      (1 / 2 : ℂ) + (Complex.I / 2) * (Real.cot (Real.pi * (x.val : ℝ) / (q : ℝ)) : ℂ) := by
  have hne : 1 - xi q (x.val : ℤ) ≠ 0 := by
    intro h0
    have h1 : xi q (x.val : ℤ) = xi q 0 := by rw [xi_zero]; linear_combination -h0
    rw [xi_eq_xi_iff q hq] at h1
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero] at h1
    exact hx h1
  have hcot := Complex.cot_pi_eq_exp_ratio ((x.val : ℂ) / (q : ℂ))
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ((x.val : ℂ) / (q : ℂ))) =
      xi q (x.val : ℤ) := by
    unfold xi; congr 1; push_cast; ring
  rw [hexp] at hcot
  have hreal : Complex.cot (↑Real.pi * ((x.val : ℂ) / (q : ℂ))) =
      (Real.cot (Real.pi * (x.val : ℝ) / (q : ℝ)) : ℂ) := by
    have harg : ↑Real.pi * ((x.val : ℂ) / (q : ℂ)) = ((Real.pi * (x.val : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
      push_cast; rw [mul_div_assoc]
    rw [harg, Real.cot, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [← hreal, hcot]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hne, hI]
  ring

private lemma real_cot_zmod_neg {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    Real.cot (Real.pi * ((-x).val : ℝ) / (q : ℝ)) =
      -Real.cot (Real.pi * (x.val : ℝ) / (q : ℝ)) := by
  have hx_lt : x.val < q := ZMod.val_lt x
  have hx_pos : 0 < x.val := by
    by_contra h0
    have hv0 : x.val = 0 := by omega
    exact hx (by rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero])
  have hval_neg : (-x).val = q - x.val := by
    have hcast : ((q - x.val : ℕ) : ZMod q) = -x := by
      rw [Nat.cast_sub hx_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  rw [hval_neg, Nat.cast_sub hx_lt.le]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have harg : Real.pi * ((q : ℝ) - (x.val : ℝ)) / (q : ℝ) =
      Real.pi - Real.pi * (x.val : ℝ) / (q : ℝ) := by field_simp [hqR]
  rw [harg, Real.cot, Real.cot, Complex.cot, Complex.cot,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div, Complex.ofReal_re,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div, Complex.ofReal_re,
    Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

lemma tendsto_simple_pole_yamamotoG {q : ℕ} [NeZero q] (hq : 1 ≤ q) (p : (ZMod q)ˣ) (k : ZMod q)
    (hm : k * ((p : ZMod q) - 1) ≠ 0) (hp : k * ((p : ZMod q) + 1) ≠ 0) :
    Tendsto (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) * yamamotoG q p z)
      (𝓝[≠] (xi q (-(k.val : ℤ))))
      (𝓝 (2 + (Complex.I / 2) * (yamamotoI p k : ℂ))) := by
  have hrew : ∀ z : ℂ, (1 - xi q (k.val : ℤ) * z) * yamamotoG q p z =
      ∑ j : ZMod q,
        ((1 - xi q (k.val : ℤ) * z) *
          ((1 - xi q (j.val : ℤ) * z) * (1 - xi q (((p : ZMod q) * j).val : ℤ) * z))⁻¹ +
         (1 - xi q (k.val : ℤ) * z) *
          ((1 - xi q (j.val : ℤ) * z) * (1 - xi q (((-(p : ZMod q)) * j).val : ℤ) * z))⁻¹) := by
    intro z
    unfold yamamotoG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hrew]
  have hnot1 : ∀ j : ZMod q, ¬ (j = k ∧ (p : ZMod q) * j = k) := by
    rintro j ⟨rfl, h⟩; exact hm (by linear_combination h)
  have hnot2 : ∀ j : ZMod q, ¬ (j = k ∧ (-(p : ZMod q)) * j = k) := by
    rintro j ⟨rfl, h⟩; exact hp (by linear_combination -h)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (ZMod q)) fun j _ =>
    (tendsto_simple_pole_pair hq k j ((p : ZMod q) * j) (hnot1 j)).add
    (tendsto_simple_pole_pair hq k j ((-(p : ZMod q)) * j) (hnot2 j))
  -- Compute the sum of the two terms explicitly
  have hq0 : q ≠ 0 := NeZero.ne q
  have hxi_sub : ∀ m : ZMod q, xi q (m.val : ℤ) * xi q (-(k.val : ℤ)) = xi q ((m - k).val : ℤ) := by
    intro m
    rw [← xi_add]
    apply xi_eq_of_zmod_eq q hq0
    simp [sub_eq_add_neg]
  have h1_sum : ∑ j : ZMod q,
      (if j = k then (1 - xi q (((p : ZMod q) * j).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
       else if (p : ZMod q) * j = k then (1 - xi q (j.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
       else 0) =
      (1 - xi q ((k * ((p : ZMod q) - 1)).val : ℤ))⁻¹ +
      (1 - xi q ((k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℤ))⁻¹ := by
    have hne_pk : ((p⁻¹ : (ZMod q)ˣ) : ZMod q) * k ≠ k := by
      intro h
      have h2 : (p : ZMod q) * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) * k) = (p : ZMod q) * k :=
        congrArg ((p : ZMod q) * ·) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h2
      exact hm (by linear_combination -h2)
    have hsplit : ∀ j : ZMod q,
        (if j = k then (1 - xi q (((p : ZMod q) * j).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
         else if (p : ZMod q) * j = k then (1 - xi q (j.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
         else 0) =
        (if j = k then (1 - xi q (((p : ZMod q) * k).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹ else 0) +
        (if j = ((p⁻¹ : (ZMod q)ˣ) : ZMod q) * k then
          (1 - xi q ((((p⁻¹ : (ZMod q)ˣ) : ZMod q) * k).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹ else 0) := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp [hne_pk.symm]
      · simp only [hj, ↓reduceIte, zero_add]
        have hiff : (p : ZMod q) * j = k ↔ j = ((p⁻¹ : (ZMod q)ˣ) : ZMod q) * k := by
          constructor
          · intro h; rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          · intro h; rw [h, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        by_cases hj2 : j = ((p⁻¹ : (ZMod q)ˣ) : ZMod q) * k
        · simp only [hiff]; simp only [hj2, ↓reduceIte]
        · simp only [hiff]; simp only [hj2, ↓reduceIte]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hxi_sub]
    have ha : (p : ZMod q) * k - k = k * ((p : ZMod q) - 1) := by ring
    have hb : ((p⁻¹ : (ZMod q)ˣ) : ZMod q) * k - k = k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) := by ring
    rw [ha, hb]
  have h2_sum : ∑ j : ZMod q,
      (if j = k then (1 - xi q (((-(p : ZMod q)) * j).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
       else if (-(p : ZMod q)) * j = k then (1 - xi q (j.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
       else 0) =
      (1 - xi q ((-(k * ((p : ZMod q) + 1))).val : ℤ))⁻¹ +
      (1 - xi q ((-(k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1))).val : ℤ))⁻¹ := by
    have hne_npk : (-((p⁻¹ : (ZMod q)ˣ) : ZMod q)) * k ≠ k := by
      intro h
      have h2 : (p : ZMod q) * ((-((p⁻¹ : (ZMod q)ˣ) : ZMod q)) * k) = (p : ZMod q) * k :=
        congrArg ((p : ZMod q) * ·) h
      rw [neg_mul, mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h2
      exact hp (by linear_combination -h2)
    have hsplit : ∀ j : ZMod q,
        (if j = k then (1 - xi q (((-(p : ZMod q)) * j).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
         else if (-(p : ZMod q)) * j = k then (1 - xi q (j.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
         else 0) =
        (if j = k then (1 - xi q (((-(p : ZMod q)) * k).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹ else 0) +
        (if j = (-((p⁻¹ : (ZMod q)ˣ) : ZMod q)) * k then
          (1 - xi q (((-((p⁻¹ : (ZMod q)ˣ) : ZMod q)) * k).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹ else 0) := by
      intro j
      by_cases hj : j = k
      · rw [hj]
        simp only [↓reduceIte, hne_npk.symm, add_zero]
      · simp only [hj, ↓reduceIte, zero_add]
        have hiff : (-(p : ZMod q)) * j = k ↔ j = (-((p⁻¹ : (ZMod q)ˣ) : ZMod q)) * k := by
          constructor
          · intro h
            rw [← h, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← Units.val_mul,
              inv_mul_cancel, Units.val_one, one_mul]
          · intro h
            rw [h, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← Units.val_mul,
              mul_inv_cancel, Units.val_one, one_mul]
        by_cases hj2 : j = (-((p⁻¹ : (ZMod q)ˣ) : ZMod q)) * k
        · simp only [hiff]; simp only [hj2, ↓reduceIte]
        · simp only [hiff]; simp only [hj2, ↓reduceIte]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hxi_sub]
    have ha : (-(p : ZMod q)) * k - k = -(k * ((p : ZMod q) + 1)) := by ring
    have hb : (-((p⁻¹ : (ZMod q)ˣ) : ZMod q)) * k - k = -(k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)) := by ring
    rw [ha, hb]
  have hms : k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) ≠ 0 := by
    intro h
    have h2 : (p : ZMod q) * (k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)) = 0 := by rw [h, mul_zero]
    have h3 : k * ((p : ZMod q) * ((p⁻¹ : (ZMod q)ˣ) : ZMod q) - (p : ZMod q)) = 0 := by
      linear_combination h2
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h3
    exact hm (by linear_combination -h3)
  have hps : k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) ≠ 0 := by
    intro h
    have h2 : (p : ZMod q) * (k * (((p⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)) = 0 := by rw [h, mul_zero]
    have h3 : k * ((p : ZMod q) * ((p⁻¹ : (ZMod q)ˣ) : ZMod q) + (p : ZMod q)) = 0 := by
      linear_combination h2
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h3
    exact hp (by linear_combination h3)
  have hval : (∑ j : ZMod q,
      ((if j = k then (1 - xi q (((p : ZMod q) * j).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
        else if (p : ZMod q) * j = k then (1 - xi q (j.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
        else 0) +
       (if j = k then (1 - xi q (((-(p : ZMod q)) * j).val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
        else if (-(p : ZMod q)) * j = k then (1 - xi q (j.val : ℤ) * xi q (-(k.val : ℤ)))⁻¹
        else 0))) =
      2 + (Complex.I / 2) * (yamamotoI p k : ℂ) := by
    rw [Finset.sum_add_distrib, h1_sum, h2_sum]
    rw [inv_one_sub_xi_zmod_eq_cot hq hm,
        inv_one_sub_xi_zmod_eq_cot hq hms,
        inv_one_sub_xi_zmod_eq_cot hq (neg_ne_zero.mpr hp),
        inv_one_sub_xi_zmod_eq_cot hq (neg_ne_zero.mpr hps),
        real_cot_zmod_neg hp, real_cot_zmod_neg hps]
    unfold yamamotoI
    push_cast
    ring
  rwa [hval] at hsum

/-- Master bridge theorem: if `![1, p]` and `![1, p']` are isospectral, then up to replacing `p'`
by `-p'` we have equal annihilators (hence equal `gcd(p ± 1, q)`) and `I_k(p) = I_k(p')`
for all `k : ZMod q` with `k * (p - 1) ≠ 0` and `k * (p + 1) ≠ 0`. -/
theorem isospectral_imp_yamamoto_eqs {q : ℕ} [NeZero q] (hq : 1 ≤ q) (p p' : (ZMod q)ˣ)
    (hiso : Isospectral (![1, p] : Omega 2 q) (![1, p'] : Omega 2 q)) :
    ∃ ε : Bool, let q' : (ZMod q)ˣ := signUnit ε * p'
      (∀ k : ZMod q, k * ((p : ZMod q) - 1) = 0 ↔ k * ((q' : ZMod q) - 1) = 0) ∧
      (∀ k : ZMod q, k * ((p : ZMod q) + 1) = 0 ↔ k * ((q' : ZMod q) + 1) = 0) ∧
      Nat.gcd ((p : ZMod q) - 1).val q = Nat.gcd ((q' : ZMod q) - 1).val q ∧
      Nat.gcd ((p : ZMod q) + 1).val q = Nat.gcd ((q' : ZMod q) + 1).val q ∧
      (∀ k : ZMod q, k * ((p : ZMod q) - 1) ≠ 0 → k * ((p : ZMod q) + 1) ≠ 0 →
        yamamotoI p k = yamamotoI q' k) := by
  have hG := isospectral_imp_yamamotoG_eq p p' hiso
  have hdouble : ∀ k : ZMod q,
      (if k * ((p : ZMod q) - 1) = 0 then (1 : ℕ) else 0) +
      (if k * ((p : ZMod q) + 1) = 0 then 1 else 0) =
      (if k * ((p' : ZMod q) - 1) = 0 then 1 else 0) +
      (if k * ((p' : ZMod q) + 1) = 0 then 1 else 0) := by
    intro k
    have h1 := tendsto_double_pole_yamamotoG hq p k
    have h2 := tendsto_double_pole_yamamotoG hq p' k
    have hev : (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) ^ 2 * yamamotoG q p z) =ᶠ[𝓝[≠] (xi q (-(k.val : ℤ)))]
        (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) ^ 2 * yamamotoG q p' z) := by
      filter_upwards [eventually_pow_ne_one_nhdsWithin q hq (xi q (-(k.val : ℤ)))] with z hz
      rw [hG z hz]
    have heqC := tendsto_nhds_unique (h1.congr' hev) h2
    by_cases h1' : k * ((p : ZMod q) - 1) = 0 <;> by_cases h2' : k * ((p : ZMod q) + 1) = 0 <;>
    by_cases h3' : k * ((p' : ZMod q) - 1) = 0 <;> by_cases h4' : k * ((p' : ZMod q) + 1) = 0 <;>
    simp [h1', h2', h3', h4'] at heqC ⊢
    all_goals norm_num at heqC
  have hchoose : ∃ ε : Bool, let q' : (ZMod q)ˣ := signUnit ε * p'
      (∀ k : ZMod q, k * ((p : ZMod q) - 1) = 0 ↔ k * ((q' : ZMod q) - 1) = 0) ∧
      (∀ k : ZMod q, k * ((p : ZMod q) + 1) = 0 ↔ k * ((q' : ZMod q) + 1) = 0) := by
    rcases cyclic_annihilator_pair_eq ((p : ZMod q) - 1) ((p : ZMod q) + 1)
        ((p' : ZMod q) - 1) ((p' : ZMod q) + 1) hdouble with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨true, ?_, ?_⟩
      · simpa [signUnit] using h1
      · simpa [signUnit] using h2
    · refine ⟨false, ?_, ?_⟩
      · intro k
        have : k * (((signUnit false * p' : (ZMod q)ˣ) : ZMod q) - 1) = -(k * ((p' : ZMod q) + 1)) := by
          simp [signUnit]; ring
        rw [this, neg_eq_zero]
        exact h1 k
      · intro k
        have : k * (((signUnit false * p' : (ZMod q)ˣ) : ZMod q) + 1) = -(k * ((p' : ZMod q) - 1)) := by
          simp [signUnit]; ring
        rw [this, neg_eq_zero]
        exact h2 k
  obtain ⟨ε, h1, h2⟩ := hchoose
  let q' : (ZMod q)ˣ := signUnit ε * p'
  have hiso' : Isospectral (![1, p] : Omega 2 q) (![1, q'] : Omega 2 q) := by
    have hq'_iso : Isometric (![1, p'] : Omega 2 q) (![1, q'] : Omega 2 q) := by
      apply isometric_unit_pair_of_rel
      cases ε <;> simp [q', signUnit]
    have hspec := isometric_imp_isospectral _ _ hq'_iso
    intro z hz
    rw [hiso z hz, hspec z hz]
  have hG' := isospectral_imp_yamamotoG_eq p q' hiso'
  refine ⟨ε, h1, h2,
    annihilator_eq_imp_gcd_eq _ _ h1,
    annihilator_eq_imp_gcd_eq _ _ h2, ?_⟩
  intro k hm hp
  have hm' : k * ((q' : ZMod q) - 1) ≠ 0 := (h1 k).not.mp hm
  have hp' : k * ((q' : ZMod q) + 1) ≠ 0 := (h2 k).not.mp hp
  have ht1 := tendsto_simple_pole_yamamotoG hq p k hm hp
  have ht2 := tendsto_simple_pole_yamamotoG hq q' k hm' hp'
  have hev : (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) * yamamotoG q p z) =ᶠ[𝓝[≠] (xi q (-(k.val : ℤ)))]
      (fun z : ℂ => (1 - xi q (k.val : ℤ) * z) * yamamotoG q q' z) := by
    filter_upwards [eventually_pow_ne_one_nhdsWithin q hq (xi q (-(k.val : ℤ)))] with z hz
    rw [hG' z hz]
  have heqC := tendsto_nhds_unique (ht1.congr' hev) ht2
  have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  have hmul : (Complex.I / 2 : ℂ) * (yamamotoI p k : ℂ) = (Complex.I / 2 : ℂ) * (yamamotoI q' k : ℂ) := by
    linear_combination heqC
  have hC : (yamamotoI p k : ℂ) = (yamamotoI q' k : ℂ) := mul_left_cancel₀ hI2 hmul
  exact Complex.ofReal_injective hC

end LauretLinowitz.Proofs
