module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import LauretLinowitz.Proofs.Residues
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Chowla--Baker--Birch--Wirsing Cotangent Linear Independence (Yamamoto 1980, Lemma 1)

Proves the `ℚ`-linear independence of `{cot(π u / q) | 0 < u < q/2, gcd(u, q) = 1}`
in the symmetric `ZMod q` form used by Yamamoto (1980):
if `f : (ZMod q)ˣ → ℚ` satisfies `∑ u, f u * cot(π * u.val / q) = 0`, then `f u = f (-u)`
for every `u : (ZMod q)ˣ`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz Filter Topology Complex
open scoped Real

/-! ### 1. Basic identities relating `1 / (1 - ξ_q^j)` and `cot(π j / q)` -/

private lemma zmod_unit_ne_zero {q : ℕ} (hq : 3 ≤ q) (u : (ZMod q)ˣ) :
    (u : ZMod q) ≠ 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  exact u.isUnit.ne_zero

private lemma zmod_unit_val_pos {q : ℕ} [NeZero q] (hq : 3 ≤ q) (u : (ZMod q)ˣ) :
    0 < (u : ZMod q).val := by
  by_contra h0
  have hv0 : (u : ZMod q).val = 0 := by omega
  have hu0 : (u : ZMod q) = 0 := by
    rw [← ZMod.natCast_zmod_val (u : ZMod q), hv0, Nat.cast_zero]
  exact zmod_unit_ne_zero hq u hu0

private lemma xi_one_ne_one_of_unit {q : ℕ} [NeZero q] (hq : 3 ≤ q) (u : (ZMod q)ˣ) :
    xi q ((u : ZMod q).val : ℤ) ≠ 1 := by
  have h1 : (1 : ℂ) = xi q 0 := (xi_zero q).symm
  rw [h1, ne_eq, xi_eq_xi_iff q (by omega)]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero]
  exact zmod_unit_ne_zero hq u

private lemma inv_one_sub_xi_eq_cot {q : ℕ} [NeZero q] (hq : 3 ≤ q) (u : (ZMod q)ˣ) :
    (1 - xi q ((u : ZMod q).val : ℤ))⁻¹ =
      (1 / 2 : ℂ) + (Complex.I / 2) * Complex.cot (↑Real.pi * (((u : ZMod q).val : ℂ) / (q : ℂ))) := by
  have hne : 1 - xi q ((u : ZMod q).val : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (xi_one_ne_one_of_unit hq u).symm
  have hcot := Complex.cot_pi_eq_exp_ratio (((u : ZMod q).val : ℂ) / (q : ℂ))
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (((u : ZMod q).val : ℂ) / (q : ℂ))) =
      xi q ((u : ZMod q).val : ℤ) := by
    unfold xi
    congr 1
    push_cast
    ring
  rw [hexp] at hcot
  rw [hcot]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hne, hI]
  ring

private lemma real_cot_eq_cos_div_sin (x : ℝ) :
    Real.cot x = Real.cos x / Real.sin x := by
  rw [Real.cot, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div,
    Complex.ofReal_re]

private lemma complex_cot_ofReal (x : ℝ) :
    Complex.cot (x : ℂ) = (Real.cot x : ℂ) := by
  rw [real_cot_eq_cos_div_sin, Complex.cot, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin]

/-! ### 2. Galois invariance in `ℚ(ζ_q)` -/

private lemma galois_invariance_inv_one_sub_xi {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (c : (ZMod q)ˣ → ℚ)
    (h0 : ∑ u : (ZMod q)ˣ, (c u : ℂ) * (1 - xi q ((u : ZMod q).val : ℤ))⁻¹ = 0)
    (k : (ZMod q)ˣ) :
    ∑ u : (ZMod q)ˣ, (c u : ℂ) * (1 - xi q (((k * u : (ZMod q)ˣ) : ZMod q).val : ℤ))⁻¹ = 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  let ζK : CyclotomicField q ℚ := IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ)
  have hζK : IsPrimitiveRoot ζK q := IsCyclotomicExtension.zeta_spec q ℚ (CyclotomicField q ℚ)
  have hirr : Irreducible (Polynomial.cyclotomic q ℚ) := Polynomial.cyclotomic.irreducible_rat hqpos
  have hmin : minpoly ℚ ζK = Polynomial.cyclotomic q ℚ :=
    (hζK.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  let pb : PowerBasis ℚ (CyclotomicField q ℚ) := hζK.powerBasis ℚ
  have hgen : pb.gen = ζK := hζK.powerBasis_gen ℚ
  have mkEmbed : ∀ m : (ZMod q)ˣ,
      ∃ φ : CyclotomicField q ℚ →ₐ[ℚ] ℂ, φ ζK = xi q ((m : ZMod q).val : ℤ) := by
    intro m
    have hprim1 : IsPrimitiveRoot (xi q 1) q := by
      have h := Complex.isPrimitiveRoot_exp q hq0
      convert h using 1
      unfold xi
      simp
    have hcop : Nat.Coprime ((m : ZMod q).val) q := ZMod.val_coe_unit_coprime m
    have hprim : IsPrimitiveRoot (xi q ((m : ZMod q).val : ℤ)) q := by
      have hpow : (xi q 1) ^ ((m : ZMod q).val) = xi q ((m : ZMod q).val : ℤ) := by
        unfold xi
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [← hpow]
      exact hprim1.pow_of_coprime _ hcop
    have haeval : Polynomial.aeval (xi q ((m : ZMod q).val : ℤ)) (minpoly ℚ pb.gen) = 0 := by
      rw [hgen, hmin, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact hprim.isRoot_cyclotomic hqpos
    refine ⟨pb.lift (xi q ((m : ZMod q).val : ℤ)) haeval, ?_⟩
    rw [← hgen]
    exact pb.lift_gen _ haeval
  let x : CyclotomicField q ℚ :=
    ∑ u : (ZMod q)ˣ, algebraMap ℚ (CyclotomicField q ℚ) (c u) * (1 - ζK ^ ((u : ZMod q).val))⁻¹
  have map_x : ∀ (m : (ZMod q)ˣ) (φ : CyclotomicField q ℚ →ₐ[ℚ] ℂ),
      φ ζK = xi q ((m : ZMod q).val : ℤ) →
      φ x = ∑ u : (ZMod q)ˣ, (c u : ℂ) * (1 - xi q (((m * u : (ZMod q)ˣ) : ZMod q).val : ℤ))⁻¹ := by
    intro m φ hφ
    simp only [x, map_sum, map_mul, AlgHom.commutes, map_inv₀, map_sub, map_one, map_pow, hφ]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hrat : (algebraMap ℚ ℂ (c u) : ℂ) = (c u : ℂ) := rfl
    rw [hrat]
    congr 2
    have hpow : (xi q ((m : ZMod q).val : ℤ)) ^ ((u : ZMod q).val) =
        xi q (((m : ZMod q).val : ℤ) * ((u : ZMod q).val : ℤ)) := by
      unfold xi
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hmod : ((((m : ZMod q).val : ℤ) * ((u : ZMod q).val : ℤ) : ℤ) : ZMod q) =
        ((((m * u : (ZMod q)ˣ) : ZMod q).val : ℤ) : ZMod q) := by
      simp [Units.val_mul]
    rw [hpow, xi_eq_of_zmod_eq q hq0 _ _ hmod]
  obtain ⟨φ1, hφ1⟩ := mkEmbed 1
  obtain ⟨φk, hφk⟩ := mkEmbed k
  have hφ1_x : φ1 x = 0 := by
    rw [map_x 1 φ1 hφ1]
    simpa only [one_mul] using h0
  have hx0 : x = 0 := φ1.toRingHom.injective (by
    rw [map_zero]
    exact hφ1_x)
  rw [← map_x k φk hφk, hx0, map_zero]

/-! ### 3. Evaluation of `∑ j, ψ j * cot(π j / q) = (2 q / π) * L(ψ, 1)` for odd `ψ` -/

private lemma dirichletChar_norm_le_one {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖ψ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hpow : ψ (u : ZMod q) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
      rw [← map_pow]
      have hu : (u : (ZMod q)ˣ) ^ (Fintype.card (ZMod q)ˣ) = 1 := pow_card_eq_one
      have hu' : ((u : ZMod q) ^ (Fintype.card (ZMod q)ˣ)) = 1 := by
        rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
      rw [hu', map_one]
    have hnorm : ‖ψ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    have h1 : ‖ψ (u : ZMod q)‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖ψ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) < 1 :=
          pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
        linarith
      · have : 1 < ‖ψ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) :=
          one_lt_pow₀ hgt hpos.ne'
        linarith
    linarith
  · rw [MulChar.map_nonunit ψ ha, norm_zero]
    exact zero_le_one

private lemma dirichletChar_sum_Ico_eq_zero {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :
    ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) = 0 := by
  have hsum : ∑ a : ZMod q, ψ a = 0 := MulChar.sum_eq_zero_of_ne_one hψ
  have hrange : ∑ j ∈ Finset.range q, ψ (j : ZMod q) = 0 := by
    rw [← hsum]
    symm
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a₁ _ a₂ _ h
      rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, h]
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨(j : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt hj⟩
    · intro a _; rw [ZMod.natCast_zmod_val]
  have h0 : ψ (0 : ZMod q) = 0 := by
    by_cases hq1 : q = 1
    · subst hq1
      exact False.elim (hψ (Subsingleton.elim ψ 1))
    · have : ¬ IsUnit (0 : ZMod q) := by
        have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq1
        exact not_isUnit_zero
      exact MulChar.map_nonunit ψ this
  have hqpos : 0 < q := NeZero.pos q
  have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hrange
  simp only [Nat.cast_zero, h0, zero_add] at hrange
  exact hrange

private lemma rpow_sub_bound {t T x : ℝ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |t ^ (-(1 + x)) - T ^ (-(1 + x))| ≤ 2 * (T - t) / (t * T) := by
  have ht0 : 0 < t := by linarith
  have hT0 : 0 < T := by linarith
  have hle : T ^ (-(1 + x)) ≤ t ^ (-(1 + x)) := by
    rw [Real.rpow_neg hT0.le, Real.rpow_neg ht0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht0 _)
      (Real.rpow_le_rpow ht0.le htT (by linarith))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hu0 : 0 < t / T := div_pos ht0 hT0
  have hu1 : t / T ≤ 1 := (div_le_one hT0).mpr htT
  have hup : (t / T) ^ (2 : ℝ) ≤ (t / T) ^ (1 + x) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  have htp : t ^ (-(1 + x)) ≤ t⁻¹ := by
    rw [Real.rpow_neg ht0.le]
    have h1 : t ≤ t ^ (1 + x) := by
      calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (1 + x) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    exact inv_anti₀ ht0 h1
  have hfact : t ^ (-(1 + x)) - T ^ (-(1 + x)) = t ^ (-(1 + x)) * (1 - (t / T) ^ (1 + x)) := by
    rw [mul_sub, mul_one, Real.div_rpow ht0.le hT0.le, Real.rpow_neg ht0.le, Real.rpow_neg hT0.le]
    field_simp [(Real.rpow_pos_of_pos ht0 _).ne', (Real.rpow_pos_of_pos hT0 _).ne']
  have h1sub : 1 - (t / T) ^ (1 + x) ≤ 2 * (T - t) / T := by
    have hsq : (t / T) ^ (2 : ℝ) = (t / T) ^ (2 : ℕ) := Real.rpow_two (t / T)
    have h2 : 1 - (t / T) ^ (2 : ℕ) = (1 - t / T) * (1 + t / T) := by ring
    have h3 : 1 - t / T = (T - t) / T := by field_simp [hT0.ne']
    have h4 : 0 ≤ (T - t) / T := div_nonneg (by linarith) hT0.le
    have h5 : 1 + t / T ≤ 2 := by linarith
    calc 1 - (t / T) ^ (1 + x)
        ≤ 1 - (t / T) ^ (2 : ℝ) := by linarith
      _ = (T - t) / T * (1 + t / T) := by rw [hsq, h2, h3]
      _ ≤ (T - t) / T * 2 := mul_le_mul_of_nonneg_left h5 h4
      _ = 2 * (T - t) / T := by ring
  have hnn : 0 ≤ 1 - (t / T) ^ (1 + x) := by
    have : (t / T) ^ (1 + x) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by linarith)
    linarith
  calc t ^ (-(1 + x)) - T ^ (-(1 + x))
      = t ^ (-(1 + x)) * (1 - (t / T) ^ (1 + x)) := hfact
    _ ≤ t⁻¹ * (2 * (T - t) / T) :=
          mul_le_mul htp h1sub hnn (inv_nonneg.mpr ht0.le)
    _ = 2 * (T - t) / (t * T) := by field_simp [ht0.ne', hT0.ne']

/-- Block sum `B_n(x) = ∑_{j=1}^{q-1} ψ(j) / (j + q n)^(1 + x)`. -/
private noncomputable def charBlockSum {q : ℕ} (ψ : DirichletCharacter ℂ q) (x : ℝ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) * (((j + q * n : ℝ) ^ (-(1 + x)) : ℝ) : ℂ)

private lemma charBlockSum_norm_bound {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    ‖charBlockSum ψ x n‖ ≤ if n = 0 then (q : ℝ) else 2 / (n : ℝ) ^ 2 := by
  split_ifs with hn0
  · subst hn0
    unfold charBlockSum
    calc ‖∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) * (((j + q * (0 : ℕ) : ℝ) ^ (-(1 + x)) : ℝ) : ℂ)‖
        ≤ ∑ j ∈ Finset.Ico 1 q, ‖ψ (j : ZMod q) * (((j + q * (0 : ℕ) : ℝ) ^ (-(1 + x)) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Ico 1 q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
          have hpow : (j : ℝ) ^ (-(1 + x)) ≤ 1 := by
            rw [Real.rpow_neg (by positivity)]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hj1 (by linarith))
          have hψle := dirichletChar_norm_le_one ψ (j : ZMod q)
          have hsimp : (j : ℝ) + (q : ℝ) * ((0 : ℕ) : ℝ) = (j : ℝ) := by simp
          rw [hsimp]
          nlinarith [norm_nonneg (ψ (j : ZMod q))]
      _ ≤ (q : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : q - 1 ≤ q)
  · have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hsum0 := dirichletChar_sum_Ico_eq_zero ψ hψ
    have hrew : charBlockSum ψ x n =
        ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
          ((((j + q * n : ℝ) ^ (-(1 + x)) - ((q * (n + 1) : ℕ) : ℝ) ^ (-(1 + x)) : ℝ) : ℂ)) := by
      unfold charBlockSum
      have hsub : ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) * ((((q * (n + 1) : ℕ) : ℝ) ^ (-(1 + x)) : ℝ) : ℂ) = 0 := by
        rw [← Finset.sum_mul, hsum0, zero_mul]
      rw [← sub_zero (∑ j ∈ Finset.Ico 1 q, _), ← hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hrew]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
    calc ‖∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
            ((((j + q * n : ℝ) ^ (-(1 + x)) - ((q * (n + 1) : ℕ) : ℝ) ^ (-(1 + x)) : ℝ) : ℂ))‖
        ≤ ∑ j ∈ Finset.Ico 1 q,
            ‖ψ (j : ZMod q) *
              ((((j + q * n : ℝ) ^ (-(1 + x)) - ((q * (n + 1) : ℕ) : ℝ) ^ (-(1 + x)) : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Ico 1 q, (2 / ((q : ℝ) * (n : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have ht1 : (1 : ℝ) ≤ (j : ℝ) + (q : ℝ) * (n : ℝ) := by
            have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
            have : (0 : ℝ) ≤ (q : ℝ) * (n : ℝ) := by positivity
            linarith
          have htT : (j : ℝ) + (q : ℝ) * (n : ℝ) ≤ ((q * (n + 1) : ℕ) : ℝ) := by
            push_cast
            have : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hj.2.le
            nlinarith
          have hbd := rpow_sub_bound ht1 htT hx0 hx1
          have hdiff : ((q * (n + 1) : ℕ) : ℝ) - ((j : ℝ) + (q : ℝ) * (n : ℝ)) ≤ (q : ℝ) := by
            push_cast
            have : (0 : ℝ) ≤ (j : ℝ) := by positivity
            nlinarith
          have hden : (q : ℝ) * (n : ℝ) * ((q : ℝ) * (n : ℝ)) ≤
              ((j : ℝ) + (q : ℝ) * (n : ℝ)) * ((q * (n + 1) : ℕ) : ℝ) := by
            push_cast
            have h1 : (q : ℝ) * (n : ℝ) ≤ (j : ℝ) + (q : ℝ) * (n : ℝ) := by
              have : (0 : ℝ) ≤ (j : ℝ) := by positivity
              linarith
            have h2 : (q : ℝ) * (n : ℝ) ≤ (q : ℝ) * ((n : ℝ) + 1) := by nlinarith
            exact mul_le_mul h1 h2 (by positivity) (by linarith)
          have hfrac : 2 * (((q * (n + 1) : ℕ) : ℝ) - ((j : ℝ) + (q : ℝ) * (n : ℝ))) /
              (((j : ℝ) + (q : ℝ) * (n : ℝ)) * ((q * (n + 1) : ℕ) : ℝ)) ≤
              2 / ((q : ℝ) * (n : ℝ) ^ 2) := by
            calc 2 * (((q * (n + 1) : ℕ) : ℝ) - ((j : ℝ) + (q : ℝ) * (n : ℝ))) /
                  (((j : ℝ) + (q : ℝ) * (n : ℝ)) * ((q * (n + 1) : ℕ) : ℝ))
                ≤ 2 * (q : ℝ) / ((q : ℝ) * (n : ℝ) * ((q : ℝ) * (n : ℝ))) := by
                  apply div_le_div₀ (by positivity) (by linarith) (by positivity) hden
              _ = 2 / ((q : ℝ) * (n : ℝ) ^ 2) := by
                  field_simp [hq_pos.ne', hn_rpos.ne']
          have hψle := dirichletChar_norm_le_one ψ (j : ZMod q)
          calc ‖ψ (j : ZMod q)‖ *
                |((j : ℝ) + (q : ℝ) * (n : ℝ)) ^ (-(1 + x)) - ((q * (n + 1) : ℕ) : ℝ) ^ (-(1 + x))|
              ≤ 1 * (2 / ((q : ℝ) * (n : ℝ) ^ 2)) :=
                mul_le_mul hψle (hbd.trans hfrac) (abs_nonneg _) zero_le_one
            _ = 2 / ((q : ℝ) * (n : ℝ) ^ 2) := one_mul _
      _ ≤ 2 / (n : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hq1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : q - 1 ≤ q)
          calc ((q - 1 : ℕ) : ℝ) * (2 / ((q : ℝ) * (n : ℝ) ^ 2))
              ≤ (q : ℝ) * (2 / ((q : ℝ) * (n : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hq1 (by positivity)
            _ = 2 / (n : ℝ) ^ 2 := by field_simp [hq_pos.ne', hn_rpos.ne']

private lemma LFunction_eq_tsum_charBlockSum_of_pos {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (ψ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    ψ.LFunction ((1 + x : ℝ) : ℂ) = ∑' n : ℕ, charBlockSum ψ x n := by
  have hs : 1 < (((1 + x : ℝ) : ℂ)).re := by simp [hx]
  rw [ψ.LFunction_eq_LSeries hs, LSeries]
  have hsumm : LSeriesSummable (fun m : ℕ => ψ (m : ZMod q)) ((1 + x : ℝ) : ℂ) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hs
  have hterm : ∀ m : ℕ, LSeries.term (fun m : ℕ => ψ (m : ZMod q)) ((1 + x : ℝ) : ℂ) m =
      if m = 0 then 0 else ψ (m : ZMod q) * (((m : ℝ) ^ (-(1 + x)) : ℝ) : ℂ) := by
    intro m
    by_cases hm : m = 0
    · simp [LSeries.term, hm]
    · simp only [LSeries.term, hm, ↓reduceIte]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hmpos.le]
  have hsumm_term : Summable (fun m : ℕ => LSeries.term (fun m : ℕ => ψ (m : ZMod q)) ((1 + x : ℝ) : ℂ) m) :=
    hsumm
  let f : ℕ → ℂ := fun m => LSeries.term (fun m : ℕ => ψ (m : ZMod q)) ((1 + x : ℝ) : ℂ) m
  let e : ℕ × Fin q ≃ ℕ :=
    { toFun := fun p => p.2.val + q * p.1
      invFun := fun m => (m / q, ⟨m % q, Nat.mod_lt m (by omega)⟩)
      left_inv := fun ⟨n, j⟩ => by
        ext
        · simp [Nat.add_mul_div_left _ _ (by omega : 0 < q), Nat.div_eq_of_lt j.isLt]
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun m => by
        dsimp
        rw [add_comm]
        exact Nat.div_add_mod m q }
  have hcomp : Summable (f ∘ e) := hsumm_term.comp_injective e.injective
  rw [← Equiv.tsum_eq e f]
  have hprod : ∑' p : ℕ × Fin q, f (e p) = ∑' n : ℕ, ∑' j : Fin q, f (e (n, j)) :=
    hcomp.tsum_prod' (fun _ => Summable.of_finite)
  rw [hprod]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  change ∑ j : Fin q, f (j.val + q * n) = charBlockSum ψ x n
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j + q * n)) q]
  have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0_zero : f (0 + q * n) = 0 := by
    simp only [f, hterm, zero_add]
    split_ifs with hqn
    · rfl
    · have hcast : ((q * n : ℕ) : ZMod q) = 0 := by simp
      have hnon : ¬ IsUnit (0 : ZMod q) := by
        have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
        exact not_isUnit_zero
      rw [hcast, MulChar.map_nonunit ψ hnon, zero_mul]
  rw [h0_zero, zero_add]
  unfold charBlockSum
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  have hne0 : j + q * n ≠ 0 := by omega
  simp only [f, hterm, hne0, ↓reduceIte]
  have hcast : ((j + q * n : ℕ) : ZMod q) = (j : ZMod q) := by simp
  rw [hcast]
  congr 2
  push_cast
  rfl

private lemma summable_block_bound (q : ℕ) :
    Summable (fun n : ℕ => if n = 0 then (q : ℝ) else 2 / (n : ℝ) ^ 2) := by
  have h2 : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp
    simpa [div_eq_mul_inv, mul_comm] using hp.mul_left 2
  refine Summable.congr_cofinite h2 ?_
  change ∀ᶠ n : ℕ in Filter.cofinite, (2 / (n : ℝ) ^ 2) = (if n = 0 then (q : ℝ) else 2 / (n : ℝ) ^ 2)
  rw [Filter.eventually_cofinite]
  exact (Set.finite_singleton 0).subset fun n hn => by
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
    by_contra hne
    exact hn (by simp [hne])

private lemma LFunction_one_eq_tsum_charBlockSum {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :
    ψ.LFunction 1 = ∑' n : ℕ, charBlockSum ψ 0 n := by
  have hlim_tsum : Tendsto (fun x : ℝ => ∑' n : ℕ, charBlockSum ψ x n)
      (𝓝[>] 0) (𝓝 (∑' n : ℕ, charBlockSum ψ 0 n)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_block_bound q) (fun n => ?_) ?_
    · unfold charBlockSum
      refine tendsto_finsetSum _ fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hpos : (0 : ℝ) < (j : ℝ) + (q : ℝ) * (n : ℝ) := by positivity
      have hcont : Continuous (fun x : ℝ => (((j + q * n : ℝ) ^ (-(1 + x)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.rpow (continuous_const.add continuous_id).neg (fun _ => Or.inl hpos.ne'))
      exact (tendsto_const_nhds.mul (hcont.tendsto 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx n
      exact charBlockSum_norm_bound hq ψ hψ hx.1.le hx.2.le n
  have hlim_L : Tendsto (fun x : ℝ => ψ.LFunction ((1 + x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (ψ.LFunction 1)) := by
    have hcont : ContinuousAt ψ.LFunction 1 :=
      (ψ.differentiableAt_LFunction 1 (Or.inr hψ)).continuousAt
    have harg : Tendsto (fun x : ℝ => ((1 + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous (fun x : ℝ => ((1 + x : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp harg
  have hev : (fun x : ℝ => ψ.LFunction ((1 + x : ℝ) : ℂ)) =ᶠ[𝓝[>] 0]
      (fun x : ℝ => ∑' n : ℕ, charBlockSum ψ x n) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact LFunction_eq_tsum_charBlockSum_of_pos hq ψ hx
  exact tendsto_nhds_unique (hlim_L.congr' hev) hlim_tsum

private lemma odd_char_cot_sum_eq_LFunction {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (ψ : DirichletCharacter ℂ q) (hodd : ψ (-1) = -1) :
    (Real.pi : ℂ) * ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
        Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))) =
      2 * (q : ℂ) * ψ.LFunction 1 := by
  have hψ : ψ ≠ 1 := by
    intro h
    rw [h, MulChar.one_apply (isUnit_one.neg)] at hodd
    norm_num at hodd
  have hq0 : q ≠ 0 := by omega
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hmem : ∀ j ∈ Finset.Ico 1 q, ((j : ℂ) / (q : ℂ)) ∈ integerComplement := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    intro ⟨m, hm⟩
    have hm' : (j : ℂ) = (m : ℂ) * (q : ℂ) := by
      rw [hm]; field_simp [hqC]
    have hZ : (j : ℤ) = m * (q : ℤ) := by exact_mod_cast hm'
    have hj0 : 0 < (j : ℤ) := by omega
    have hjq : (j : ℤ) < (q : ℤ) := by omega
    have hm0 : 0 < m := by nlinarith
    nlinarith
  let S : ℕ → ℂ := fun N =>
    ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
      ((q : ℂ) / (j : ℂ) + ∑ n ∈ Finset.range N,
        ((q : ℂ) / ((j : ℂ) - (q : ℂ) * ((n + 1 : ℕ) : ℂ)) +
         (q : ℂ) / ((j : ℂ) + (q : ℂ) * ((n + 1 : ℕ) : ℂ))))
  have hlim_S_left : Tendsto S atTop
      (𝓝 ((Real.pi : ℂ) * ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
        Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))))) := by
    rw [Finset.mul_sum]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hz := hmem j hj
    have hrep := cot_series_rep' hz
    have hsumm := summable_cotTerm hz
    have hhas : HasSum (fun n : ℕ =>
        (1 / ((j : ℂ) / (q : ℂ) - ((n + 1 : ℕ) : ℂ)) +
         1 / ((j : ℂ) / (q : ℂ) + ((n + 1 : ℕ) : ℂ))))
        ((Real.pi : ℂ) * Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))) -
          1 / ((j : ℂ) / (q : ℂ))) := by
      rw [hrep]
      simpa [cotTerm, Nat.cast_add, Nat.cast_one] using hsumm.hasSum
    have htend := hhas.tendsto_sum_nat
    have htend' : Tendsto (fun N : ℕ =>
        (q : ℂ) / (j : ℂ) + ∑ n ∈ Finset.range N,
          ((q : ℂ) / ((j : ℂ) - (q : ℂ) * ((n + 1 : ℕ) : ℂ)) +
           (q : ℂ) / ((j : ℂ) + (q : ℂ) * ((n + 1 : ℕ) : ℂ))))
        atTop (𝓝 ((Real.pi : ℂ) * Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))))) := by
      have h1 := tendsto_const_nhds (x := (q : ℂ) / (j : ℂ)) |>.add htend
      have hval : (q : ℂ) / (j : ℂ) +
          ((Real.pi : ℂ) * Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))) -
            1 / ((j : ℂ) / (q : ℂ))) =
          (Real.pi : ℂ) * Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))) := by
        rw [one_div_div]; ring
      rw [hval] at h1
      refine h1.congr fun N => ?_
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1 <;> field_simp [hqC]
    have hmul := tendsto_const_nhds (x := ψ (j : ZMod q)) |>.mul htend'
    simpa [mul_left_comm] using hmul
  have hB0 : ∀ n : ℕ, charBlockSum ψ 0 n =
      ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) / ((j : ℂ) + (q : ℂ) * (n : ℂ)) := by
    intro n
    unfold charBlockSum
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hpos : (0 : ℝ) < (j : ℝ) + (q : ℝ) * (n : ℝ) := by positivity
    rw [add_zero, Real.rpow_neg_one, Complex.ofReal_inv, div_eq_mul_inv]
    push_cast
    rfl
  have hneg_sum : ∀ n : ℕ,
      ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) / ((j : ℂ) - (q : ℂ) * ((n + 1 : ℕ) : ℂ)) =
      charBlockSum ψ 0 n := by
    intro n
    rw [hB0 n]
    refine Finset.sum_bij (fun j _ => q - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨q - j, by rw [Finset.mem_Ico]; omega, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hcast_qsub : (((q - j : ℕ) : ZMod q)) = -(j : ZMod q) := by
        rw [Nat.cast_sub hj.2.le, ZMod.natCast_self, zero_sub]
      have hψneg : ψ (((q - j : ℕ) : ZMod q)) = -ψ (j : ZMod q) := by
        rw [hcast_qsub, show -(j : ZMod q) = (-1 : ZMod q) * (j : ZMod q) by ring,
          map_mul, hodd, neg_one_mul]
      have hden : ((j : ℂ) - (q : ℂ) * ((n + 1 : ℕ) : ℂ)) =
          -(((q - j : ℕ) : ℂ) + (q : ℂ) * (n : ℂ)) := by
        rw [Nat.cast_sub hj.2.le]
        push_cast
        ring
      rw [hψneg, hden, div_neg, neg_div]
  have hS_eq : ∀ N : ℕ, S N =
      (q : ℂ) * (2 * ∑ n ∈ Finset.range N, charBlockSum ψ 0 n + charBlockSum ψ 0 N) := by
    intro N
    simp only [S]
    have hsplit_sum :
        ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
          ((q : ℂ) / (j : ℂ) + ∑ n ∈ Finset.range N,
            ((q : ℂ) / ((j : ℂ) - (q : ℂ) * ((n + 1 : ℕ) : ℂ)) +
             (q : ℂ) / ((j : ℂ) + (q : ℂ) * ((n + 1 : ℕ) : ℂ)))) =
        (q : ℂ) * (charBlockSum ψ 0 0 +
          ∑ n ∈ Finset.range N, (charBlockSum ψ 0 n + charBlockSum ψ 0 (n + 1))) := by
      have h0 : ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) * ((q : ℂ) / (j : ℂ)) =
          (q : ℂ) * charBlockSum ψ 0 0 := by
        rw [hB0 0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.cast_zero, mul_zero, add_zero]
        ring
      have h1 : ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
          ∑ n ∈ Finset.range N,
            ((q : ℂ) / ((j : ℂ) - (q : ℂ) * ((n + 1 : ℕ) : ℂ)) +
             (q : ℂ) / ((j : ℂ) + (q : ℂ) * ((n + 1 : ℕ) : ℂ))) =
          (q : ℂ) * ∑ n ∈ Finset.range N, (charBlockSum ψ 0 n + charBlockSum ψ 0 (n + 1)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← hneg_sum n, hB0 (n + 1), ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [mul_add, ← h0, ← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have htele : ∀ M : ℕ,
        charBlockSum ψ 0 0 +
          ∑ n ∈ Finset.range M, (charBlockSum ψ 0 n + charBlockSum ψ 0 (n + 1)) =
        2 * ∑ n ∈ Finset.range M, charBlockSum ψ 0 n + charBlockSum ψ 0 M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linear_combination ih
    rw [hsplit_sum, htele N]
  have hsumm_B0 : Summable (fun n : ℕ => charBlockSum ψ 0 n) :=
    Summable.of_norm_bounded (summable_block_bound q)
      (fun n => charBlockSum_norm_bound hq ψ hψ le_rfl zero_le_one n)
  have hlim_S_right : Tendsto S atTop (𝓝 (2 * (q : ℂ) * ψ.LFunction 1)) := by
    have h1 := hsumm_B0.hasSum.tendsto_sum_nat
    have h2 := hsumm_B0.tendsto_atTop_zero
    have h3 : Tendsto (fun N : ℕ => (q : ℂ) * (2 * ∑ n ∈ Finset.range N, charBlockSum ψ 0 n +
        charBlockSum ψ 0 N)) atTop
        (𝓝 ((q : ℂ) * (2 * (∑' n : ℕ, charBlockSum ψ 0 n) + 0))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul h1).add h2)
    rw [add_zero, ← LFunction_one_eq_tsum_charBlockSum hq ψ hψ] at h3
    have hrew : (q : ℂ) * (2 * ψ.LFunction 1) = 2 * (q : ℂ) * ψ.LFunction 1 := by ring
    rw [hrew] at h3
    exact h3.congr (fun N => (hS_eq N).symm)
  exact tendsto_nhds_unique hlim_S_left hlim_S_right

/-! ### 4. Main Lemma 1 and Cotangent Independence Theorem -/

/-- Yamamoto (1980, Lemma 1): if `c : (ZMod q)ˣ → ℚ` is odd (`c (-u) = -c u`) and
`∑ u, c u / (1 - ξ_q^u) = 0`, then `c = 0`. -/
theorem yamamoto_lemma_1 {q : ℕ} [NeZero q] (hq : 3 ≤ q) (c : (ZMod q)ˣ → ℚ)
    (hodd : ∀ u : (ZMod q)ˣ, c (-u) = -c u)
    (hsum : ∑ u : (ZMod q)ˣ, (c u : ℂ) * (1 - xi q ((u : ZMod q).val : ℤ))⁻¹ = 0) :
    ∀ u : (ZMod q)ˣ, c u = 0 := by
  have hq0 : q ≠ 0 := by omega
  have hgal : ∀ k : (ZMod q)ˣ,
      ∑ v : (ZMod q)ˣ, (c (k * v) : ℂ) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹ = 0 := by
    intro k
    have hk := galois_invariance_inv_one_sub_xi hq c hsum k⁻¹
    rw [← hk]
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun u => ?_
    simp
  have hchar_zero : ∀ χ : DirichletCharacter ℂ q,
      ∑ w : (ZMod q)ˣ, χ (w : ZMod q) * (c w : ℂ) = 0 := by
    intro χ
    by_cases heven : χ (-1 : ZMod q) = 1
    · have hneg : ∑ w : (ZMod q)ˣ, χ (w : ZMod q) * (c w : ℂ) =
          -(∑ w : (ZMod q)ˣ, χ (w : ZMod q) * (c w : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod q)ˣ) _ _ fun w => ?_
        have hcast : (((-w : (ZMod q)ˣ) : ZMod q)) = (-1 : ZMod q) * (w : ZMod q) := by
          simp
        rw [Equiv.neg_apply, hcast, map_mul, heven, one_mul, hodd w, Rat.cast_neg, mul_neg, neg_neg]
      have h2 : (2 : ℂ) * (∑ w : (ZMod q)ˣ, χ (w : ZMod q) * (c w : ℂ)) = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have hsq : χ (-1 : ZMod q) ^ 2 = 1 := by
        rw [sq, ← map_mul]
        simp
      have hχodd : χ (-1 : ZMod q) = -1 :=
        (sq_eq_one_iff.mp hsq).resolve_left heven
      let ψ : DirichletCharacter ℂ q := χ⁻¹
      have hψodd : ψ (-1 : ZMod q) = -1 := by
        have hmul : χ (-1 : ZMod q) * ψ (-1 : ZMod q) = 1 := by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_one.neg]
        rw [hχodd] at hmul
        linear_combination -hmul
      have hψ_ne_one : ψ ≠ 1 := by
        intro h
        rw [h, MulChar.one_apply isUnit_one.neg] at hψodd
        norm_num at hψodd
      have hprod_zero :
          (∑ w : (ZMod q)ˣ, χ (w : ZMod q) * (c w : ℂ)) *
          (∑ v : (ZMod q)ˣ, ψ (v : ZMod q) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹) = 0 := by
        have h0 : ∑ k : (ZMod q)ˣ, χ (k : ZMod q) *
            (∑ v : (ZMod q)ˣ, (c (k * v) : ℂ) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hgal k, mul_zero]
        rw [← h0]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        symm
        refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun k => ?_
        change χ (k : ZMod q) * ((c (k * v) : ℂ) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹) =
          χ (((k * v : (ZMod q)ˣ) : ZMod q)) * (c (k * v) : ℂ) *
            (ψ (v : ZMod q) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹)
        have hχmul : χ (((k * v : (ZMod q)ˣ) : ZMod q)) * ψ (v : ZMod q) = χ (k : ZMod q) := by
          rw [Units.val_mul, map_mul, mul_assoc]
          have hv : χ (v : ZMod q) * ψ (v : ZMod q) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply v.isUnit]
          rw [hv, mul_one]
        calc χ (k : ZMod q) * ((c (k * v) : ℂ) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹)
            = (χ (((k * v : (ZMod q)ˣ) : ZMod q)) * ψ (v : ZMod q)) *
                ((c (k * v) : ℂ) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹) := by rw [hχmul]
          _ = χ (((k * v : (ZMod q)ˣ) : ZMod q)) * (c (k * v) : ℂ) *
                (ψ (v : ZMod q) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹) := by ring
      have hfactor_eq :
          ∑ v : (ZMod q)ˣ, ψ (v : ZMod q) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹ =
            (Complex.I / 2) * ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
              Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))) := by
        have hstep1 : ∑ v : (ZMod q)ˣ, ψ (v : ZMod q) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹ =
            (1 / 2 : ℂ) * (∑ v : (ZMod q)ˣ, ψ (v : ZMod q)) +
            (Complex.I / 2) * (∑ v : (ZMod q)ˣ, ψ (v : ZMod q) *
              Complex.cot (↑Real.pi * (((v : ZMod q).val : ℂ) / (q : ℂ)))) := by
          simp_rw [inv_one_sub_xi_eq_cot hq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun v _ => by ring
        have hsumψ : ∑ v : (ZMod q)ˣ, ψ (v : ZMod q) = 0 := by
          have h1 := MulChar.sum_eq_zero_of_ne_one hψ_ne_one
          rw [← h1]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : (ZMod q)ˣ → ZMod q)))]
          · rw [Finset.sum_image (fun a _ b _ h => Units.ext h)]
          · intro a _ ha
            have hnu : ¬ IsUnit a := by
              intro ⟨u, hu⟩
              exact ha (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
            exact MulChar.map_nonunit ψ hnu
        rw [hstep1, hsumψ, mul_zero, zero_add]
        congr 1
        symm
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 q) (fun j : ℕ => IsUnit (j : ZMod q))]
        have hnon : ∑ j ∈ (Finset.Ico 1 q).filter (fun j : ℕ => ¬ IsUnit (j : ZMod q)),
            ψ (j : ZMod q) * Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rw [MulChar.map_nonunit ψ hj.2, zero_mul]
        rw [hnon, add_zero]
        refine Finset.sum_bij (fun j hj => (Finset.mem_filter.mp hj).2.unit) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
          have hval : ((j₁ : ZMod q).val) = ((j₂ : ZMod q).val) := by
            have := congrArg (Units.val : (ZMod q)ˣ → ZMod q) h
            simp only [IsUnit.unit_spec] at this
            rw [this]
          rwa [ZMod.val_natCast_of_lt hj₁.1.2, ZMod.val_natCast_of_lt hj₂.1.2] at hval
        · intro u _
          have hu_pos : 0 < (u : ZMod q).val := zmod_unit_val_pos hq u
          have hu_lt : (u : ZMod q).val < q := ZMod.val_lt (u : ZMod q)
          refine ⟨(u : ZMod q).val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu_pos, hu_lt⟩, ?_⟩, ?_⟩
          · rw [ZMod.natCast_zmod_val]; exact u.isUnit
          · ext; simp
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_Ico] at hj
          simp [ZMod.val_natCast_of_lt hj.1.2]
      have hfactor_ne :
          ∑ v : (ZMod q)ˣ, ψ (v : ZMod q) * (1 - xi q ((v : ZMod q).val : ℤ))⁻¹ ≠ 0 := by
        rw [hfactor_eq]
        have hL := odd_char_cot_sum_eq_LFunction hq ψ hψodd
        have hLne : ψ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hψ_ne_one
        have hcot_ne : ∑ j ∈ Finset.Ico 1 q, ψ (j : ZMod q) *
            Complex.cot (↑Real.pi * ((j : ℂ) / (q : ℂ))) ≠ 0 := by
          intro hzero
          rw [hzero, mul_zero] at hL
          have h2q : (2 * (q : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hq0)
          exact hLne ((mul_eq_zero.mp hL.symm).resolve_left h2q)
        exact mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num)) hcot_ne
      exact (mul_eq_zero.mp hprod_zero).resolve_right hfactor_ne
  intro u
  have horth : ∑ χ : DirichletCharacter ℂ q,
      χ ((u : ZMod q)⁻¹) * (∑ w : (ZMod q)ˣ, χ (w : ZMod q) * (c w : ℂ)) = 0 :=
    Finset.sum_eq_zero fun χ _ => by rw [hchar_zero χ, mul_zero]
  simp_rw [Finset.mul_sum] at horth
  rw [Finset.sum_comm] at horth
  have heval : ∑ w : (ZMod q)ˣ,
      (∑ χ : DirichletCharacter ℂ q, χ ((u : ZMod q)⁻¹) * (χ (w : ZMod q) * (c w : ℂ))) =
      ((Nat.totient q : ℂ)) * (c u : ℂ) := by
    have hinner : ∀ w : (ZMod q)ˣ,
        ∑ χ : DirichletCharacter ℂ q, χ ((u : ZMod q)⁻¹) * (χ (w : ZMod q) * (c w : ℂ)) =
        (if (u : ZMod q) = (w : ZMod q) then (Nat.totient q : ℂ) else 0) * (c w : ℂ) := by
      intro w
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (w : ZMod q)]
    simp_rw [hinner]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu
      have : (u : ZMod q) ≠ (w : ZMod q) := fun h => hwu (Units.ext h.symm)
      simp [this]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  rw [heval] at horth
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have hcC : (c u : ℂ) = 0 := (mul_eq_zero.mp horth).resolve_left hphi_ne
  exact_mod_cast hcC

/-- Corollary of Yamamoto Lemma 1 in `ZMod q` multiset form:
if `f : (ZMod q)ˣ → ℚ` satisfies `∑ u, f u * cot(π * u.val / q) = 0`,
then `f u = f (-u)` for every `u : (ZMod q)ˣ`. -/
theorem cotangent_sum_zero_imp_even {q : ℕ} [NeZero q] (hq : 3 ≤ q) (f : (ZMod q)ˣ → ℚ)
    (hsum : ∑ u : (ZMod q)ˣ, (f u : ℝ) * Real.cot (Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) = 0) :
    ∀ u : (ZMod q)ˣ, f u = f (-u) := by
  let c : (ZMod q)ˣ → ℚ := fun u => f u - f (-u)
  have hodd : ∀ u : (ZMod q)ˣ, c (-u) = -c u := by
    intro u; simp [c]
  have hcot_neg : ∀ u : (ZMod q)ˣ,
      Real.cot (Real.pi * (((-u : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
      -Real.cot (Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) := by
    intro u
    have hu_pos : 0 < (u : ZMod q).val := zmod_unit_val_pos hq u
    have hu_lt : (u : ZMod q).val < q := ZMod.val_lt (u : ZMod q)
    have hval_neg : (((-u : (ZMod q)ˣ) : ZMod q).val) = q - (u : ZMod q).val := by
      have hcast : (((q - (u : ZMod q).val : ℕ) : ZMod q)) = ((-u : (ZMod q)ˣ) : ZMod q) := by
        rw [Nat.cast_sub hu_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, Units.val_neg]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hval_neg, Nat.cast_sub hu_lt.le]
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : Real.pi * ((q : ℝ) - ((u : ZMod q).val : ℝ)) / (q : ℝ) =
        Real.pi - Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ) := by
      field_simp [hqR]
    rw [harg, real_cot_eq_cos_div_sin, real_cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
  have hsum_c_real : ∑ u : (ZMod q)ˣ,
      (c u : ℝ) * Real.cot (Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) = 0 := by
    have hneg_sum : ∑ u : (ZMod q)ˣ,
        (f (-u) : ℝ) * Real.cot (Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) = 0 := by
      have h1 : ∑ u : (ZMod q)ˣ,
          (f (-u) : ℝ) * Real.cot (Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) =
          -(∑ u : (ZMod q)ˣ,
            (f u : ℝ) * Real.cot (Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod q)ˣ) _ _ fun u => ?_
        simp only [Equiv.neg_apply, neg_neg, hcot_neg u, mul_neg]
      rw [h1, hsum, neg_zero]
    simp only [c, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hsum, hneg_sum, sub_self]
  have hsum_c_xi : ∑ u : (ZMod q)ˣ, (c u : ℂ) * (1 - xi q ((u : ZMod q).val : ℤ))⁻¹ = 0 := by
    have hsum_c_zero : ∑ u : (ZMod q)ˣ, (c u : ℂ) = 0 := by
      have h1 : ∑ u : (ZMod q)ˣ, (c u : ℂ) = -(∑ u : (ZMod q)ˣ, (c u : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod q)ˣ) _ _ fun u => ?_
        simp [hodd u]
      have h2 : (2 : ℂ) * (∑ u : (ZMod q)ˣ, (c u : ℂ)) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp_rw [inv_one_sub_xi_eq_cot hq, mul_add, Finset.sum_add_distrib]
    have hpart1 : ∑ u : (ZMod q)ˣ, (c u : ℂ) * (1 / 2 : ℂ) = 0 := by
      rw [← Finset.sum_mul, hsum_c_zero, zero_mul]
    have hpart2 : ∑ u : (ZMod q)ˣ,
        (c u : ℂ) * ((Complex.I / 2) * Complex.cot (↑Real.pi * (((u : ZMod q).val : ℂ) / (q : ℂ)))) = 0 := by
      have hrew : ∑ u : (ZMod q)ˣ,
          (c u : ℂ) * ((Complex.I / 2) * Complex.cot (↑Real.pi * (((u : ZMod q).val : ℂ) / (q : ℂ)))) =
          (Complex.I / 2) * ((∑ u : (ZMod q)ˣ,
            (c u : ℝ) * Real.cot (Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.ofReal_mul, ← complex_cot_ofReal]
        have harg : ((Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ) : ℝ) : ℂ) =
            ↑Real.pi * (((u : ZMod q).val : ℂ) / (q : ℂ)) := by
          push_cast; rw [mul_div_assoc]
        rw [harg]
        push_cast
        ring
      rw [hrew, hsum_c_real, Complex.ofReal_zero, mul_zero]
    rw [hpart1, hpart2, add_zero]
  intro u
  have hcu := yamamoto_lemma_1 hq c hodd hsum_c_xi u
  exact sub_eq_zero.mp hcu

end LauretLinowitz.Proofs
