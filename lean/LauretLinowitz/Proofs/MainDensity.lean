module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.Genericity
public import LauretLinowitz.Proofs.OrbitDenom
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Main Density Theorem (Theorem 1.1)

Assembles:
- `isometric_implies_isospectral`: classical isometry implies isospectrality.
- `thm_1_1_power_saving_of`: power-saving bound `1 - U_n(x) ≤ C x^{-1/6 + δ}` for `n ≥ 3, x ≥ 2`.
- `thm_1_1_one_seventh_of`: explicit `1 - U_n(x) ≤ C x^{-1/7}` for `n ≥ 3, x ≥ 2`.
- `thm_1_1_tendsto_one_of`: `lim_{x → ∞} U_n(x) = 1` for `n ≥ 3`.
- `thm_1_1_dim1_proved`: `U_1(x) = 1` for `x ≥ 1`.
- `thm_1_1_all_dim_given_dim3_of`: all-dimension `lim_{x → ∞} U_n(x) = 1` for `n ≥ 1` given `n = 2`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz
open Filter

/-! ### Part 1: Isometry Implies Isospectrality -/

private lemma xi_eq_of_zmod_eq {q : ℕ} (hq : 1 ≤ q) {a b : ℤ}
    (h : (a : ZMod q) = (b : ZMod q)) : xi q a = xi q b := by
  have hdvd : (q : ℤ) ∣ a - b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) q).mp (by rw [Int.cast_sub, h, sub_self])
  obtain ⟨m, hm⟩ := hdvd
  have ha : a = b + (q : ℤ) * m := by linarith
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  simp only [xi, ha, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((b : ℂ) + (q : ℂ) * (m : ℂ)) / (q : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / (q : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hq0]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Classical lens-space isometry implies isospectrality. -/
theorem isometric_implies_isospectral {n q : ℕ} (hq : 1 ≤ q)
    {s t : Omega n q} (hiso : Isometric s t) : Isospectral s t := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨σ, ε, c, hst⟩ := hiso
  intro z _
  simp only [spectralGenFun]
  congr 1
  -- Bijection `h ↦ ((h : ZMod q) * (c⁻¹ : (ZMod q)ˣ)).val` on `Finset.range q`.
  symm
  refine Finset.sum_bij
    (fun h _ => (((h : ZMod q) * (c : ZMod q)).val : ℕ)) ?_ ?_ ?_ ?_
  · intro h _
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro h₁ hh₁ h₂ hh₂ heq
    have h1lt : h₁ < q := Finset.mem_range.mp hh₁
    have h2lt : h₂ < q := Finset.mem_range.mp hh₂
    have hz : ((h₁ : ZMod q) * (c : ZMod q)) = ((h₂ : ZMod q) * (c : ZMod q)) :=
      ZMod.val_injective q heq
    have hcinv : (c : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hzeq : (h₁ : ZMod q) = (h₂ : ZMod q) := by
      calc (h₁ : ZMod q) = ((h₁ : ZMod q) * (c : ZMod q)) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) := by
            rw [mul_assoc, hcinv, mul_one]
        _ = ((h₂ : ZMod q) * (c : ZMod q)) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hz]
        _ = (h₂ : ZMod q) := by rw [mul_assoc, hcinv, mul_one]
    have hv := congrArg ZMod.val hzeq
    simpa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] using hv
  · intro h' hh'
    have h'lt : h' < q := Finset.mem_range.mp hh'
    refine ⟨(((h' : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)).val : ℕ),
      Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    have hcinv : ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [ZMod.natCast_zmod_val, mul_assoc, hcinv, mul_one, ZMod.val_natCast_of_lt h'lt]
  · intro h _
    simp only [spectralTerm]
    set h' : ℕ := ((h : ZMod q) * (c : ZMod q)).val
    rw [← Equiv.prod_comp σ]
    apply Finset.prod_congr rfl
    intro j _
    have hj := hst j
    have hval_eq : (((h : ℤ) * (((t (σ j) : ZMod q).val : ℕ) : ℤ) : ℤ) : ZMod q) =
        (signZMod (ε j) : ZMod q) * (((h' : ℤ) * (((s j : ZMod q).val : ℕ) : ℤ) : ℤ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hj]
      have hsu : ((signUnit (ε j) : (ZMod q)ˣ) : ZMod q) = signZMod (ε j) := by
        cases ε j <;> simp [signUnit, signZMod]
      simp only [Units.val_mul, hsu]
      ring
    cases hε : ε j with
    | true =>
      rw [hε] at hval_eq
      simp only [signZMod, ↓reduceIte, one_mul] at hval_eq
      have hpos := xi_eq_of_zmod_eq hq hval_eq
      have hneg : xi q (-((h : ℤ) * (((t (σ j) : ZMod q).val : ℕ) : ℤ))) =
          xi q (-((h' : ℤ) * (((s j : ZMod q).val : ℕ) : ℤ))) :=
        xi_eq_of_zmod_eq hq (by rw [Int.cast_neg, Int.cast_neg, hval_eq])
      rw [hpos, hneg]
    | false =>
      rw [hε] at hval_eq
      simp only [signZMod, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hval_eq
      have h1 : (((h : ℤ) * (((t (σ j) : ZMod q).val : ℕ) : ℤ) : ℤ) : ZMod q) =
          ((-((h' : ℤ) * (((s j : ZMod q).val : ℕ) : ℤ)) : ℤ) : ZMod q) := by
        simpa [Int.cast_neg] using hval_eq
      have h2 : ((-((h : ℤ) * (((t (σ j) : ZMod q).val : ℕ) : ℤ)) : ℤ) : ZMod q) =
          (((h' : ℤ) * (((s j : ZMod q).val : ℕ) : ℤ) : ℤ) : ZMod q) := by
        rw [Int.cast_neg, hval_eq, neg_neg]
      rw [xi_eq_of_zmod_eq hq h1, xi_eq_of_zmod_eq hq h2, mul_comm]

/-! ### Part 2: Spectral Uniqueness Class Counting Helpers -/

private lemma nonUnique_invariant (n q : ℕ) (hq : 1 ≤ q) :
    IsIsometryInvariant {s : Omega n q | ¬ IsSpectrallyUnique s} := by
  intro s t hiso hs htu
  apply hs
  intro u hsu
  have htu_spec : Isospectral t u := by
    have hts := isometric_implies_isospectral hq ((isometric_equivalence n q).symm hiso)
    intro z hz
    exact (hts z hz).trans (hsu z hz)
  exact (isometric_equivalence n q).trans hiso (htu u htu_spec)

private lemma lensCount_sub_uniqueCount (n q : ℕ) (hq : 1 ≤ q) :
    lensCount n q - uniqueCount n q =
      Nat.card {L : LensClass n q //
        ∃ s ∈ {s : Omega n q | ¬ IsSpectrallyUnique s},
          Quotient.mk (isometricSetoid n q) s = L} := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [lensCount, uniqueCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  have hcompl :
      (Finset.univ : Finset (LensClass n q)).card -
        (Finset.univ.filter fun L : LensClass n q => IsSpectrallyUniqueClass L).card =
      (Finset.univ.filter fun L : LensClass n q => ¬ IsSpectrallyUniqueClass L).card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (LensClass n q)))
      (p := fun L => IsSpectrallyUniqueClass L)
    omega
  rw [← Finset.card_univ, hcompl]
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  refine Quotient.inductionOn L fun s => ?_
  constructor
  · intro hnot
    refine ⟨s, ?_, rfl⟩
    intro hsu
    apply hnot
    intro s' t hs'L hs't
    have hss' : Isometric s s' := Quotient.exact hs'L.symm
    have hst : Isospectral s t := by
      have h1 := isometric_implies_isospectral hq hss'
      intro z hz; exact (h1 z hz).trans (hs't z hz)
    exact (isometric_equivalence n q).trans ((isometric_equivalence n q).symm hss') (hsu t hst)
  · rintro ⟨s', hs', hs'L⟩ huniq
    apply hs'
    intro t ht
    exact huniq s' t hs'L ht

private lemma uniqueCount_le_lensCount (n q : ℕ) (hq : 1 ≤ q) :
    uniqueCount n q ≤ lensCount n q := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [uniqueCount, lensCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

private lemma cumulativeUniqueness_le_one (n : ℕ) (x : ℝ) :
    cumulativeUniqueness n x ≤ 1 := by
  simp only [cumulativeUniqueness]
  set D := ∑ q ∈ Finset.Icc 1 (Nat.floor x), (lensCount n q : ℝ)
  set N := ∑ q ∈ Finset.Icc 1 (Nat.floor x), (uniqueCount n q : ℝ)
  by_cases hD0 : D = 0
  · rw [hD0, div_zero]; norm_num
  · have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    rw [div_le_one hD_pos]
    apply Finset.sum_le_sum
    intro q hq
    exact_mod_cast uniqueCount_le_lensCount n q (Finset.mem_Icc.mp hq).1

private lemma cumulativeUniqueness_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ cumulativeUniqueness n x := by
  simp only [cumulativeUniqueness]
  apply div_nonneg <;> exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-! ### Part 3: Theorem 1.1 (`n ≥ 3` Power-Saving, `x^{-1/7}`, and `Tendsto 1`) -/

/-- Theorem 1.1 (power-saving bound): for every `n ≥ 3` and every `δ > 0`,
there exists `C > 0` such that `1 - U_n(x) ≤ C x^{-1/6 + δ}` for all `x ≥ 2`. -/
theorem thm_1_1_power_saving_of (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (h_recon : ∀ κ : ℝ, 0 < κ →
      ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
        (∀ q : ℕ, q₂ ≤ q → 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ)) ∧
        ∀ q : ℕ, q₂ ≤ q → ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
          IsSpectrallyUnique s)
    (h_bad : ∀ κ : ℝ, 0 < κ →
      ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q₂ ≤ q →
        (Nat.card {s : Omega n q // s ∉ GenericSet n q α κ hn} : ℝ) /
          ((Nat.totient q : ℝ) ^ n) ≤
        C * ((q : ℝ) ^ (-α + η) +
             (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
             (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
             (q : ℝ) ^ (-(1 / 4 : ℝ) + η))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      1 - cumulativeUniqueness n x ≤ C * x ^ (-(1 / 6 : ℝ) + δ) := by
  classical
  -- Choose `α = 1/6`, `κ = min (δ / 12) (1 / 100)`, `η = min (δ / 4) (1 / 100)`.
  set α : ℝ := 1 / 6
  set κ : ℝ := min (δ / 12) (1 / 100)
  set η : ℝ := min (δ / 4) (1 / 100)
  have hα : 0 < α := by norm_num [α]
  have hκ : 0 < κ := lt_min (by linarith) (by norm_num)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hκ_le1 : κ ≤ δ / 12 := min_le_left _ _
  have hκ_le2 : κ ≤ 1 / 100 := min_le_right _ _
  have hη_le1 : η ≤ δ / 4 := min_le_left _ _
  have hη_le2 : η ≤ 1 / 100 := min_le_right _ _
  have hsum_ak : α + 2 * κ < 1 / 5 := by linarith
  obtain ⟨q_r, hqr3, hrecon_spec⟩ := h_recon κ hκ
  obtain ⟨q_b, hqb3, hbad_spec⟩ := h_bad κ hκ
  have hrecon := (hrecon_spec α hα hsum_ak).2
  obtain ⟨C_bad, hC_bad_pos, hbad⟩ := hbad_spec α hα hsum_ak η hη
  set Q₀ : ℕ := max (max q_r q_b) 3
  have hQ₀_ge3 : 3 ≤ Q₀ := le_max_right _ _
  have hQ₀_qr : q_r ≤ Q₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hQ₀_qb : q_b ≤ Q₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  -- Per-`q` bound on `lensCount n q - uniqueCount n q` for `q ≥ Q₀`.
  set C_q : ℝ := 4 * C_bad + (2 : ℝ) ^ n * (n.factorial : ℝ)
  have hC_q_pos : 0 < C_q := by positivity
  have hbad_class_ge : ∀ q : ℕ, Q₀ ≤ q →
      ((lensCount n q - uniqueCount n q : ℕ) : ℝ) ≤
        C_q * (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by
    intro q hq
    have hq3 : 3 ≤ q := le_trans hQ₀_ge3 hq
    have hq1 : 1 ≤ q := by omega
    have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have hphi_pos_r : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
    have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    rw [lensCount_sub_uniqueCount n q hq1]
    have horb := (lem_6_1_orbit_bounds_proved n q hn hq3).2.2.1
      {s : Omega n q | ¬ IsSpectrallyUnique s} (nonUnique_invariant n q hq1)
    -- `¬ IsSpectrallyUnique s → s ∉ GenericSet n q α κ hn` for `q ≥ Q₀`.
    have hsub_bad : Nat.card {s : Omega n q // s ∈ {s : Omega n q | ¬ IsSpectrallyUnique s}} ≤
        Nat.card {s : Omega n q // s ∉ GenericSet n q α κ hn} := by
      have : NeZero q := ⟨by omega⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype]
      apply Finset.card_le_card
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      intro hgen
      exact hs (hrecon q (le_trans hQ₀_qr hq) s hgen)
    have hbad_q := hbad q (le_trans hQ₀_qb hq)
    -- Bound each of the 4 rpow terms by `q ^ (-(1/6) + δ)`.
    have h4terms :
        (q : ℝ) ^ (-α + η) +
        (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
        (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
        (q : ℝ) ^ (-(1 / 4 : ℝ) + η) ≤
        4 * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) := by
      have h1 : (q : ℝ) ^ (-α + η) ≤ (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1_r (by linarith)
      have h2 : (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) ≤ (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1_r (by linarith)
      have h3 : (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) ≤ (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1_r (by linarith)
      have h4 : (q : ℝ) ^ (-(1 / 4 : ℝ) + η) ≤ (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1_r (by linarith)
      linarith
    have hcard_le :
        (Nat.card {s : Omega n q // s ∈ {s : Omega n q | ¬ IsSpectrallyUnique s}} : ℝ) ≤
          4 * C_bad * (Nat.totient q : ℝ) ^ n * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) := by
      have hsub_r : (Nat.card {s : Omega n q // s ∈ {s : Omega n q | ¬ IsSpectrallyUnique s}} : ℝ) ≤
          (Nat.card {s : Omega n q // s ∉ GenericSet n q α κ hn} : ℝ) := by exact_mod_cast hsub_bad
      have hmul := (div_le_iff₀ (pow_pos hphi_pos_r n)).mp hbad_q
      have hcomb : C_bad * ((q : ℝ) ^ (-α + η) +
          (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
          (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
          (q : ℝ) ^ (-(1 / 4 : ℝ) + η)) * (Nat.totient q : ℝ) ^ n ≤
          4 * C_bad * (Nat.totient q : ℝ) ^ n * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) := by
        have hstep := mul_le_mul_of_nonneg_left h4terms (le_of_lt hC_bad_pos)
        have hstep2 := mul_le_mul_of_nonneg_right hstep (pow_nonneg (le_of_lt hphi_pos_r) n)
        linarith
      linarith
    -- First term of `horb`: divide by `2^{n-1} n! φ(q) ≥ φ(q)`.
    have hden_ge_phi : (Nat.totient q : ℝ) ≤
        (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ) := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
      have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have h2f : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) := by nlinarith
      nlinarith
    have hterm1 :
        (Nat.card {s : Omega n q // s ∈ {s : Omega n q | ¬ IsSpectrallyUnique s}} : ℝ) /
          ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ)) ≤
        4 * C_bad * (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by
      have hdiv1 :
          (Nat.card {s : Omega n q // s ∈ {s : Omega n q | ¬ IsSpectrallyUnique s}} : ℝ) /
            ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ)) ≤
          (4 * C_bad * (Nat.totient q : ℝ) ^ n * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ)) /
            (Nat.totient q : ℝ) := by
        calc _ ≤ (Nat.card {s : Omega n q // s ∈ {s : Omega n q | ¬ IsSpectrallyUnique s}} : ℝ) /
                  (Nat.totient q : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hphi_pos_r hden_ge_phi
          _ ≤ _ := div_le_div_of_nonneg_right hcard_le (le_of_lt hphi_pos_r)
      have hphi_cancel :
          (4 * C_bad * (Nat.totient q : ℝ) ^ n * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ)) /
            (Nat.totient q : ℝ) =
          4 * C_bad * (Nat.totient q : ℝ) ^ (n - 1) * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) := by
        have hpow : (Nat.totient q : ℝ) ^ n =
            (Nat.totient q : ℝ) ^ (n - 1) * (Nat.totient q : ℝ) := by
          have hs : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hs, pow_succ]
        rw [hpow]
        field_simp [hphi_pos_r.ne']
      have hphi_pow_le : (Nat.totient q : ℝ) ^ (n - 1) ≤ (q : ℝ) ^ (n - 1) :=
        pow_le_pow_left₀ (le_of_lt hphi_pos_r) hphi_le (n - 1)
      have hrpow_mul : (q : ℝ) ^ (n - 1) * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) =
          (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by
        rw [← Real.rpow_natCast (q : ℝ) (n - 1), ← Real.rpow_add hq_pos,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        congr 1; ring
      rw [hphi_cancel] at hdiv1
      calc _ ≤ 4 * C_bad * (Nat.totient q : ℝ) ^ (n - 1) * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) := hdiv1
        _ ≤ 4 * C_bad * (q : ℝ) ^ (n - 1) * (q : ℝ) ^ (-(1 / 6 : ℝ) + δ) := by
            have h1 := mul_le_mul_of_nonneg_left hphi_pow_le (by positivity : (0 : ℝ) ≤ 4 * C_bad)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hq_pos) _)
        _ = 4 * C_bad * (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by rw [mul_assoc, hrpow_mul]
    -- Second term of `horb`: `2^n n! φ(q)^{n - 2} ≤ 2^n n! q^{n - 1 - 1/6 + δ}`.
    have hterm2 :
        (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 2) ≤
        (2 : ℝ) ^ n * (n.factorial : ℝ) * (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by
      have h1 : (Nat.totient q : ℝ) ^ (n - 2) ≤ (q : ℝ) ^ (n - 2) :=
        pow_le_pow_left₀ (le_of_lt hphi_pos_r) hphi_le (n - 2)
      have h2 : (q : ℝ) ^ (n - 2) ≤ (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by
        rw [← Real.rpow_natCast (q : ℝ) (n - 2), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le hq_ge1_r (by linarith)
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    calc (Nat.card {L : LensClass n q //
            ∃ s ∈ {s : Omega n q | ¬ IsSpectrallyUnique s},
              Quotient.mk (isometricSetoid n q) s = L} : ℝ)
        ≤ _ := horb
      _ ≤ 4 * C_bad * (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) +
          (2 : ℝ) ^ n * (n.factorial : ℝ) * (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by linarith
      _ = C_q * (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by simp only [C_q]; ring
  -- Finite head `q < Q₀` bound.
  set C_head : ℝ := ∑ q ∈ Finset.Icc 1 Q₀, (lensCount n q : ℝ)
  have hC_head_nn : 0 ≤ C_head := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set C_main : ℝ := (8 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (C_head + C_q)
  set C_final : ℝ := max C_main 100
  refine ⟨C_final, by positivity, ?_⟩
  intro x hx2
  have hx_pos : (0 : ℝ) < x := by linarith
  by_cases hx100 : 100 ≤ x
  · -- Large `x ≥ 100`: use `lem_6_1_denom_lower_proved`.
    set N := Nat.floor x
    have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hdenom_ge := lem_6_1_denom_lower_proved n hn x hx100
    have hdenom_pos : 0 < ∑ q ∈ Finset.Icc 1 N, (lensCount n q : ℝ) := by
      have hlhs : 0 < (1 / ((8 : ℝ) ^ (n - 1) * (n.factorial : ℝ))) * x ^ n := by positivity
      linarith
    have h1_sub : 1 - cumulativeUniqueness n x =
        (∑ q ∈ Finset.Icc 1 N, ((lensCount n q - uniqueCount n q : ℕ) : ℝ)) /
        (∑ q ∈ Finset.Icc 1 N, (lensCount n q : ℝ)) := by
      simp only [cumulativeUniqueness]
      rw [one_sub_div hdenom_pos.ne', ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      rw [Nat.cast_sub (uniqueCount_le_lensCount n q (Finset.mem_Icc.mp hq).1)]
    rw [h1_sub]
    -- Bound numerator `∑_{q=1}^N (lensCount n q - uniqueCount n q)`.
    have hnum_le :
        ∑ q ∈ Finset.Icc 1 N, ((lensCount n q - uniqueCount n q : ℕ) : ℝ) ≤
          C_head + C_q * x ^ ((n : ℝ) - 1 / 6 + δ) := by
      let S_lo := (Finset.Icc 1 N).filter fun q => q < Q₀
      let S_hi := (Finset.Icc 1 N).filter fun q => ¬ q < Q₀
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun q => q < Q₀)]
      have hlo : ∑ q ∈ S_lo, ((lensCount n q - uniqueCount n q : ℕ) : ℝ) ≤ C_head := by
        calc ∑ q ∈ S_lo, ((lensCount n q - uniqueCount n q : ℕ) : ℝ)
            ≤ ∑ q ∈ S_lo, (lensCount n q : ℝ) := by
              apply Finset.sum_le_sum
              intro q _
              exact_mod_cast Nat.sub_le (lensCount n q) (uniqueCount n q)
          _ ≤ ∑ q ∈ Finset.Icc 1 Q₀, (lensCount n q : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro q hq
                simp only [S_lo, Finset.mem_filter, Finset.mem_Icc] at hq
                simp only [Finset.mem_Icc]; omega
              · intro _ _ _; exact Nat.cast_nonneg _
      have hhi : ∑ q ∈ S_hi, ((lensCount n q - uniqueCount n q : ℕ) : ℝ) ≤
          C_q * x ^ ((n : ℝ) - 1 / 6 + δ) := by
        have hexp_pos : (0 : ℝ) ≤ (n : ℝ) - 1 - 1 / 6 + δ := by
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        calc ∑ q ∈ S_hi, ((lensCount n q - uniqueCount n q : ℕ) : ℝ)
            ≤ ∑ q ∈ S_hi, C_q * (q : ℝ) ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by
              apply Finset.sum_le_sum
              intro q hq
              simp only [S_hi, Finset.mem_filter, not_lt] at hq
              exact hbad_class_ge q hq.2
          _ ≤ ∑ _q ∈ S_hi, C_q * x ^ ((n : ℝ) - 1 - 1 / 6 + δ) := by
              apply Finset.sum_le_sum
              intro q hq
              simp only [S_hi, Finset.mem_filter, Finset.mem_Icc] at hq
              have hq_le_x : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hq.1.2) hN_le_x
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le_x hexp_pos) (le_of_lt hC_q_pos)
          _ = (S_hi.card : ℝ) * (C_q * x ^ ((n : ℝ) - 1 - 1 / 6 + δ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ x * (C_q * x ^ ((n : ℝ) - 1 - 1 / 6 + δ)) := by
              have hcard_le : (S_hi.card : ℝ) ≤ x := by
                have hc : S_hi.card ≤ N := by
                  calc S_hi.card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
                    _ = N := by rw [Nat.card_Icc]; omega
                exact le_trans (by exact_mod_cast hc) hN_le_x
              exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = C_q * x ^ ((n : ℝ) - 1 / 6 + δ) := by
              have hmul : x * x ^ ((n : ℝ) - 1 - 1 / 6 + δ) = x ^ ((n : ℝ) - 1 / 6 + δ) := by
                conv_lhs => lhs; rw [← Real.rpow_one x]
                rw [← Real.rpow_add hx_pos]
                congr 1; ring
              calc x * (C_q * x ^ ((n : ℝ) - 1 - 1 / 6 + δ))
                  = C_q * (x * x ^ ((n : ℝ) - 1 - 1 / 6 + δ)) := by ring
                _ = C_q * x ^ ((n : ℝ) - 1 / 6 + δ) := by rw [hmul]
      linarith
    -- Divide by denominator lower bound `x^n / (8^{n-1} n!)`.
    have hxn_pos : (0 : ℝ) < (1 / ((8 : ℝ) ^ (n - 1) * (n.factorial : ℝ))) * x ^ n := by positivity
    have hdiv_step :
        (∑ q ∈ Finset.Icc 1 N, ((lensCount n q - uniqueCount n q : ℕ) : ℝ)) /
          (∑ q ∈ Finset.Icc 1 N, (lensCount n q : ℝ)) ≤
        (8 : ℝ) ^ (n - 1) * (n.factorial : ℝ) *
          (C_head * x ^ (-(n : ℝ)) + C_q * x ^ (-(1 / 6 : ℝ) + δ)) := by
      calc _ ≤ (C_head + C_q * x ^ ((n : ℝ) - 1 / 6 + δ)) /
                ((1 / ((8 : ℝ) ^ (n - 1) * (n.factorial : ℝ))) * x ^ n) := by
              have h1 := div_le_div_of_nonneg_right hnum_le (le_of_lt hdenom_pos)
              have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ C_head + C_q * x ^ ((n : ℝ) - 1 / 6 + δ))
                hxn_pos hdenom_ge
              exact h1.trans h2
        _ = (8 : ℝ) ^ (n - 1) * (n.factorial : ℝ) *
              (C_head / x ^ n + C_q * (x ^ ((n : ℝ) - 1 / 6 + δ) / x ^ n)) := by
            have h8ne : (8 : ℝ) ^ (n - 1) * (n.factorial : ℝ) ≠ 0 := by positivity
            have hxne : x ^ n ≠ 0 := by positivity
            field_simp [h8ne, hxne]
        _ = (8 : ℝ) ^ (n - 1) * (n.factorial : ℝ) *
              (C_head * x ^ (-(n : ℝ)) + C_q * x ^ (-(1 / 6 : ℝ) + δ)) := by
            congr 1
            have h1 : C_head / x ^ n = C_head * x ^ (-(n : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_natCast x n, ← Real.rpow_neg (le_of_lt hx_pos)]
            have h2 : x ^ ((n : ℝ) - 1 / 6 + δ) / x ^ n = x ^ (-(1 / 6 : ℝ) + δ) := by
              rw [← Real.rpow_natCast x n, ← Real.rpow_sub hx_pos]
              congr 1; ring
            rw [h1, h2]
    have hx_ge1 : (1 : ℝ) ≤ x := by linarith
    have hpow_neg_n : x ^ (-(n : ℝ)) ≤ x ^ (-(1 / 6 : ℝ) + δ) := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    calc _ ≤ (8 : ℝ) ^ (n - 1) * (n.factorial : ℝ) *
              (C_head * x ^ (-(1 / 6 : ℝ) + δ) + C_q * x ^ (-(1 / 6 : ℝ) + δ)) := by
            apply hdiv_step.trans
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := mul_le_mul_of_nonneg_left hpow_neg_n hC_head_nn
            linarith
      _ = C_main * x ^ (-(1 / 6 : ℝ) + δ) := by simp only [C_main]; ring
      _ ≤ C_final * x ^ (-(1 / 6 : ℝ) + δ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hx_pos) _)
  · -- Small `2 ≤ x < 100`: `1 - U_n(x) ≤ 1 ≤ 100 * x^{-1/6 + δ} ≤ C_final * x^{-1/6 + δ}`.
    have hU_nn := cumulativeUniqueness_nonneg n x
    have hx_lt100 : x ≤ 100 := by linarith
    have hpow_ge : (1 / 100 : ℝ) ≤ x ^ (-(1 / 6 : ℝ) + δ) := by
      have h1 : x ^ (-1 : ℝ) ≤ x ^ (-(1 / 6 : ℝ) + δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith)
      have h2 : (1 / 100 : ℝ) ≤ x ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ hx_pos hx_lt100
      linarith
    have h100_le : (1 : ℝ) ≤ 100 * x ^ (-(1 / 6 : ℝ) + δ) := by linarith
    have hC_le : (100 : ℝ) * x ^ (-(1 / 6 : ℝ) + δ) ≤ C_final * x ^ (-(1 / 6 : ℝ) + δ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hx_pos) _)
    linarith

/-- Theorem 1.1 (explicit `x^{-1/7}` bound): for every `n ≥ 3`, there exists `C > 0`
such that `1 - U_n(x) ≤ C x^{-1/7}` for all `x ≥ 2`. -/
theorem thm_1_1_one_seventh_of (n : ℕ) (hn : 3 ≤ n)
    (h_recon : ∀ κ : ℝ, 0 < κ →
      ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
        (∀ q : ℕ, q₂ ≤ q → 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ)) ∧
        ∀ q : ℕ, q₂ ≤ q → ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
          IsSpectrallyUnique s)
    (h_bad : ∀ κ : ℝ, 0 < κ →
      ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q₂ ≤ q →
        (Nat.card {s : Omega n q // s ∉ GenericSet n q α κ hn} : ℝ) /
          ((Nat.totient q : ℝ) ^ n) ≤
        C * ((q : ℝ) ^ (-α + η) +
             (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
             (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
             (q : ℝ) ^ (-(1 / 4 : ℝ) + η))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      1 - cumulativeUniqueness n x ≤ C * x ^ (-(1 / 7 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := thm_1_1_power_saving_of n hn (1 / 42 : ℝ) (by norm_num) h_recon h_bad
  refine ⟨C, hC, fun x hx => ?_⟩
  have heq : (-(1 / 6 : ℝ) + 1 / 42 : ℝ) = -(1 / 7 : ℝ) := by norm_num
  rw [← heq]
  exact hbound x hx

/-- Theorem 1.1 (`lim_{x → ∞} U_n(x) = 1` for `n ≥ 3`). -/
theorem thm_1_1_tendsto_one_of (n : ℕ) (hn : 3 ≤ n)
    (h_recon : ∀ κ : ℝ, 0 < κ →
      ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
        (∀ q : ℕ, q₂ ≤ q → 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ)) ∧
        ∀ q : ℕ, q₂ ≤ q → ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
          IsSpectrallyUnique s)
    (h_bad : ∀ κ : ℝ, 0 < κ →
      ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q₂ ≤ q →
        (Nat.card {s : Omega n q // s ∉ GenericSet n q α κ hn} : ℝ) /
          ((Nat.totient q : ℝ) ^ n) ≤
        C * ((q : ℝ) ^ (-α + η) +
             (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
             (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
             (q : ℝ) ^ (-(1 / 4 : ℝ) + η))) :
    Tendsto (cumulativeUniqueness n) atTop (nhds 1) := by
  obtain ⟨C, _, hbound⟩ := thm_1_1_one_seventh_of n hn h_recon h_bad
  have hzero : Tendsto (fun x : ℝ => 1 - cumulativeUniqueness n x) atTop (nhds 0) := by
    have hupper : Tendsto (fun x : ℝ => C * x ^ (-(1 / 7 : ℝ))) atTop (nhds 0) := by
      have ht : Tendsto (fun x : ℝ => x ^ (-(1 / 7 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa using ht.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun x => by linarith [cumulativeUniqueness_le_one n x]
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      exact hbound x hx
  have h1 := hzero.const_sub 1
  simpa using h1

/-! ### Part 4: Dimension 1 (`U_1(x) = 1`) and All-Dimension Assembly -/

/-- Helper: if every isospectral pair at dimension `n` and order `q ≥ 1` is isometric, then
`U_n(x) = 1` for all `x ≥ 1`. -/
private lemma cumulativeUniqueness_eq_one_of_rigid (n : ℕ)
    (hrigid : ∀ q : ℕ, 1 ≤ q → ∀ s t : Omega n q, Isospectral s t → Isometric s t) :
    ∀ x : ℝ, 1 ≤ x → cumulativeUniqueness n x = 1 := by
  intro x hx
  simp only [cumulativeUniqueness]
  have hnum_eq :
      ∑ q ∈ Finset.Icc 1 (Nat.floor x), (uniqueCount n q : ℝ) =
      ∑ q ∈ Finset.Icc 1 (Nat.floor x), (lensCount n q : ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have : NeZero q := ⟨by omega⟩
    have hu_eq : uniqueCount n q = lensCount n q := by
      classical
      rw [uniqueCount, lensCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
      have hall : ∀ L : LensClass n q, IsSpectrallyUniqueClass L := by
        intro L s t _ hiso
        exact hrigid q hq1 s t hiso
      rw [Finset.filter_true_of_mem (fun L _ => hall L), Finset.card_univ]
    rw [hu_eq]
  rw [hnum_eq]
  have h1_mem : 1 ∈ Finset.Icc 1 (Nat.floor x) :=
    Finset.mem_Icc.mpr ⟨le_refl 1, Nat.le_floor (by exact_mod_cast hx)⟩
  have hlc1 : (1 : ℝ) ≤ (lensCount n 1 : ℝ) := by
    have : NeZero (1 : ℕ) := ⟨by decide⟩
    have hne : Nonempty (LensClass n 1) :=
      ⟨Quotient.mk (isometricSetoid n 1) (fun _ => 1)⟩
    have hpos : 1 ≤ lensCount n 1 := Nat.card_pos
    exact_mod_cast hpos
  have hden_pos : 0 < ∑ q ∈ Finset.Icc 1 (Nat.floor x), (lensCount n q : ℝ) := by
    have hle : (lensCount n 1 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 (Nat.floor x), (lensCount n q : ℝ) :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) h1_mem
    linarith
  exact div_self hden_pos.ne'

/-- Theorem 1.1 (dimension 1 case `n = 1`): `U_1(x) = 1` for all `x ≥ 1`. -/
theorem thm_1_1_dim1_proved :
    ∀ x : ℝ, 1 ≤ x → cumulativeUniqueness 1 x = 1 := by
  apply cumulativeUniqueness_eq_one_of_rigid 1
  intro q _ s t _
  refine ⟨1, fun _ => true, t 0 * (s 0)⁻¹, fun j => ?_⟩
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  simp only [Equiv.Perm.coe_one, id_eq, signUnit, ↓reduceIte, one_mul, mul_assoc,
             inv_mul_cancel, mul_one]

/-- Theorem 1.1 (parenthetical all-dimension conclusion `n ≥ 1`):
combining `n = 1`, `n ≥ 3`, and 3-dimensional spectral uniqueness (`n = 2`)
gives `lim_{x → ∞} U_n(x) = 1` for every `n ≥ 1`. -/
theorem thm_1_1_all_dim_given_dim3_of
    (h_dim3 : ∀ q : ℕ, 1 ≤ q → ∀ s t : Omega 2 q, Isospectral s t → Isometric s t)
    (n : ℕ) (hn : 1 ≤ n)
    (h_recon : ∀ (m : ℕ) (hm : 3 ≤ m) (κ : ℝ), 0 < κ →
      ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
        (∀ q : ℕ, q₂ ≤ q → 6 * gcdBound q α * spikeBound m q α κ < (q : ℝ)) ∧
        ∀ q : ℕ, q₂ ≤ q → ∀ s : Omega m q, s ∈ GenericSet m q α κ hm →
          IsSpectrallyUnique s)
    (h_bad : ∀ (m : ℕ) (hm : 3 ≤ m) (κ : ℝ), 0 < κ →
      ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q₂ ≤ q →
        (Nat.card {s : Omega m q // s ∉ GenericSet m q α κ hm} : ℝ) /
          ((Nat.totient q : ℝ) ^ m) ≤
        C * ((q : ℝ) ^ (-α + η) +
             (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
             (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
             (q : ℝ) ^ (-(1 / 4 : ℝ) + η))) :
    Tendsto (cumulativeUniqueness n) atTop (nhds 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (thm_1_1_dim1_proved x hx).symm
  · by_cases hn2 : n = 2
    · subst hn2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact (cumulativeUniqueness_eq_one_of_rigid 2 h_dim3 x hx).symm
    · have hn3 : 3 ≤ n := by omega
      exact thm_1_1_tendsto_one_of n hn3 (h_recon n hn3) (h_bad n hn3)

end LauretLinowitz.Proofs
