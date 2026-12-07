module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.Genericity
public import LauretLinowitz.Proofs.CRTLift
public import LauretLinowitz.Proofs.FejerAndPrimes
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Units

@[expose] public section

/-!
# Theorem 4.3: Pigeonhole Prime Band-Ladder Spike-Matching Theorem

Proves:
- `thm_4_3_bad_band_claim_proved`: every non-tiny angle `β` (`‖β‖_𝕋 ≥ M / L_{B - 1}`)
  has at most one bad dyadic prime band index `r ∈ {0, ..., B - 1}`.
- `thm_4_3_band_ladder_of`: full Theorem 4.3 (uniform `q₀ = q₀(n, κ)` across all
  `α > 0` with `α + 2κ < 1/5`), parametrized on `lem_2_1_phi_eq` and
  `eq_2_6_modulus_identity`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz
open scoped Real

/-! ### 1. General `K`-band bad-band claim (serves both `K = 2` and `K = 4`) -/

def kPrimeBand (K L q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter fun p => Nat.Prime p ∧ L < K * p ∧ ¬ p ∣ q

private lemma bl_signUnit_coe {q : ℕ} (b : Bool) :
    ((signUnit b : (ZMod q)ˣ) : ZMod q) = signZMod b := by
  cases b <;> simp [signUnit, signZMod]

lemma indexTriple_finite_bl (n : ℕ) : Finite (IndexTriple n) := by
  refine Finite.of_injective (fun t : IndexTriple n => (t.i, t.j, t.σ)) ?_
  intro a b h; cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma kPrimeBand_two_eq (L q : ℕ) : kPrimeBand 2 L q = primeBand L q := rfl

private lemma band_step_le {B M : ℕ} {L : ℕ → ℕ} (hM : 2 ≤ M)
    (hLstep : ∀ r : ℕ, r + 1 < B → (9 : ℝ) * (M : ℝ) * (L (r + 1) : ℝ) ≤ (L r : ℝ))
    {r₁ r₂ : ℕ} (hr₂ : r₂ < B) (hle : r₁ ≤ r₂) :
    (L r₂ : ℝ) ≤ (L r₁ : ℝ) := by
  induction r₂ with
  | zero =>
    have h0 : r₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    by_cases heq : r₁ = k + 1
    · subst heq; exact le_rfl
    · have hk_le : r₁ ≤ k := by omega
      have hstep := hLstep k hr₂
      have h9M : (1 : ℝ) ≤ (9 : ℝ) * (M : ℝ) := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have h1 : (L (k + 1) : ℝ) ≤ (L k : ℝ) := by
        have hnonneg : (0 : ℝ) ≤ (L (k + 1) : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact h1.trans (ih (by omega) hk_le)

private lemma band_step_lt {B M : ℕ} {L : ℕ → ℕ} (hM : 2 ≤ M)
    (hLstep : ∀ r : ℕ, r + 1 < B → (9 : ℝ) * (M : ℝ) * (L (r + 1) : ℝ) ≤ (L r : ℝ))
    {r₁ r₂ : ℕ} (hr₂ : r₂ < B) (hlt : r₁ < r₂) :
    (9 : ℝ) * (M : ℝ) * (L r₂ : ℝ) ≤ (L r₁ : ℝ) := by
  have h1 : (L r₂ : ℝ) ≤ (L (r₁ + 1) : ℝ) := band_step_le hM hLstep hr₂ (by omega)
  have h2 : (9 : ℝ) * (M : ℝ) * (L (r₁ + 1) : ℝ) ≤ (L r₁ : ℝ) := hLstep r₁ (by omega)
  have h9M_nonneg : (0 : ℝ) ≤ (9 : ℝ) * (M : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left h1 h9M_nonneg).trans h2

private lemma bad_band_claim_general (K B M q : ℕ) (L : ℕ → ℕ) (β : ℝ)
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hM : 2 ≤ M)
    (hLpos : ∀ r : ℕ, r < B → 1 ≤ L r)
    (hLstep : ∀ r : ℕ, r + 1 < B → (9 : ℝ) * (M : ℝ) * (L (r + 1) : ℝ) ≤ (L r : ℝ))
    (hLK : (M : ℝ) < (L (B - 1) : ℝ) / (K : ℝ))
    (hβ : (M : ℝ) / (L (B - 1) : ℝ) ≤ distToInt β)
    (r₁ r₂ : ℕ) (hr₁ : r₁ < B) (hr₂ : r₂ < B) (hlt : r₁ < r₂)
    (hbad₁ : Real.pi ^ 2 * (L r₁ : ℝ) / (2 * (M : ℝ)) <
      (((kPrimeBand K (L r₁) q).filter fun p : ℕ =>
        distToInt ((p : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ)) :
    ¬ (Real.pi ^ 2 * (L r₂ : ℝ) / (2 * (M : ℝ)) <
      (((kPrimeBand K (L r₂) q).filter fun p : ℕ =>
        distToInt ((p : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hLr1_pos : (0 : ℝ) < (L r₁ : ℝ) := by exact_mod_cast hLpos r₁ hr₁
  have hLr2_pos : (0 : ℝ) < (L r₂ : ℝ) := by exact_mod_cast hLpos r₂ hr₂
  have hLB_pos : (0 : ℝ) < (L (B - 1) : ℝ) := by exact_mod_cast hLpos (B - 1) (by omega)
  have hsub1 : (kPrimeBand K (L r₁) q).filter (fun p : ℕ => distToInt ((p : ℝ) * β) ≤ 1 / (2 * (M : ℝ))) ⊆
      (Finset.Icc 1 (Nat.floor (L r₁ : ℝ))).filter (fun k : ℕ => distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))) := by
    intro p hp
    simp only [Finset.mem_filter, kPrimeBand, Nat.floor_natCast] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have hIcc_gt : Real.pi ^ 2 * (L r₁ : ℝ) / (2 * (M : ℝ)) <
      (((Finset.Icc 1 (Nat.floor (L r₁ : ℝ))).filter fun k : ℕ =>
        distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ) :=
    lt_of_lt_of_le hbad₁ (by exact_mod_cast Finset.card_le_card hsub1)
  -- Contrapositive of Lemma 4.2 (clean) yields some h ∈ {1, ..., M - 1} with ‖h β‖_𝕋 < M / L_{r₁}
  have hex_h : ∃ h : ℕ, 1 ≤ h ∧ h ≤ M - 1 ∧ distToInt ((h : ℝ) * β) < (M : ℝ) / (L r₁ : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hclean := lem_4_2_fejer_clean_proved M hM (L r₁ : ℝ) (by exact_mod_cast hLpos r₁ hr₁) β hnone
    linarith
  -- Choose minimal such h
  classical
  set h := Nat.find hex_h
  have hh_spec : 1 ≤ h ∧ h ≤ M - 1 ∧ distToInt ((h : ℝ) * β) < (M : ℝ) / (L r₁ : ℝ) :=
    Nat.find_spec hex_h
  have hh_min : ∀ h' : ℕ, h' < h → ¬ (1 ≤ h' ∧ h' ≤ M - 1 ∧ distToInt ((h' : ℝ) * β) < (M : ℝ) / (L r₁ : ℝ)) :=
    fun h' hlt' => Nat.find_min hex_h hlt'
  -- Rule out h = 1 using hβ and L(B - 1) ≤ L(r₁)
  have hLB_le_r1 : (L (B - 1) : ℝ) ≤ (L r₁ : ℝ) := band_step_le hM hLstep (by omega) (by omega)
  have hh_ge2 : 2 ≤ h := by
    by_contra hlt2
    have hh1 : h = 1 := by omega
    have hdist1 : distToInt ((h : ℝ) * β) = distToInt β := by simp [hh1]
    have hdiv_le : (M : ℝ) / (L r₁ : ℝ) ≤ (M : ℝ) / (L (B - 1) : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hMpos) hLB_pos hLB_le_r1
    linarith [hh_spec.2.2]
  set w : ℤ := round ((h : ℝ) * β)
  set θ : ℝ := (h : ℝ) * β - (w : ℝ)
  have hθ_abs : |θ| = distToInt ((h : ℝ) * β) := rfl
  have hθ_lt : |θ| < (M : ℝ) / (L r₁ : ℝ) := hθ_abs.trans_lt hh_spec.2.2
  -- Show gcd(|w|, h) = 1 by minimality of h
  have hcop_wh : Nat.Coprime w.natAbs h := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := Nat.gcd w.natAbs h
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hg_ge2 : 2 ≤ g := by omega
    have hg_dvd_h : g ∣ h := Nat.gcd_dvd_right _ _
    have hg_dvd_w : g ∣ w.natAbs := Nat.gcd_dvd_left _ _
    set h' := h / g
    have hh'_pos : 1 ≤ h' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_h) hg_pos
    have hh'_lt : h' < h := Nat.div_lt_self (by omega) (by omega)
    have hgw_z : (g : ℤ) ∣ w := Int.ofNat_dvd_left.mpr hg_dvd_w
    set w' : ℤ := w / (g : ℤ)
    have hg_r_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hh'_mul : (g : ℝ) * (h' : ℝ) = (h : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hg_dvd_h
    have hw'_mul : (g : ℝ) * (w' : ℝ) = (w : ℝ) := by
      exact_mod_cast Int.mul_ediv_cancel' hgw_z
    have hdiff : (h' : ℝ) * β - (w' : ℝ) = θ / (g : ℝ) := by
      rw [eq_div_iff (ne_of_gt hg_r_pos)]
      have h1 : ((h' : ℝ) * β - (w' : ℝ)) * (g : ℝ) = ((g : ℝ) * (h' : ℝ)) * β - (g : ℝ) * (w' : ℝ) := by ring
      rw [h1, hh'_mul, hw'_mul]
    have hdist' : distToInt ((h' : ℝ) * β) < (M : ℝ) / (L r₁ : ℝ) := by
      calc distToInt ((h' : ℝ) * β)
          ≤ |(h' : ℝ) * β - (w' : ℝ)| := distToInt_le_abs_sub_int _ w'
        _ = |θ / (g : ℝ)| := by rw [hdiff]
        _ = |θ| / (g : ℝ) := by rw [abs_div, abs_of_pos hg_r_pos]
        _ ≤ |θ| / 1 := by
            apply div_le_div_of_nonneg_left (abs_nonneg θ) zero_lt_one
            exact_mod_cast (by omega : 1 ≤ g)
        _ = |θ| := div_one _
        _ < (M : ℝ) / (L r₁ : ℝ) := hθ_lt
    exact hh_min h' hh'_lt ⟨hh'_pos, by omega, hdist'⟩
  -- Show EVERY prime p in kPrimeBand K (L r₂) q has distToInt (p * β) > 1 / (2 M)
  have hempty : ((kPrimeBand K (L r₂) q).filter fun p : ℕ =>
      distToInt ((p : ℝ) * β) ≤ 1 / (2 * (M : ℝ))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    simp only [kPrimeBand, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨_, hp_le⟩, hp_prime, hKp, _⟩
    push Not
    -- p > L_{r₂}/K ≥ L_{B-1}/K > M > h
    have hLB_le_r2 : (L (B - 1) : ℝ) ≤ (L r₂ : ℝ) := band_step_le hM hLstep (by omega) (by omega)
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hp_gt_M : (M : ℝ) < (p : ℝ) := by
      have hKp_r : (L r₂ : ℝ) < (K : ℝ) * (p : ℝ) := by exact_mod_cast hKp
      have hdiv : (L r₂ : ℝ) / (K : ℝ) < (p : ℝ) := (div_lt_iff₀ hKpos).mpr (by linarith)
      have hmono : (L (B - 1) : ℝ) / (K : ℝ) ≤ (L r₂ : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_right hLB_le_r2 (le_of_lt hKpos)
      linarith
    have hh_lt_p : h < p := by
      have hMp : M < p := by exact_mod_cast hp_gt_M
      omega
    have hcop_ph : Nat.Coprime p h := by
      rw [hp_prime.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hh_lt_p
    have hcop_pwh : Nat.Coprime (p * w.natAbs) h := hcop_ph.mul_left hcop_wh
    -- Therefore h ∤ p * w in ℤ, so distToInt (p * w / h) ≥ 1 / h
    have hnot_dvd : ¬ ((h : ℤ) ∣ (p : ℤ) * w) := by
      intro hdvd
      have hdvd_nat : h ∣ p * w.natAbs := by
        have h1 : h ∣ ((p : ℤ) * w).natAbs := Int.ofNat_dvd_left.mp hdvd
        simpa [Int.natAbs_mul] using h1
      have hg : h ∣ Nat.gcd (p * w.natAbs) h := Nat.dvd_gcd hdvd_nat (dvd_refl h)
      rw [hcop_pwh.gcd_eq_one] at hg
      have : h ≤ 1 := Nat.le_of_dvd zero_lt_one hg
      omega
    have hh_r_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have hpw_dist : 1 / (h : ℝ) ≤ distToInt (((p : ℝ) * (w : ℝ)) / (h : ℝ)) := by
      set k := round (((p : ℝ) * (w : ℝ)) / (h : ℝ))
      have hne_z : (p : ℤ) * w - k * (h : ℤ) ≠ 0 := by
        intro hz
        apply hnot_dvd
        refine ⟨k, ?_⟩
        linarith
      have hge1_z : (1 : ℤ) ≤ |(p : ℤ) * w - k * (h : ℤ)| := Int.one_le_abs hne_z
      have hge1_r : (1 : ℝ) ≤ |(p : ℝ) * (w : ℝ) - (k : ℝ) * (h : ℝ)| := by exact_mod_cast hge1_z
      unfold distToInt
      have heq : ((p : ℝ) * (w : ℝ)) / (h : ℝ) - (k : ℝ) =
          ((p : ℝ) * (w : ℝ) - (k : ℝ) * (h : ℝ)) / (h : ℝ) := by field_simp
      rw [heq, abs_div, abs_of_pos hh_r_pos]
      exact div_le_div_of_nonneg_right hge1_r (le_of_lt hh_r_pos)
    -- Meanwhile |p * θ / h| ≤ 1 / (9 h)
    have hstep_r : (9 : ℝ) * (M : ℝ) * (L r₂ : ℝ) ≤ (L r₁ : ℝ) := band_step_lt hM hLstep hr₂ hlt
    have hpθ_le : |(p : ℝ) * θ / (h : ℝ)| ≤ 1 / (9 * (h : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos hh_r_pos, abs_of_nonneg (Nat.cast_nonneg p)]
      have hp_le_r : (p : ℝ) ≤ (L r₂ : ℝ) := by exact_mod_cast hp_le
      have hnum : (p : ℝ) * |θ| ≤ (L r₂ : ℝ) * ((M : ℝ) / (L r₁ : ℝ)) :=
        mul_le_mul hp_le_r (le_of_lt hθ_lt) (abs_nonneg θ) (le_of_lt hLr2_pos)
      have hrat : (L r₂ : ℝ) * ((M : ℝ) / (L r₁ : ℝ)) ≤ 1 / 9 := by
        rw [mul_div_assoc', div_le_div_iff₀ hLr1_pos (by norm_num : (0 : ℝ) < 9)]
        linarith
      have h1 : (p : ℝ) * |θ| / (h : ℝ) ≤ (1 / 9) / (h : ℝ) :=
        div_le_div_of_nonneg_right (hnum.trans hrat) (le_of_lt hh_r_pos)
      have h2 : (1 / 9 : ℝ) / (h : ℝ) = 1 / (9 * (h : ℝ)) := by ring
      linarith
    have hpβ_eq : (p : ℝ) * β = ((p : ℝ) * (w : ℝ)) / (h : ℝ) + ((p : ℝ) * θ) / (h : ℝ) := by
      have hβ_eq : β = ((w : ℝ) + θ) / (h : ℝ) := by
        rw [eq_div_iff (ne_of_gt hh_r_pos)]
        simp only [θ]; ring
      rw [hβ_eq]
      ring
    have htri : distToInt (((p : ℝ) * (w : ℝ)) / (h : ℝ)) - distToInt (((p : ℝ) * θ) / (h : ℝ)) ≤
        distToInt ((p : ℝ) * β) := by
      rw [hpβ_eq]
      exact distToInt_sub_ge _ _
    have h89 : 1 / (2 * (M : ℝ)) < 8 / (9 * (h : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hh_lt_M : (h : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : h < M)
      linarith
    have hdist_pθ : distToInt (((p : ℝ) * θ) / (h : ℝ)) ≤ 1 / (9 * (h : ℝ)) :=
      (distToInt_le_abs _).trans hpθ_le
    have hdiff_eq : 1 / (h : ℝ) - 1 / (9 * (h : ℝ)) = 8 / (9 * (h : ℝ)) := by field_simp; ring
    linarith
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  have hpos : 0 < Real.pi ^ 2 * (L r₂ : ℝ) / (2 * (M : ℝ)) := by positivity
  linarith

theorem thm_4_3_bad_band_claim_proved (B M q : ℕ) (L : ℕ → ℕ) (β : ℝ)
    (hB : 1 ≤ B) (hM : 2 ≤ M)
    (hLpos : ∀ r : ℕ, r < B → 1 ≤ L r)
    (hLstep : ∀ r : ℕ, r + 1 < B → (9 : ℝ) * (M : ℝ) * (L (r + 1) : ℝ) ≤ (L r : ℝ))
    (hLhalf : (M : ℝ) < (L (B - 1) : ℝ) / 2)
    (hβ : (M : ℝ) / (L (B - 1) : ℝ) ≤ distToInt β)
    (r₁ r₂ : ℕ) (hr₁ : r₁ < B) (hr₂ : r₂ < B) (hlt : r₁ < r₂)
    (hbad₁ : Real.pi ^ 2 * (L r₁ : ℝ) / (2 * (M : ℝ)) <
      (((primeBand (L r₁) q).filter fun p : ℕ =>
        distToInt ((p : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ)) :
    ¬ (Real.pi ^ 2 * (L r₂ : ℝ) / (2 * (M : ℝ)) <
      (((primeBand (L r₂) q).filter fun p : ℕ =>
        distToInt ((p : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ)) :=
  bad_band_claim_general 2 B M q L β (by norm_num) hB hM hLpos hLstep (by simpa using hLhalf)
    hβ r₁ r₂ hr₁ hr₂ hlt hbad₁

/-! ### 2. Helper: `Fintype` and cardinality of `IndexTriple n` -/

lemma indexTriple_card_eq (n : ℕ) :
    Nat.card (IndexTriple n) = 2 * n * (n - 1) := by
  let S : Finset (Fin n × Fin n × Bool) :=
    Finset.univ.filter fun p => p.1 ≠ p.2.1
  have hequiv : IndexTriple n ≃ S :=
    { toFun := fun t => ⟨(t.i, t.j, t.σ), by simp [S, t.hij]⟩
      invFun := fun p => ⟨p.1.1, p.1.2.1, (Finset.mem_filter.mp p.2).2, p.1.2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hS : S.card = (Finset.univ : Finset (Fin n × Fin n × Bool)).card -
      (Finset.univ.filter fun p : Fin n × Fin n × Bool => p.1 = p.2.1).card := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n × Bool))) (p := fun p => p.1 = p.2.1)
    have hS_eq : S = Finset.univ.filter (fun p : Fin n × Fin n × Bool => ¬ p.1 = p.2.1) := rfl
    rw [← hS_eq] at hadd
    omega
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n × Bool => p.1 = p.2.1).card = 2 * n := by
    have hbij : (Finset.univ.filter fun p : Fin n × Fin n × Bool => p.1 = p.2.1).card =
        (Finset.univ : Finset (Fin n × Bool)).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2.2)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rw [← h₁, ← h₂]
      · intro ⟨a, c⟩ _
        exact ⟨(a, a, c), by simp, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  rw [hS, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  cases n with
  | zero => simp
  | succ m =>
    have : (m + 1) * ((m + 1) * 2) - 2 * (m + 1) = 2 * (m + 1) * m := by
      zify [show 2 * (m + 1) ≤ (m + 1) * ((m + 1) * 2) by nlinarith]
      ring
    simpa [Nat.add_sub_cancel] using this

/-! ### 3. Helper: Uniform parameter threshold `q₀(n, κ)` -/

lemma exists_band_ladder_threshold (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      let M := fejerParam n q
      let B := bandCount n
      2 ≤ M ∧
      (10 * (M : ℝ)) ^ (B - 1) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ κ ∧
      (q : ℝ) ^ (4 / 5 : ℝ) ≥ 10 ^ 5 ∧
      (M : ℝ) < (q : ℝ) ^ (4 / 5 : ℝ) / 4 ∧
      (q : ℝ) ^ (1 - κ) ≤ (q : ℝ) / 4 ∧
      ((2 * n - 1 : ℕ) : ℝ) * Real.pi * (M : ℝ) ^ (2 * n - 2) < (q : ℝ) ^ κ ∧
      (∀ y : ℕ, (q : ℝ) ^ (4 / 5 : ℝ) ≤ (y : ℝ) → y ≤ q →
        (y : ℝ) / (6 * Real.log (q : ℝ)) ≤ ((kPrimeBand 4 y q).card : ℝ)) ∧
      6 * (M : ℝ) * (q : ℝ) ^ (2 / 5 : ℝ) < (q : ℝ) := by
  set B := bandCount n
  have hB_ge : 13 ≤ B := by
    dsimp only [B, bandCount]
    have hmul : 6 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega : 2 ≤ n - 1)
    have hassoc : 2 * n * (n - 1) = 2 * (n * (n - 1)) := by ring
    omega
  obtain ⟨y₀, hy₀_100, hquarter⟩ := exists_quarter_prime_band_lower
  -- Choose small exponent δ₀ so that all powers of log q are absorbed by q^ε
  set δ₀ : ℝ := min (κ / (2 * (B : ℝ))) (min (κ / (4 * (n : ℝ))) (1 / 20))
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨Clog, hClog_pos, hlog_le⟩ := log_le_rpow_const δ₀ hδ₀_pos
  -- Upper bound M ≤ K_M * q^δ₀ for q ≥ 3
  set K_M : ℝ := 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Clog + 1
  have hKM_pos : 0 < K_M := by positivity
  -- Pick q₀ large enough for every single condition
  set A1 : ℝ := (2 * (10 * K_M) ^ (B - 1)) ^ (2 / κ)
  set A2 : ℝ := (max (10 ^ 5 : ℝ) (y₀ : ℝ)) ^ (5 / 4 : ℝ)
  set A3 : ℝ := (4 * K_M + 4) ^ (2 : ℝ)
  set A4 : ℝ := (4 : ℝ) ^ (1 / κ)
  set A5 : ℝ := ((((2 * n - 1 : ℕ) : ℝ) * Real.pi * K_M ^ (2 * n - 2) + 1)) ^ (2 / κ)
  set A6 : ℝ := (12 * Clog * Clog + 12) ^ (2 : ℝ)
  set A7 : ℝ := (6 * K_M + 1) ^ (2 : ℝ)
  set q₀ : ℕ := max 100 (Nat.ceil (max A1 (max A2 (max A3 (max A4 (max A5 (max A6 A7)))))) + 2)
  refine ⟨q₀, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro q hq
  have hq100 : 100 ≤ q := le_trans (le_max_left _ _) hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlogq_ge1 : 1 ≤ Real.log (q : ℝ) := by
    have he : Real.exp 1 ≤ (q : ℝ) := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hq_gt : max A1 (max A2 (max A3 (max A4 (max A5 (max A6 A7))))) < (q : ℝ) := by
    have h1 : max A1 (max A2 (max A3 (max A4 (max A5 (max A6 A7))))) ≤
        (Nat.ceil (max A1 (max A2 (max A3 (max A4 (max A5 (max A6 A7)))))) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (max A1 (max A2 (max A3 (max A4 (max A5 (max A6 A7)))))) + 2 ≤ q :=
      le_trans (le_max_right _ _) hq
    have h2r : (Nat.ceil (max A1 (max A2 (max A3 (max A4 (max A5 (max A6 A7)))))) : ℝ) + 2 ≤ (q : ℝ) := by
      exact_mod_cast h2
    linarith
  have hq_A1 : A1 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hq_A2 : A2 < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hq_gt
  have hq_A3 : A3 < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_gt
  have hq_A4 : A4 < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hq_gt
  have hq_A5 : A5 < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hq_gt
  have hq_A6 : A6 < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hq_gt
  have hq_A7 : A7 < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hq_gt
  set M := fejerParam n q
  have hM_le : (M : ℝ) ≤ K_M * (q : ℝ) ^ δ₀ := by
    have hceil : (M : ℝ) < 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlog := hlog_le (q : ℝ) hq_ge1
    have hqδ : (1 : ℝ) ≤ (q : ℝ) ^ δ₀ := Real.one_le_rpow hq_ge1 (le_of_lt hδ₀_pos)
    have h1 : 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) ≤
        200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (Clog * (q : ℝ) ^ δ₀) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    dsimp only [K_M]
    nlinarith
  have hM_ge2 : 2 ≤ M := by
    have h1 : (2 : ℝ) ≤ 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) := by
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hn2 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hbase : (2 : ℝ) ≤ 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by nlinarith
      exact hbase.trans (le_mul_of_one_le_right (by positivity) hlogq_ge1)
    have h2 : (2 : ℝ) ≤ (M : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  -- (2) (10 M)^{B - 1} ≤ (1/2) q^κ
  have hcond2 : (10 * (M : ℝ)) ^ (B - 1) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ κ := by
    have hbase : 10 * (M : ℝ) ≤ (10 * K_M) * (q : ℝ) ^ δ₀ := by linarith
    have hpow : (10 * (M : ℝ)) ^ (B - 1) ≤ (10 * K_M) ^ (B - 1) * ((q : ℝ) ^ δ₀) ^ (B - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase (B - 1)
    have hexp1 : ((q : ℝ) ^ δ₀) ^ (B - 1) ≤ (q : ℝ) ^ (κ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqpos)]
      apply Real.rpow_le_rpow_of_exponent_le hq_ge1
      have hδ1 : δ₀ ≤ κ / (2 * (B : ℝ)) := le_min_iff.mp le_rfl |>.1
      have hB1 : ((B - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B 1
      have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
      calc δ₀ * ((B - 1 : ℕ) : ℝ)
          ≤ (κ / (2 * (B : ℝ))) * (B : ℝ) := mul_le_mul hδ1 hB1 (by positivity) (by positivity)
        _ = κ / 2 := by field_simp
    have hconst : 2 * (10 * K_M) ^ (B - 1) ≤ (q : ℝ) ^ (κ / 2) := by
      have h1 : (A1) ^ (κ / 2) ≤ (q : ℝ) ^ (κ / 2) :=
        Real.rpow_le_rpow (by positivity) (le_of_lt hq_A1) (by positivity)
      have h2 : A1 ^ (κ / 2) = 2 * (10 * K_M) ^ (B - 1) := by
        dsimp only [A1]
        rw [← Real.rpow_mul (by positivity)]
        have : (2 / κ) * (κ / 2) = 1 := by field_simp
        rw [this, Real.rpow_one]
      linarith
    have hqκ : (q : ℝ) ^ (κ / 2) * (q : ℝ) ^ (κ / 2) = (q : ℝ) ^ κ := by
      rw [← Real.rpow_add hqpos]
      ring_nf
    calc (10 * (M : ℝ)) ^ (B - 1)
        ≤ (10 * K_M) ^ (B - 1) * (q : ℝ) ^ (κ / 2) :=
          hpow.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
      _ ≤ ((1 / 2 : ℝ) * (q : ℝ) ^ (κ / 2)) * (q : ℝ) ^ (κ / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [hconst]) (by positivity)
      _ = (1 / 2 : ℝ) * (q : ℝ) ^ κ := by rw [mul_assoc, hqκ]
  -- (3) q^{4/5} ≥ max(10^5, y₀)
  have hq45_max : max (10 ^ 5 : ℝ) (y₀ : ℝ) ≤ (q : ℝ) ^ (4 / 5 : ℝ) := by
    have h1 : A2 ^ (4 / 5 : ℝ) ≤ (q : ℝ) ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (le_of_lt hq_A2) (by norm_num)
    have h2 : A2 ^ (4 / 5 : ℝ) = max (10 ^ 5 : ℝ) (y₀ : ℝ) := by
      dsimp only [A2]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hcond3 : (q : ℝ) ^ (4 / 5 : ℝ) ≥ 10 ^ 5 := le_trans (le_max_left _ _) hq45_max
  -- (4) M < q^{4/5} / 4
  have hcond4 : (M : ℝ) < (q : ℝ) ^ (4 / 5 : ℝ) / 4 := by
    have hq12 : 4 * K_M + 4 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : A3 ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (le_of_lt hq_A3) (by norm_num)
      have h2 : A3 ^ (1 / 2 : ℝ) = 4 * K_M + 4 := by
        dsimp only [A3]
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hδ_le : δ₀ ≤ 1 / 20 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hprod : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ δ₀ ≤ (q : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hqpos]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
    have hqδ_pos : 0 < (q : ℝ) ^ δ₀ := by positivity
    nlinarith
  -- (5) q^{1 - κ} ≤ q / 4
  have hcond5 : (q : ℝ) ^ (1 - κ) ≤ (q : ℝ) / 4 := by
    have hqκ_ge4 : 4 ≤ (q : ℝ) ^ κ := by
      have h1 : A4 ^ κ ≤ (q : ℝ) ^ κ := Real.rpow_le_rpow (by positivity) (le_of_lt hq_A4) (le_of_lt hκ)
      have h2 : A4 ^ κ = 4 := by
        dsimp only [A4]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hκ), Real.rpow_one]
      linarith
    have heq : (q : ℝ) ^ (1 - κ) * (q : ℝ) ^ κ = (q : ℝ) := by
      rw [← Real.rpow_add hqpos]
      simp
    have hqκ_pos : 0 < (q : ℝ) ^ κ := by positivity
    nlinarith
  -- (6) (2n - 1) * π * M^{2n - 2} < q^κ
  have hcond6 : ((2 * n - 1 : ℕ) : ℝ) * Real.pi * (M : ℝ) ^ (2 * n - 2) < (q : ℝ) ^ κ := by
    have hpow : (M : ℝ) ^ (2 * n - 2) ≤ K_M ^ (2 * n - 2) * ((q : ℝ) ^ δ₀) ^ (2 * n - 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hM_le _
    have hexp : ((q : ℝ) ^ δ₀) ^ (2 * n - 2) ≤ (q : ℝ) ^ (κ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqpos)]
      apply Real.rpow_le_rpow_of_exponent_le hq_ge1
      have hδ2 : δ₀ ≤ κ / (4 * (n : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2n : ((2 * n - 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * n - 2 ≤ 2 * n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc δ₀ * ((2 * n - 2 : ℕ) : ℝ)
          ≤ (κ / (4 * (n : ℝ))) * (2 * (n : ℝ)) := mul_le_mul hδ2 h2n (by positivity) (by positivity)
        _ = κ / 2 := by field_simp; ring
    have hconst : ((2 * n - 1 : ℕ) : ℝ) * Real.pi * K_M ^ (2 * n - 2) + 1 ≤ (q : ℝ) ^ (κ / 2) := by
      have h1 : A5 ^ (κ / 2) ≤ (q : ℝ) ^ (κ / 2) :=
        Real.rpow_le_rpow (by positivity) (le_of_lt hq_A5) (by positivity)
      have h2 : A5 ^ (κ / 2) = ((2 * n - 1 : ℕ) : ℝ) * Real.pi * K_M ^ (2 * n - 2) + 1 := by
        dsimp only [A5]
        rw [← Real.rpow_mul (by positivity)]
        have : (2 / κ) * (κ / 2) = 1 := by field_simp
        rw [this, Real.rpow_one]
      linarith
    have hqκ : (q : ℝ) ^ (κ / 2) * (q : ℝ) ^ (κ / 2) = (q : ℝ) ^ κ := by
      rw [← Real.rpow_add hqpos]; ring_nf
    have hqκ2_pos : 0 < (q : ℝ) ^ (κ / 2) := by positivity
    calc ((2 * n - 1 : ℕ) : ℝ) * Real.pi * (M : ℝ) ^ (2 * n - 2)
        ≤ ((2 * n - 1 : ℕ) : ℝ) * Real.pi * (K_M ^ (2 * n - 2) * (q : ℝ) ^ (κ / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hpow.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = (((2 * n - 1 : ℕ) : ℝ) * Real.pi * K_M ^ (2 * n - 2)) * (q : ℝ) ^ (κ / 2) := by ring
      _ < ((q : ℝ) ^ (κ / 2)) * (q : ℝ) ^ (κ / 2) := by
          apply mul_lt_mul_of_pos_right _ hqκ2_pos
          linarith
      _ = (q : ℝ) ^ κ := hqκ
  -- (7) Quarter prime-band lower bound: # kPrimeBand 4 y q ≥ y / (6 log q)
  have hcond7 : ∀ y : ℕ, (q : ℝ) ^ (4 / 5 : ℝ) ≤ (y : ℝ) → y ≤ q →
      (y : ℝ) / (6 * Real.log (q : ℝ)) ≤ ((kPrimeBand 4 y q).card : ℝ) := by
    intro y hy_ge hy_le
    have hy0_le : y₀ ≤ y := by
      have : (y₀ : ℝ) ≤ (y : ℝ) := (le_max_right _ _).trans (hq45_max.trans hy_ge)
      exact_mod_cast this
    have hqtr := hquarter y hy0_le
    -- Subtract primes dividing q: at most q.primeFactors.card ≤ 2 log q
    have hpf_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
      have h2pow : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by
        have h1 : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        exact_mod_cast h1.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))
      have hlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) h2pow
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      nlinarith
    -- Compare kPrimeBand 4 y q with quarter-band without `¬ p ∣ q`
    set S_all := (Finset.Icc 1 y).filter fun p => Nat.Prime p ∧ y < 4 * p
    have hcard_diff : S_all.card ≤ (kPrimeBand 4 y q).card + q.primeFactors.card := by
      have hsub : S_all ⊆ kPrimeBand 4 y q ∪ q.primeFactors := by
        intro p hp
        simp only [S_all, Finset.mem_filter, Finset.mem_union, kPrimeBand, Nat.mem_primeFactors] at hp ⊢
        by_cases hdvd : p ∣ q
        · exact Or.inr ⟨hp.2.1, hdvd, by omega⟩
        · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2, hdvd⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard_diff_r : (S_all.card : ℝ) ≤ ((kPrimeBand 4 y q).card : ℝ) + (q.primeFactors.card : ℝ) := by
      exact_mod_cast hcard_diff
    have hlogy_le : Real.log (y : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) (by exact_mod_cast hy_le)
    have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hS_ge : (y : ℝ) / (3 * Real.log (q : ℝ)) ≤ (S_all.card : ℝ) := by
      refine le_trans ?_ hqtr
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg y) (by positivity) (by linarith)
    -- Show 2 * log q ≤ y / (6 * log q), i.e., 12 * (log q)^2 ≤ y
    have h12 : 12 * Real.log (q : ℝ) ^ 2 ≤ (y : ℝ) := by
      have hq12 : 12 * Clog * Clog + 12 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : A6 ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (le_of_lt hq_A6) (by norm_num)
        have h2 : A6 ^ (1 / 2 : ℝ) = 12 * Clog * Clog + 12 := by
          dsimp only [A6]
          rw [← Real.rpow_mul (by positivity)]
          norm_num
        linarith
      have hlog := hlog_le (q : ℝ) hq_ge1
      have hδ_le : δ₀ ≤ 1 / 20 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hsq : Real.log (q : ℝ) ^ 2 ≤ (Clog * (q : ℝ) ^ δ₀) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlogq_pos) hlog 2
      have hq2δ : ((q : ℝ) ^ δ₀) ^ 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqpos)]
        exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by push_cast; linarith)
      have hprod : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) ≤ (q : ℝ) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_add hqpos]
        exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
      calc 12 * Real.log (q : ℝ) ^ 2
          ≤ 12 * (Clog * (q : ℝ) ^ δ₀) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (12 * Clog * Clog) * ((q : ℝ) ^ δ₀) ^ 2 := by ring
        _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul (by linarith) hq2δ (by positivity) (by positivity)
        _ ≤ (q : ℝ) ^ (4 / 5 : ℝ) := hprod
        _ ≤ (y : ℝ) := hy_ge
    have hpf_small : (q.primeFactors.card : ℝ) ≤ (y : ℝ) / (6 * Real.log (q : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 6 * Real.log (q : ℝ))]
      calc (q.primeFactors.card : ℝ) * (6 * Real.log (q : ℝ))
          ≤ (2 * Real.log (q : ℝ)) * (6 * Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hpf_le (by positivity)
        _ = 12 * Real.log (q : ℝ) ^ 2 := by ring
        _ ≤ (y : ℝ) := h12
    have hsplit : (y : ℝ) / (3 * Real.log (q : ℝ)) =
        (y : ℝ) / (6 * Real.log (q : ℝ)) + (y : ℝ) / (6 * Real.log (q : ℝ)) := by ring
    linarith [hS_ge, hcard_diff_r, hpf_small, hsplit]
  -- (8) 6 * M * q^{2/5} < q
  have hcond8 : 6 * (M : ℝ) * (q : ℝ) ^ (2 / 5 : ℝ) < (q : ℝ) := by
    have hq12 : 6 * K_M + 1 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : A7 ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (le_of_lt hq_A7) (by norm_num)
      have h2 : A7 ^ (1 / 2 : ℝ) = 6 * K_M + 1 := by
        dsimp only [A7]
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hδ_le : δ₀ ≤ 1 / 20 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hprod : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ δ₀ * (q : ℝ) ^ (2 / 5 : ℝ) ≤ (q : ℝ) := by
      rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      simpa using Real.rpow_le_rpow_of_exponent_le hq_ge1 (show (1 / 2 : ℝ) + δ₀ + 2 / 5 ≤ 1 by linarith)
    have hpos_rhs : 0 < (q : ℝ) ^ δ₀ * (q : ℝ) ^ (2 / 5 : ℝ) := by positivity
    calc 6 * (M : ℝ) * (q : ℝ) ^ (2 / 5 : ℝ)
        ≤ 6 * (K_M * (q : ℝ) ^ δ₀) * (q : ℝ) ^ (2 / 5 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hM_le (by norm_num)
      _ = (6 * K_M) * ((q : ℝ) ^ δ₀ * (q : ℝ) ^ (2 / 5 : ℝ)) := by ring
      _ < (q : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) ^ δ₀ * (q : ℝ) ^ (2 / 5 : ℝ)) := by
          apply mul_lt_mul_of_pos_right _ hpos_rhs
          linarith
      _ = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ δ₀ * (q : ℝ) ^ (2 / 5 : ℝ) := by ring
      _ ≤ (q : ℝ) := hprod
  exact ⟨hM_ge2, hcond2, hcond3, hcond4, hcond5, hcond6, hcond7, hcond8⟩

/-! ### 4. Theorem 4.3: Pigeonhole Prime Band-Ladder Spike-Matching -/

theorem thm_4_3_band_ladder_of (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ)
    (h_phi_eq : ∀ q : ℕ, 3 ≤ q → ∀ s t : Omega n q, OffDiagonal s → Isospectral s t →
      ∀ m : (ZMod q)ˣ, Phi q s m = Phi q t m)
    (h_mod_id : ∀ q : ℕ, 3 ≤ q → ∀ t : Omega n q, ∀ b : Fin n, ∀ m k : (ZMod q)ˣ,
      |Phi_term q t b (k * m)| =
        ((2 : ℝ) ^ (n - 1))⁻¹ *
          ∏ a ∈ Finset.univ.erase b,
            (|Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
              ((((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
             |Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
              ((((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₀ ≤ q →
      ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
      ∀ t : Omega n q, OffDiagonal t → Isospectral s t →
      ∀ t₀ : IndexTriple n, ∃ t' : IndexTriple n, ∃ u : ℤ,
        1 ≤ |u| ∧ (|u| : ℝ) < spikeBound n q α κ ∧
        (crtMultiplier q (s t₀.i * (s t₀.j)⁻¹) t₀.σ : ZMod q) *
          (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ) = (u : ZMod q) ∧
        (pairGcd q s t₀ : ZMod q) *
          (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ) =
          (u : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ) := by
  obtain ⟨q₀, hq₀, hthresh⟩ := exists_band_ladder_threshold n hn κ hκ
  refine ⟨q₀, hq₀, ?_⟩
  intro α hα hsum q hq s hs t ht_off hiso t₀
  have hq3 : 3 ≤ q := le_trans hq₀ hq
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rcases hthresh q hq with ⟨hM_ge2, h10M, hq45_big, hM_lt_q45, hq1k, hspike_win, hqtr_band, _⟩
  rcases hs with ⟨hs_off, hG1, hG2, _, _, _⟩
  set B := bandCount n
  set M := fejerParam n q
  set L : ℕ → ℕ := bandLen n q α κ
  set m₀ : (ZMod q)ˣ := crtMultiplier q (s t₀.i * (s t₀.j)⁻¹) t₀.σ
  set d : ℕ := pairGcd q s t₀
  have hB_pos : 1 ≤ B := by dsimp [B, bandCount]; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Key band length inequalities uniform in α
  have hL_lower : ∀ r : ℕ, r < B → (q : ℝ) ^ (1 - α - 2 * κ) ≤ (L r : ℝ) := by
    intro r hr
    have h10M_ge1 : (1 : ℝ) ≤ 10 * (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
      linarith
    have hpow_le : (10 * (M : ℝ)) ^ r ≤ (10 * (M : ℝ)) ^ (B - 1) :=
      pow_le_pow_right₀ h10M_ge1 (by omega)
    have hdiv_ge : 2 * (q : ℝ) ^ (1 - α - 2 * κ) ≤ (q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ r := by
      rw [le_div_iff₀ (by positivity)]
      have hsplit : (q : ℝ) ^ (1 - α - 2 * κ) * (q : ℝ) ^ κ = (q : ℝ) ^ (1 - α - κ) := by
        rw [← Real.rpow_add hqpos]; ring_nf
      calc 2 * (q : ℝ) ^ (1 - α - 2 * κ) * (10 * (M : ℝ)) ^ r
          ≤ 2 * (q : ℝ) ^ (1 - α - 2 * κ) * ((1 / 2 : ℝ) * (q : ℝ) ^ κ) := by
            apply mul_le_mul_of_nonneg_left (hpow_le.trans h10M) (by positivity)
        _ = (q : ℝ) ^ (1 - α - 2 * κ) * (q : ℝ) ^ κ := by ring
        _ = (q : ℝ) ^ (1 - α - κ) := hsplit
    have hq_ge45 : (q : ℝ) ^ (4 / 5 : ℝ) ≤ (q : ℝ) ^ (1 - α - 2 * κ) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
    have hfloor := Nat.sub_one_lt_floor ((q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ r)
    change (q : ℝ) ^ (1 - α - 2 * κ) ≤ ((Nat.floor ((q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ r) : ℕ) : ℝ)
    linarith
  have hL_ge45 : ∀ r : ℕ, r < B → (q : ℝ) ^ (4 / 5 : ℝ) ≤ (L r : ℝ) := fun r hr =>
    (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)).trans (hL_lower r hr)
  have hL_pos : ∀ r : ℕ, r < B → 1 ≤ L r := by
    intro r hr
    have : (1 : ℝ) ≤ (L r : ℝ) := by linarith [hL_ge45 r hr]
    exact_mod_cast this
  have hL_le_q : ∀ r : ℕ, r < B → L r ≤ q := by
    intro r _
    have h1 : (L r : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ r :=
      Nat.floor_le (by positivity)
    have h2 : (q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ r ≤ (q : ℝ) ^ (1 - α - κ) := by
      apply div_le_self (by positivity)
      have hM10 : (1 : ℝ) ≤ 10 * (M : ℝ) := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
        linarith
      exact one_le_pow₀ hM10
    have h3 : (q : ℝ) ^ (1 - α - κ) ≤ (q : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hq_ge1 (show 1 - α - κ ≤ 1 by linarith)
    exact_mod_cast h1.trans (h2.trans h3)
  have hL_step : ∀ r : ℕ, r + 1 < B → (9 : ℝ) * (M : ℝ) * (L (r + 1) : ℝ) ≤ (L r : ℝ) := by
    intro r hr
    set X := (q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ r
    have hX_ge : (10 ^ 5 : ℝ) ≤ X := by
      have h1 : (L r : ℝ) ≤ X := Nat.floor_le (by positivity)
      linarith [hL_ge45 r (by omega)]
    have hLr1_le : (L (r + 1) : ℝ) ≤ X / (10 * (M : ℝ)) := by
      have hfl : (L (r + 1) : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ (r + 1) :=
        Nat.floor_le (by positivity)
      have heq : (q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ (r + 1) = X / (10 * (M : ℝ)) := by
        dsimp only [X]
        rw [pow_succ, div_mul_eq_div_div]
      linarith
    have hLr_ge : X - 1 ≤ (L r : ℝ) := (Nat.sub_one_lt_floor X).le
    have h910 : (9 : ℝ) * (M : ℝ) * (X / (10 * (M : ℝ))) = (9 / 10 : ℝ) * X := by
      field_simp
    calc (9 : ℝ) * (M : ℝ) * (L (r + 1) : ℝ)
        ≤ (9 : ℝ) * (M : ℝ) * (X / (10 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hLr1_le (by positivity)
      _ = (9 / 10 : ℝ) * X := h910
      _ ≤ X - 1 := by linarith
      _ ≤ (L r : ℝ) := hLr_ge
  have hL_K4 : (M : ℝ) < (L (B - 1) : ℝ) / 4 := by
    have h1 := hL_ge45 (B - 1) (by omega)
    linarith
  -- Define rival angles β(t') = (m₀ * (t_a t_b⁻¹ - ε)).val / q
  let β_t : IndexTriple n → ℝ := fun t' =>
    ((((m₀ : ZMod q) * (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ)).val : ℕ) : ℝ) / (q : ℝ)
  -- Suppose for contradiction that ALL t' ∈ R are non-tiny: distToInt (β_t t') ≥ M / L_{B-1}
  by_contra hnone
  push Not at hnone
  have hall_nontiny : ∀ t' : IndexTriple n, (M : ℝ) / (L (B - 1) : ℝ) ≤ distToInt (β_t t') := by
    intro t'
    by_contra htiny
    push Not at htiny
    -- Extract integer u with 1 ≤ |u| < U
    set x : ZMod q := (m₀ : ZMod q) * (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ)
    set k : ℤ := round (β_t t')
    set u : ℤ := (x.val : ℤ) - k * (q : ℤ)
    have hu_mod : (u : ZMod q) = x := by
      dsimp only [u]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, sub_zero]
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      have hinv := congrArg (fun y => ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * y) hx0
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at hinv
      have heq_unit : t t'.i * (t t'.j)⁻¹ = signUnit t'.σ := by
        apply Units.ext
        rw [bl_signUnit_coe]
        exact sub_eq_zero.mp hinv
      have hti : t t'.i = signUnit t'.σ * t t'.j := by
        rw [← heq_unit]; group
      have hoff := ht_off t'.i t'.j t'.hij
      cases hst : t'.σ <;> rw [hst] at hti <;> simp [signUnit] at hti
      · exact hoff.2 hti
      · exact hoff.1 hti
    have hu_ne0 : u ≠ 0 := by
      intro hu0
      rw [hu0, Int.cast_zero] at hu_mod
      exact hx_ne0 hu_mod.symm
    have hu_ge1 : 1 ≤ |u| := Int.one_le_abs hu_ne0
    have hu_abs_eq : (|u| : ℝ) = (q : ℝ) * distToInt (β_t t') := by
      have h1 : ((u : ℝ)) = (q : ℝ) * (β_t t' - (k : ℝ)) := by
        dsimp only [u, β_t, x]
        push_cast
        field_simp [ne_of_gt hqpos]
      calc (|u| : ℝ) = |(u : ℝ)| := by exact_mod_cast rfl
        _ = |(q : ℝ) * (β_t t' - (k : ℝ))| := by rw [h1]
        _ = (q : ℝ) * |β_t t' - (k : ℝ)| := by rw [abs_mul, abs_of_pos hqpos]
        _ = (q : ℝ) * distToInt (β_t t') := rfl
    have hu_lt : (|u| : ℝ) < spikeBound n q α κ := by
      rw [hu_abs_eq]
      have hLB_ge := hL_lower (B - 1) (by omega)
      have h1 : (q : ℝ) * distToInt (β_t t') < (q : ℝ) * ((M : ℝ) / (L (B - 1) : ℝ)) :=
        mul_lt_mul_of_pos_left htiny hqpos
      have h2 : (q : ℝ) * ((M : ℝ) / (L (B - 1) : ℝ)) ≤ (q : ℝ) * ((M : ℝ) / (q : ℝ) ^ (1 - α - 2 * κ)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hqpos)
        exact div_le_div_of_nonneg_left (le_of_lt hMpos) (by positivity) hLB_ge
      have h3 : (q : ℝ) * ((M : ℝ) / (q : ℝ) ^ (1 - α - 2 * κ)) = spikeBound n q α κ := by
        dsimp only [spikeBound, M]
        have heq : (q : ℝ) / (q : ℝ) ^ (1 - α - 2 * κ) = (q : ℝ) ^ (α + 2 * κ) := by
          rw [div_eq_iff (by positivity), ← Real.rpow_add hqpos]
          simp
        calc (q : ℝ) * ((fejerParam n q : ℝ) / (q : ℝ) ^ (1 - α - 2 * κ))
            = (fejerParam n q : ℝ) * ((q : ℝ) / (q : ℝ) ^ (1 - α - 2 * κ)) := by ring
          _ = (fejerParam n q : ℝ) * (q : ℝ) ^ (α + 2 * κ) := by rw [heq]
      linarith
    -- Derive the gcd congruence from hu_mod + lem_4_1_crt_lift_proved
    have hrat_ne : ((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ signZMod t₀.σ := by
      intro heq
      have hunit_eq : s t₀.i * (s t₀.j)⁻¹ = signUnit t₀.σ := by
        apply Units.ext; rw [bl_signUnit_coe]; exact heq
      have hsi : s t₀.i = signUnit t₀.σ * s t₀.j := by rw [← hunit_eq]; group
      have hoff := hs_off t₀.i t₀.j t₀.hij
      cases hst : t₀.σ <;> rw [hst] at hsi <;> simp [signUnit] at hsi
      · exact hoff.2 hsi
      · exact hoff.1 hsi
    have hcrt := (lem_4_1_crt_lift_proved q hq3 (s t₀.i * (s t₀.j)⁻¹) t₀.σ hrat_ne).1
    have hgcd_eq :
        (pairGcd q s t₀ : ZMod q) * (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ) =
        (u : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ) := by
      have hcrt' : (pairGcd q s t₀ : ZMod q) =
          (m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ) := hcrt.symm
      calc (pairGcd q s t₀ : ZMod q) * (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ)
          = ((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ)) *
            (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ) := by rw [hcrt']
        _ = ((m₀ : ZMod q) * (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ)) *
            (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ) := by ring
        _ = (u : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ) := by
            rw [hu_mod]
    exact hnone t' u hu_ge1 hu_lt hu_mod.symm hgcd_eq
  -- Pigeonhole: each t' ∈ R has at most 1 bad band in range B; |R| = B - 1 < B
  classical
  have : Finite (IndexTriple n) := indexTriple_finite_bl n
  have : Fintype (IndexTriple n) := Fintype.ofFinite (IndexTriple n)
  let badBands : IndexTriple n → Finset ℕ := fun t' =>
    (Finset.range B).filter fun r =>
      Real.pi ^ 2 * (L r : ℝ) / (2 * (M : ℝ)) <
        (((kPrimeBand 4 (L r) q).filter fun p : ℕ =>
          distToInt ((p : ℝ) * β_t t') ≤ 1 / (2 * (M : ℝ))).card : ℝ)
  have hbad_le1 : ∀ t' : IndexTriple n, (badBands t').card ≤ 1 := by
    intro t'
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    simp only [badBands, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact (bad_band_claim_general 4 B M q L (β_t t') (by norm_num) hB_pos hM_ge2
        hL_pos hL_step hL_K4 (hall_nontiny t') r₁ r₂ hr₁.1 hr₂.1 hlt hr₁.2 hr₂.2).elim
    · exact heq
    · exact (bad_band_claim_general 4 B M q L (β_t t') (by norm_num) hB_pos hM_ge2
        hL_pos hL_step hL_K4 (hall_nontiny t') r₂ r₁ hr₂.1 hr₁.1 hgt hr₂.2 hr₁.2).elim
  have hunion_lt : (Finset.univ.biUnion badBands).card < (Finset.range B).card := by
    calc (Finset.univ.biUnion badBands).card
        ≤ ∑ t' : IndexTriple n, (badBands t').card := Finset.card_biUnion_le
      _ ≤ ∑ _t' : IndexTriple n, 1 := Finset.sum_le_sum (fun t' _ => hbad_le1 t')
      _ = Fintype.card (IndexTriple n) := by simp
      _ = Nat.card (IndexTriple n) := (Nat.card_eq_fintype_card).symm
      _ = 2 * n * (n - 1) := indexTriple_card_eq n
      _ < B := by dsimp [B, bandCount]; omega
      _ = (Finset.range B).card := (Finset.card_range B).symm
  have hex_good_band : ∃ r : ℕ, r < B ∧ ∀ t' : IndexTriple n,
      (((kPrimeBand 4 (L r) q).filter fun p : ℕ =>
        distToInt ((p : ℝ) * β_t t') ≤ 1 / (2 * (M : ℝ))).card : ℝ) ≤
      Real.pi ^ 2 * (L r : ℝ) / (2 * (M : ℝ)) := by
    have hne : (Finset.range B \ Finset.univ.biUnion badBands).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsub : Finset.range B ⊆ Finset.univ.biUnion badBands := Finset.sdiff_eq_empty_iff_subset.mp hem
      have := Finset.card_le_card hsub
      omega
    obtain ⟨r, hr⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_exists] at hr
    refine ⟨r, hr.1, fun t' => ?_⟩
    have hnot := hr.2 t'
    simp only [badBands, Finset.mem_filter, Finset.mem_range, hr.1, true_and, not_lt] at hnot
    exact hnot
  obtain ⟨rStar, hrStar_lt, hrStar_t⟩ := hex_good_band
  -- Also every non-spiking angle of s has < π² L_{r*} / (2M) bad primes by (G2) + Lemma 4.2
  have hrStar_s : ∀ t₁ : IndexTriple n, t₁ ≠ t₀ →
      (((kPrimeBand 4 (L rStar) q).filter fun p : ℕ =>
        distToInt ((p : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))).card : ℝ) ≤
      Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ)) := by
    intro t₁ ht₁
    have hsub : (kPrimeBand 4 (L rStar) q).filter (fun p : ℕ => distToInt ((p : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))) ⊆
        (Finset.Icc 1 (Nat.floor (L rStar : ℝ))).filter (fun k : ℕ => distToInt ((k : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))) := by
      intro p hp
      simp only [Finset.mem_filter, kPrimeBand, Nat.floor_natCast] at hp ⊢
      exact ⟨hp.1.1, hp.2⟩
    have hLB_le : (L (B - 1) : ℝ) ≤ (L rStar : ℝ) := band_step_le hM_ge2 hL_step (by omega) (by omega)
    have hLB_pos : (0 : ℝ) < (L (B - 1) : ℝ) := by exact_mod_cast hL_pos (B - 1) (by omega)
    have hsep : ∀ h : ℕ, 1 ≤ h → h ≤ M - 1 → (M : ℝ) / (L rStar : ℝ) ≤ distToInt ((h : ℝ) * angleOf q s t₀ t₁) := by
      intro h hh1 hh2
      have hG2_h := hG2 t₀ t₁ ht₁ h hh1 (by omega)
      have hdiv : (M : ℝ) / (L rStar : ℝ) ≤ (M : ℝ) / (L (B - 1) : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hMpos) hLB_pos hLB_le
      exact hdiv.trans hG2_h
    have hclean := lem_4_2_fejer_clean_proved M hM_ge2 (L rStar : ℝ) (by exact_mod_cast hL_pos rStar hrStar_lt)
      (angleOf q s t₀ t₁) hsep
    exact le_of_lt (lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hclean)
  -- Union bound over all bad primes in kPrimeBand 4 (L rStar) q
  let badPrimesT : Finset ℕ :=
    Finset.univ.biUnion fun t' : IndexTriple n =>
      (kPrimeBand 4 (L rStar) q).filter fun p : ℕ => distToInt ((p : ℝ) * β_t t') ≤ 1 / (2 * (M : ℝ))
  let badPrimesS : Finset ℕ :=
    (Finset.univ.erase t₀).biUnion fun t₁ : IndexTriple n =>
      (kPrimeBand 4 (L rStar) q).filter fun p : ℕ => distToInt ((p : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))
  have hbad_lt : (badPrimesT ∪ badPrimesS).card < (kPrimeBand 4 (L rStar) q).card := by
    have hT_card : (badPrimesT.card : ℝ) ≤ (2 * n * (n - 1) : ℕ) * (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) := by
      have h1_nat : badPrimesT.card ≤ ∑ t' : IndexTriple n,
          ((kPrimeBand 4 (L rStar) q).filter fun p : ℕ => distToInt ((p : ℝ) * β_t t') ≤ 1 / (2 * (M : ℝ))).card :=
        Finset.card_biUnion_le
      have h1 : (badPrimesT.card : ℝ) ≤ ∑ t' : IndexTriple n,
          (((kPrimeBand 4 (L rStar) q).filter fun p : ℕ => distToInt ((p : ℝ) * β_t t') ≤ 1 / (2 * (M : ℝ))).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast h1_nat
      have h2 : ∑ t' : IndexTriple n,
          (((kPrimeBand 4 (L rStar) q).filter fun p : ℕ => distToInt ((p : ℝ) * β_t t') ≤ 1 / (2 * (M : ℝ))).card : ℝ) ≤
          ∑ _t' : IndexTriple n, (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) :=
        Finset.sum_le_sum fun t' _ => hrStar_t t'
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, indexTriple_card_eq] at h2
      exact h1.trans h2
    have hS_card : (badPrimesS.card : ℝ) ≤ (2 * n * (n - 1) : ℕ) * (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) := by
      have h1_nat : badPrimesS.card ≤ ∑ t₁ ∈ Finset.univ.erase t₀,
          ((kPrimeBand 4 (L rStar) q).filter fun p : ℕ => distToInt ((p : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))).card :=
        Finset.card_biUnion_le
      have h1 : (badPrimesS.card : ℝ) ≤ ∑ t₁ ∈ Finset.univ.erase t₀,
          (((kPrimeBand 4 (L rStar) q).filter fun p : ℕ => distToInt ((p : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast h1_nat
      have h2 : ∑ t₁ ∈ Finset.univ.erase t₀,
          (((kPrimeBand 4 (L rStar) q).filter fun p : ℕ => distToInt ((p : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))).card : ℝ) ≤
          ∑ _t₁ ∈ Finset.univ.erase t₀, (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) :=
        Finset.sum_le_sum fun t₁ ht₁ => hrStar_s t₁ (Finset.ne_of_mem_erase ht₁)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have hcard_le : ((Finset.univ.erase t₀).card : ℝ) ≤ ((2 * n * (n - 1) : ℕ) : ℝ) := by
        have hle : (Finset.univ.erase t₀).card ≤ Fintype.card (IndexTriple n) :=
          Finset.card_le_univ _
        rw [← Nat.card_eq_fintype_card, indexTriple_card_eq] at hle
        exact_mod_cast hle
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity)))
    have hM_ge_log : 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have h4n2 : ((2 * n * (n - 1) : ℕ) : ℝ) + ((2 * n * (n - 1) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have hle : 2 * n * (n - 1) + 2 * n * (n - 1) ≤ 4 * n ^ 2 := by
        have : n - 1 ≤ n := Nat.sub_le n 1
        nlinarith
      exact_mod_cast hle
    have hsum_le : ((badPrimesT ∪ badPrimesS).card : ℝ) ≤ (L rStar : ℝ) / (100 * Real.log (q : ℝ)) := by
      have hu : ((badPrimesT ∪ badPrimesS).card : ℝ) ≤ (badPrimesT.card : ℝ) + (badPrimesS.card : ℝ) := by
        exact_mod_cast Finset.card_union_le badPrimesT badPrimesS
      have h1 : (badPrimesT.card : ℝ) + (badPrimesS.card : ℝ) ≤
          (4 * (n : ℝ) ^ 2) * (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) := by
        have hcomb : ((2 * n * (n - 1) : ℕ) : ℝ) * (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) +
            ((2 * n * (n - 1) : ℕ) : ℝ) * (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) =
            (((2 * n * (n - 1) : ℕ) : ℝ) + ((2 * n * (n - 1) : ℕ) : ℝ)) *
              (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) := by ring
        have hmul := mul_le_mul_of_nonneg_right h4n2 (show 0 ≤ Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ)) by positivity)
        linarith [hT_card, hS_card, hcomb, hmul]
      have h2 : (4 * (n : ℝ) ^ 2) * (Real.pi ^ 2 * (L rStar : ℝ) / (2 * (M : ℝ))) ≤
          (L rStar : ℝ) / (100 * Real.log (q : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hLr_nonneg : (0 : ℝ) ≤ (L rStar : ℝ) := Nat.cast_nonneg _
        have h3 : (4 * (n : ℝ) ^ 2 * (Real.pi ^ 2 * (L rStar : ℝ))) * (100 * Real.log (q : ℝ)) =
            (L rStar : ℝ) * (2 * (200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ))) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_ge_log (by norm_num)) hLr_nonneg
      exact hu.trans (h1.trans h2)
    have hband_ge := hqtr_band (L rStar) (hL_ge45 rStar hrStar_lt) (hL_le_q rStar hrStar_lt)
    have hLr_pos : (0 : ℝ) < (L rStar : ℝ) := by exact_mod_cast hL_pos rStar hrStar_lt
    have hlt_r : ((badPrimesT ∪ badPrimesS).card : ℝ) < ((kPrimeBand 4 (L rStar) q).card : ℝ) := by
      have : (L rStar : ℝ) / (100 * Real.log (q : ℝ)) < (L rStar : ℝ) / (6 * Real.log (q : ℝ)) :=
        div_lt_div_of_pos_left hLr_pos (by positivity) (by linarith)
      linarith
    exact_mod_cast hlt_r
  -- Pick a good prime p ∈ kPrimeBand 4 (L rStar) q \ (badPrimesT ∪ badPrimesS)
  have hex_p : ∃ p ∈ kPrimeBand 4 (L rStar) q, p ∉ badPrimesT ∪ badPrimesS := by
    have hne : (kPrimeBand 4 (L rStar) q \ (badPrimesT ∪ badPrimesS)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hem
      have := Finset.card_le_card hsub
      omega
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
  obtain ⟨p, hp_band, hp_good⟩ := hex_p
  have hp_info := Finset.mem_filter.mp hp_band
  have hp_le_Lr : p ≤ L rStar := (Finset.mem_Icc.mp hp_info.1).2
  have hp_prime : Nat.Prime p := hp_info.2.1
  have hp_ndvd : ¬ p ∣ q := hp_info.2.2.2
  have hp_cop : Nat.Coprime p q := hp_prime.coprime_iff_not_dvd.mpr hp_ndvd
  let pU : (ZMod q)ˣ := ZMod.unitOfCoprime p hp_cop
  have hp_lt_q : p < q := by
    have hle := hp_le_Lr.trans (hL_le_q rStar hrStar_lt)
    by_contra hge
    have heq : p = q := by omega
    subst heq
    exact hp_ndvd (dvd_refl p)
  have hpU_val : ((pU : (ZMod q)ˣ) : ZMod q).val = p := by
    change ((p : ZMod q).val) = p
    exact ZMod.val_natCast_of_lt hp_lt_q
  -- Good angle bounds at prime p
  have hp_good_t : ∀ t' : IndexTriple n, 1 / (2 * (M : ℝ)) < distToInt ((p : ℝ) * β_t t') := by
    intro t'
    by_contra hle
    push Not at hle
    apply hp_good
    apply Finset.mem_union_left
    simp only [badPrimesT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨t', hp_band, hle⟩
  have hp_good_s : ∀ t₁ : IndexTriple n, t₁ ≠ t₀ → 1 / (2 * (M : ℝ)) < distToInt ((p : ℝ) * angleOf q s t₀ t₁) := by
    intro t₁ ht₁
    by_contra hle
    push Not at hle
    apply hp_good
    apply Finset.mem_union_right
    simp only [badPrimesS, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter]
    exact ⟨t₁, ht₁, hp_band, hle⟩
  -- Evaluate Φ_s(p * m₀) = Φ_t(p * m₀)
  have hPhi_eq := h_phi_eq q hq3 s t hs_off hiso (pU * m₀)
  -- Upper bound every summand of t and every non-spiking summand of s (j ≠ t₀.j) by M^{2n-2} / 2^{n-1}
  have hterm_upper_t : ∀ b : Fin n, |Phi_term q t b (pU * m₀)| ≤ (M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1) := by
    intro b
    rw [h_mod_id q hq3 t b m₀ pU, hpU_val, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hprod : ∏ a ∈ Finset.univ.erase b,
        (|Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
         |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ ≤
        ∏ _a ∈ Finset.univ.erase b, (M : ℝ) ^ 2 := by
      apply real_prod_le_prod (fun _ _ => by positivity)
      intro a ha
      have hab : a ≠ b := Finset.ne_of_mem_erase ha
      have h1 : 1 / (M : ℝ) < |Real.sin (Real.pi * ((p : ℝ) * β_t ⟨a, b, hab, true⟩))| := by
        have hg := hp_good_t ⟨a, b, hab, true⟩
        have hs := two_mul_distToInt_le_abs_sin ((p : ℝ) * β_t ⟨a, b, hab, true⟩)
        have : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp
        linarith
      have h2 : 1 / (M : ℝ) < |Real.sin (Real.pi * ((p : ℝ) * β_t ⟨a, b, hab, false⟩))| := by
        have hg := hp_good_t ⟨a, b, hab, false⟩
        have hs := two_mul_distToInt_le_abs_sin ((p : ℝ) * β_t ⟨a, b, hab, false⟩)
        have : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp
        linarith
      have heq1 : β_t ⟨a, b, hab, true⟩ =
          ((((m₀ : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) := by
        simp [β_t, signZMod]
      have heq2 : β_t ⟨a, b, hab, false⟩ =
          ((((m₀ : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
        simp [β_t, signZMod, sub_neg_eq_add]
      rw [← heq1, ← heq2]
      have hprod_ge : (1 / (M : ℝ)) * (1 / (M : ℝ)) <
          |Real.sin (Real.pi * ((p : ℝ) * β_t ⟨a, b, hab, true⟩))| *
          |Real.sin (Real.pi * ((p : ℝ) * β_t ⟨a, b, hab, false⟩))| :=
        mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      have hinv : (|Real.sin (Real.pi * ((p : ℝ) * β_t ⟨a, b, hab, true⟩))| *
          |Real.sin (Real.pi * ((p : ℝ) * β_t ⟨a, b, hab, false⟩))|)⁻¹ ≤ ((1 / (M : ℝ)) * (1 / (M : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) (le_of_lt hprod_ge)
      have hsimp : ((1 / (M : ℝ)) * (1 / (M : ℝ)))⁻¹ = (M : ℝ) ^ 2 := by field_simp
      linarith
    refine hprod.trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
    congr 1
    omega
  have hterm_upper_s : ∀ j : Fin n, j ≠ t₀.j → |Phi_term q s j (pU * m₀)| ≤ (M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1) := by
    intro j hj
    rw [h_mod_id q hq3 s j m₀ pU, hpU_val, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hprod : ∏ a ∈ Finset.univ.erase j,
        (|Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s a * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
         |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s a * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ ≤
        ∏ _a ∈ Finset.univ.erase j, (M : ℝ) ^ 2 := by
      apply real_prod_le_prod (fun _ _ => by positivity)
      intro a ha
      have haj : a ≠ j := Finset.ne_of_mem_erase ha
      have hne1 : (⟨a, j, haj, true⟩ : IndexTriple n) ≠ t₀ := fun h => hj (congrArg IndexTriple.j h)
      have hne2 : (⟨a, j, haj, false⟩ : IndexTriple n) ≠ t₀ := fun h => hj (congrArg IndexTriple.j h)
      have h1 : 1 / (M : ℝ) < |Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨a, j, haj, true⟩))| := by
        have hg := hp_good_s ⟨a, j, haj, true⟩ hne1
        have hs := two_mul_distToInt_le_abs_sin ((p : ℝ) * angleOf q s t₀ ⟨a, j, haj, true⟩)
        have : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp
        linarith
      have h2 : 1 / (M : ℝ) < |Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨a, j, haj, false⟩))| := by
        have hg := hp_good_s ⟨a, j, haj, false⟩ hne2
        have hs := two_mul_distToInt_le_abs_sin ((p : ℝ) * angleOf q s t₀ ⟨a, j, haj, false⟩)
        have : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp
        linarith
      have heq1 : angleOf q s t₀ ⟨a, j, haj, true⟩ =
          ((((m₀ : ZMod q) * (((s a * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) := by
        simp [angleOf, m₀, signZMod]
      have heq2 : angleOf q s t₀ ⟨a, j, haj, false⟩ =
          ((((m₀ : ZMod q) * (((s a * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
        simp [angleOf, m₀, signZMod, sub_neg_eq_add]
      rw [← heq1, ← heq2]
      have hprod_ge : (1 / (M : ℝ)) * (1 / (M : ℝ)) <
          |Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨a, j, haj, true⟩))| *
          |Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨a, j, haj, false⟩))| :=
        mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      have hinv : (|Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨a, j, haj, true⟩))| *
          |Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨a, j, haj, false⟩))|)⁻¹ ≤ ((1 / (M : ℝ)) * (1 / (M : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) (le_of_lt hprod_ge)
      have hsimp : ((1 / (M : ℝ)) * (1 / (M : ℝ)))⁻¹ = (M : ℝ) ^ 2 := by field_simp
      linarith
    refine hprod.trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
    congr 1
    omega
  -- Lower bound the spiking summand |Phi_term q s t₀.j (pU * m₀)| ≥ q^κ / (2^{n-1} * π)
  have hspike_lower : (q : ℝ) ^ κ / ((2 : ℝ) ^ (n - 1) * Real.pi) ≤ |Phi_term q s t₀.j (pU * m₀)| := by
    rw [h_mod_id q hq3 s t₀.j m₀ pU, hpU_val]
    have hmem : t₀.i ∈ Finset.univ.erase t₀.j := Finset.mem_erase.mpr ⟨t₀.hij, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    -- Every other factor a ≠ t₀.i in the product is ≥ 1 (since |sin| ≤ 1 and |sin| ≠ 0)
    have hrest_ge1 : 1 ≤ ∏ a ∈ (Finset.univ.erase t₀.j).erase t₀.i,
        (|Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s a * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
         |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s a * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ := by
      apply real_one_le_prod
      intro a ha
      have ha_ne_i : a ≠ t₀.i := (Finset.mem_erase.mp ha).1
      have ha_ne_j : a ≠ t₀.j := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have hne1 : (⟨a, t₀.j, ha_ne_j, true⟩ : IndexTriple n) ≠ t₀ := fun h => ha_ne_i (congrArg IndexTriple.i h)
      have hne2 : (⟨a, t₀.j, ha_ne_j, false⟩ : IndexTriple n) ≠ t₀ := fun h => ha_ne_i (congrArg IndexTriple.i h)
      have hpos1 : 0 < |Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨a, t₀.j, ha_ne_j, true⟩))| := by
        have hg := hp_good_s ⟨a, t₀.j, ha_ne_j, true⟩ hne1
        have hs := two_mul_distToInt_le_abs_sin ((p : ℝ) * angleOf q s t₀ ⟨a, t₀.j, ha_ne_j, true⟩)
        have : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
        linarith
      have hpos2 : 0 < |Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨a, t₀.j, ha_ne_j, false⟩))| := by
        have hg := hp_good_s ⟨a, t₀.j, ha_ne_j, false⟩ hne2
        have hs := two_mul_distToInt_le_abs_sin ((p : ℝ) * angleOf q s t₀ ⟨a, t₀.j, ha_ne_j, false⟩)
        have : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
        linarith
      have heq1 : angleOf q s t₀ ⟨a, t₀.j, ha_ne_j, true⟩ =
          ((((m₀ : ZMod q) * (((s a * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) := by
        simp [angleOf, m₀, signZMod]
      have heq2 : angleOf q s t₀ ⟨a, t₀.j, ha_ne_j, false⟩ =
          ((((m₀ : ZMod q) * (((s a * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
        simp [angleOf, m₀, signZMod, sub_neg_eq_add]
      rw [← heq1, ← heq2]
      rw [one_le_inv₀ (mul_pos hpos1 hpos2)]
      calc |Real.sin _| * |Real.sin _| ≤ 1 * 1 :=
            mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    -- For a = t₀.i: one of the two factors (±1) is the spiking factor (|sin| ∈ (0, π q^{-κ}]), the other is in (0, 1]
    have hrat_ne : ((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ signZMod t₀.σ := by
      intro heq
      have hunit_eq : s t₀.i * (s t₀.j)⁻¹ = signUnit t₀.σ := by
        apply Units.ext; rw [bl_signUnit_coe]; exact heq
      have hsi : s t₀.i = signUnit t₀.σ * s t₀.j := by rw [← hunit_eq]; group
      have hoff := hs_off t₀.i t₀.j t₀.hij
      cases hst : t₀.σ <;> rw [hst] at hsi <;> simp [signUnit] at hsi
      · exact hoff.2 hsi
      · exact hoff.1 hsi
    have hcrt := (lem_4_1_crt_lift_proved q hq3 (s t₀.i * (s t₀.j)⁻¹) t₀.σ hrat_ne).1
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right _ (by omega)
    have hd_le_D : (d : ℝ) ≤ (q : ℝ) ^ α := hG1 t₀
    have hp_le_L0 : (p : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) := by
      have h1 : (p : ℝ) ≤ (L rStar : ℝ) := by exact_mod_cast hp_le_Lr
      have h2 : (L rStar : ℝ) ≤ (L 0 : ℝ) := band_step_le hM_ge2 hL_step hrStar_lt (Nat.zero_le _)
      have h3 : (L 0 : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) := by
        simpa [L, bandLen] using Nat.floor_le (show (0 : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) by positivity)
      exact h1.trans (h2.trans h3)
    have hpd_le : (p : ℝ) * (d : ℝ) / (q : ℝ) ≤ (q : ℝ) ^ (-κ) := by
      have h1 : (p : ℝ) * (d : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) * (q : ℝ) ^ α :=
        mul_le_mul hp_le_L0 hd_le_D (by positivity) (by positivity)
      have h2 : (q : ℝ) ^ (1 - α - κ) * (q : ℝ) ^ α = (q : ℝ) ^ (1 - κ) := by
        rw [← Real.rpow_add hqpos]; ring_nf
      rw [div_le_iff₀ hqpos]
      have h3 : (q : ℝ) ^ (-κ) * (q : ℝ) = (q : ℝ) ^ (1 - κ) := by
        conv_rhs => rw [show (1 - κ : ℝ) = -κ + 1 by ring]
        rw [Real.rpow_add hqpos, Real.rpow_one]
      linarith [h1, h2, h3]
    have hpd_lt_half : (p : ℝ) * (d : ℝ) / (q : ℝ) ≤ 1 / 4 := by
      have h1 : (p : ℝ) * (d : ℝ) ≤ (q : ℝ) ^ (1 - κ) := by
        have ha : (p : ℝ) * (d : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) * (q : ℝ) ^ α :=
          mul_le_mul hp_le_L0 hd_le_D (by positivity) (by positivity)
        have hb : (q : ℝ) ^ (1 - α - κ) * (q : ℝ) ^ α = (q : ℝ) ^ (1 - κ) := by
          rw [← Real.rpow_add hqpos]; ring_nf
        exact ha.trans_eq hb
      rw [div_le_iff₀ hqpos]
      linarith [h1, hq1k]
    have hd_lt_q : d < q := by
      have : (d : ℝ) < (q : ℝ) := by
        have h1 : (q : ℝ) ^ α ≤ (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
        have h2 : (q : ℝ) ^ (1 / 5 : ℝ) < (q : ℝ) := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < q)) (by norm_num : (1 / 5 : ℝ) < 1)
        exact lt_of_le_of_lt (hd_le_D.trans h1) h2
      exact_mod_cast this
    have hval_spike : ((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ)).val = d := by
      have h1 : (m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ) = (d : ZMod q) := hcrt
      rw [h1, ZMod.val_natCast_of_lt hd_lt_q]
    have hsin_spike_pos : 0 < |Real.sin (Real.pi * ((p : ℝ) * ((d : ℝ) / (q : ℝ))))| := by
      have hpd_pos : 0 < (p : ℝ) * ((d : ℝ) / (q : ℝ)) := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        positivity
      have hpi_le : Real.pi * ((p : ℝ) * ((d : ℝ) / (q : ℝ))) < Real.pi := by
        have h1 : (p : ℝ) * ((d : ℝ) / (q : ℝ)) = (p : ℝ) * (d : ℝ) / (q : ℝ) := by ring
        nlinarith [Real.pi_pos, hpd_lt_half, h1]
      have hsin_pos : 0 < Real.sin (Real.pi * ((p : ℝ) * ((d : ℝ) / (q : ℝ)))) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) hpi_le
      exact abs_pos.mpr (ne_of_gt hsin_pos)
    have hsin_spike_le : |Real.sin (Real.pi * ((p : ℝ) * ((d : ℝ) / (q : ℝ))))| ≤ Real.pi * (q : ℝ) ^ (-κ) := by
      have h1 := abs_sin_le_pi_mul_distToInt ((p : ℝ) * ((d : ℝ) / (q : ℝ)))
      have h2 : distToInt ((p : ℝ) * ((d : ℝ) / (q : ℝ))) ≤ (p : ℝ) * (d : ℝ) / (q : ℝ) := by
        refine (distToInt_le_abs _).trans ?_
        rw [abs_of_nonneg (by positivity)]
        ring_nf; rfl
      calc |Real.sin (Real.pi * ((p : ℝ) * ((d : ℝ) / (q : ℝ))))|
          ≤ Real.pi * distToInt ((p : ℝ) * ((d : ℝ) / (q : ℝ))) := h1
        _ ≤ Real.pi * ((p : ℝ) * (d : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left h2 (le_of_lt Real.pi_pos)
        _ ≤ Real.pi * (q : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_left hpd_le (le_of_lt Real.pi_pos)
    -- Bound the other sign factor (t₀.i, t₀.j, !t₀.σ) as > 0 and ≤ 1
    have hother_ne : (⟨t₀.i, t₀.j, t₀.hij, !t₀.σ⟩ : IndexTriple n) ≠ t₀ := by
      intro h; have := congrArg IndexTriple.σ h; cases hst : t₀.σ <;> simp [hst] at this
    have hsin_other_pos : 0 < |Real.sin (Real.pi * ((p : ℝ) * angleOf q s t₀ ⟨t₀.i, t₀.j, t₀.hij, !t₀.σ⟩))| := by
      have hg := hp_good_s ⟨t₀.i, t₀.j, t₀.hij, !t₀.σ⟩ hother_ne
      have hs := two_mul_distToInt_le_abs_sin ((p : ℝ) * angleOf q s t₀ ⟨t₀.i, t₀.j, t₀.hij, !t₀.σ⟩)
      have hpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
      linarith [hg, hs, hpos]
    have hfactor_ge : (q : ℝ) ^ κ / Real.pi ≤
        (|Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
         |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ := by
      have hprod_pos_le :
          0 < |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
              |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| ∧
          |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
              |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| ≤
          Real.pi * (q : ℝ) ^ (-κ) := by
        cases hst : t₀.σ
        · have hval2 : ((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val = d := by
            have h1 := hval_spike
            rw [hst, show signZMod false = -1 from rfl, sub_neg_eq_add] at h1
            exact h1
          have hang1 : angleOf q s t₀ ⟨t₀.i, t₀.j, t₀.hij, !t₀.σ⟩ =
              ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) := by
            dsimp only [angleOf, m₀]
            rw [hst]
            rfl
          rw [hval2, ← hang1]
          exact ⟨mul_pos hsin_other_pos hsin_spike_pos,
            (mul_le_mul (Real.abs_sin_le_one _) hsin_spike_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
        · have hval1 : ((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val = d := by
            have h1 := hval_spike
            rw [hst, show signZMod true = 1 from rfl] at h1
            exact h1
          have hang2 : angleOf q s t₀ ⟨t₀.i, t₀.j, t₀.hij, !t₀.σ⟩ =
              ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
            dsimp only [angleOf, m₀]
            rw [hst]
            change ((((crtMultiplier q (s t₀.i * (s t₀.j)⁻¹) true : ZMod q) *
              (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - (-1))).val : ℝ) / (q : ℝ)) = _
            rw [sub_neg_eq_add]
          rw [hval1, ← hang2]
          exact ⟨mul_pos hsin_spike_pos hsin_other_pos,
            (mul_le_mul hsin_spike_le (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)⟩
      have hinv := inv_anti₀ hprod_pos_le.1 hprod_pos_le.2
      have hcalc : (Real.pi * (q : ℝ) ^ (-κ))⁻¹ = (q : ℝ) ^ κ / Real.pi := by
        rw [mul_inv, Real.rpow_neg (le_of_lt hqpos), inv_inv, div_eq_mul_inv, mul_comm]
      exact hcalc ▸ hinv
    have hmul_ge : (q : ℝ) ^ κ / Real.pi ≤
        (|Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
         |Real.sin (Real.pi * ((p : ℝ) *
            ((((m₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ *
        ∏ a ∈ (Finset.univ.erase t₀.j).erase t₀.i,
          (|Real.sin (Real.pi * ((p : ℝ) *
              ((((m₀ : ZMod q) * (((s a * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
           |Real.sin (Real.pi * ((p : ℝ) *
              ((((m₀ : ZMod q) * (((s a * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ := by
      calc (q : ℝ) ^ κ / Real.pi = ((q : ℝ) ^ κ / Real.pi) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul hfactor_ge hrest_ge1 zero_le_one (by positivity)
    have hdiv_eq : (q : ℝ) ^ κ / ((2 : ℝ) ^ (n - 1) * Real.pi) =
        ((2 : ℝ) ^ (n - 1))⁻¹ * ((q : ℝ) ^ κ / Real.pi) := by ring
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_left hmul_ge (by positivity)
  -- Final triangle-inequality contradiction from Φ_s(p * m₀) = Φ_t(p * m₀)
  have hspike_eq : Phi_term q s t₀.j (pU * m₀) =
      (∑ b : Fin n, Phi_term q t b (pU * m₀)) - ∑ j ∈ Finset.univ.erase t₀.j, Phi_term q s j (pU * m₀) := by
    have hsum_s : Phi q s (pU * m₀) =
        Phi_term q s t₀.j (pU * m₀) + ∑ j ∈ Finset.univ.erase t₀.j, Phi_term q s j (pU * m₀) := by
      unfold Phi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀.j)]
    have hsum_t : Phi q t (pU * m₀) = ∑ b : Fin n, Phi_term q t b (pU * m₀) := rfl
    linarith [hPhi_eq, hsum_s, hsum_t]
  have hupper_total : |Phi_term q s t₀.j (pU * m₀)| ≤
      ((2 * n - 1 : ℕ) : ℝ) * ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1)) := by
    rw [hspike_eq]
    calc |(∑ b : Fin n, Phi_term q t b (pU * m₀)) - ∑ j ∈ Finset.univ.erase t₀.j, Phi_term q s j (pU * m₀)|
        ≤ |∑ b : Fin n, Phi_term q t b (pU * m₀)| + |∑ j ∈ Finset.univ.erase t₀.j, Phi_term q s j (pU * m₀)| :=
          abs_sub _ _
      _ ≤ (∑ b : Fin n, |Phi_term q t b (pU * m₀)|) +
          (∑ j ∈ Finset.univ.erase t₀.j, |Phi_term q s j (pU * m₀)|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _b : Fin n, ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1))) +
          (∑ _j ∈ Finset.univ.erase t₀.j, ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1))) :=
          add_le_add (Finset.sum_le_sum fun b _ => hterm_upper_t b)
            (Finset.sum_le_sum fun j hj => hterm_upper_s j (Finset.ne_of_mem_erase hj))
      _ = ((2 * n - 1 : ℕ) : ℝ) * ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem (Finset.mem_univ t₀.j), nsmul_eq_mul]
          have h2n1 : (n : ℝ) + ((n - 1 : ℕ) : ℝ) = ((2 * n - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n + (n - 1) = 2 * n - 1)
          rw [← add_mul, h2n1]
  have hcontra : (q : ℝ) ^ κ ≤ ((2 * n - 1 : ℕ) : ℝ) * Real.pi * (M : ℝ) ^ (2 * n - 2) := by
    have hle := hspike_lower.trans hupper_total
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (2 : ℝ) ^ (n - 1) * Real.pi by positivity)
    have hl : (2 : ℝ) ^ (n - 1) * Real.pi * ((q : ℝ) ^ κ / ((2 : ℝ) ^ (n - 1) * Real.pi)) = (q : ℝ) ^ κ := by
      field_simp [Real.pi_ne_zero]
    have hr : (2 : ℝ) ^ (n - 1) * Real.pi * (((2 * n - 1 : ℕ) : ℝ) * ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1))) =
        ((2 * n - 1 : ℕ) : ℝ) * Real.pi * (M : ℝ) ^ (2 * n - 2) := by
      field_simp
    rw [hl, hr] at hmul
    exact hmul
  exact not_le_of_gt hspike_win hcontra

end LauretLinowitz.Proofs
