module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import LauretLinowitz.Defs.Genericity
public import LauretLinowitz.Proofs.Residues
public import LauretLinowitz.Proofs.FejerAndPrimes
public import LauretLinowitz.Proofs.BandLadder
public import LauretLinowitz.Proofs.InverseKill
public import LauretLinowitz.Proofs.Reconstruction
public import LauretLinowitz.Proofs.BadDensity
public import LauretLinowitz.Proofs.MainDensity

@[expose] public section

/-!
# Top-Level Assembly of Theorems 4.3, 4.4, 5.1, and 1.1

Instantiates the parametrized proofs of `BandLadder`, `InverseKill`, `Reconstruction`,
and `MainDensity` using `Residues` and `BadDensity`, plus the elementary threshold bound
`6 * gcdBound q α * spikeBound n q α κ < q`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz
open Filter

theorem thm_4_3_band_ladder_proved (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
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
          (u : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ) :=
  thm_4_3_band_ladder_of n hn κ hκ
    (fun q hq s t hoff hiso m => lem_2_1_phi_eq_proved n q (by omega) hq s t hoff hiso m)
    (fun q hq t b m k => (eq_2_6_modulus_identity_proved n q (by omega) hq t b m k).2)

theorem thm_4_4_inverse_kill_proved (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q₁ : ℕ, 3 ≤ q₁ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₁ ≤ q →
      ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
        ¬ Isospectral s (fun j => (s j)⁻¹) :=
  thm_4_4_inverse_kill_of n hn κ hκ
    (fun q hq s t hoff hiso m => lem_2_1_phi_eq_proved n q (by omega) hq s t hoff hiso m)
    (fun q hq t b m k => (eq_2_6_modulus_identity_proved n q (by omega) hq t b m k).2)

theorem thm_5_1_reconstruction_proved (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      (∀ q : ℕ, q₂ ≤ q → 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ)) ∧
      ∀ q : ℕ, q₂ ≤ q → ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
        IsSpectrallyUnique s := by
  have h_small : ∃ q₃ : ℕ, 3 ≤ q₃ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₃ ≤ q → 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ) := by
    obtain ⟨Clog, hClog_pos, hlog⟩ := log_le_rpow_const (1 / 5 : ℝ) (by norm_num)
    set K : ℝ := 6 * (200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Clog + 1)
    have hK_pos : 0 < K := by positivity
    refine ⟨max 3 (Nat.ceil (K ^ (5 / 2 : ℝ)) + 1), le_max_left _ _, ?_⟩
    intro α hα hsum q hq
    have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    have hqK : K ^ (5 / 2 : ℝ) < (q : ℝ) := by
      have hceil : (Nat.ceil (K ^ (5 / 2 : ℝ)) + 1 : ℕ) ≤ q := le_trans (le_max_right _ _) hq
      have hceilR : (Nat.ceil (K ^ (5 / 2 : ℝ)) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hceil
      have hle := Nat.le_ceil (K ^ (5 / 2 : ℝ))
      linarith
    have hK_lt : K < (q : ℝ) ^ (2 / 5 : ℝ) := by
      have hr := Real.rpow_lt_rpow (by positivity) hqK (by norm_num : (0 : ℝ) < 2 / 5)
      rw [← Real.rpow_mul (le_of_lt hK_pos)] at hr
      norm_num at hr
      exact hr
    have hlog_nn : 0 ≤ 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg hq1)
    have hM_le : (fejerParam n q : ℝ) ≤
        (200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Clog + 1) * (q : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 : (fejerParam n q : ℝ) < 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) + 1 :=
        Nat.ceil_lt_add_one hlog_nn
      have h2 : Real.log (q : ℝ) ≤ Clog * (q : ℝ) ^ (1 / 5 : ℝ) := hlog (q : ℝ) hq1
      have h3 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
      have h4 : 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) ≤
          200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (Clog * (q : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith
    have hexp : (q : ℝ) ^ α * (q : ℝ) ^ (α + 2 * κ) ≤ (q : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_add hqpos]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    unfold gcdBound spikeBound
    calc 6 * (q : ℝ) ^ α * ((fejerParam n q : ℝ) * (q : ℝ) ^ (α + 2 * κ))
        = (6 * (fejerParam n q : ℝ)) * ((q : ℝ) ^ α * (q : ℝ) ^ (α + 2 * κ)) := by ring
      _ ≤ (K * (q : ℝ) ^ (1 / 5 : ℝ)) * (q : ℝ) ^ (2 / 5 : ℝ) := by
            apply mul_le_mul _ hexp (by positivity) (by positivity)
            dsimp [K]; linarith
      _ = K * (q : ℝ) ^ (3 / 5 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hqpos]; norm_num
      _ < (q : ℝ) ^ (2 / 5 : ℝ) * (q : ℝ) ^ (3 / 5 : ℝ) :=
            mul_lt_mul_of_pos_right hK_lt (by positivity)
      _ = (q : ℝ) := by
            rw [← Real.rpow_add hqpos]; norm_num
  exact thm_5_1_reconstruction_of n hn κ hκ
    (fun q _ hq s t hiso => (lem_2_1_invariants_proved n q (by omega) hq s t hiso).2.2)
    (fun _ _ s t hiso => isometric_imp_isospectral s t hiso)
    (thm_4_3_band_ladder_proved n hn κ hκ)
    (thm_4_4_inverse_kill_proved n hn κ hκ)
    h_small

theorem thm_1_1_power_saving_proved (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      1 - cumulativeUniqueness n x ≤ C * x ^ (-(1 / 6 : ℝ) + δ) :=
  thm_1_1_power_saving_of n hn δ hδ
    (thm_5_1_reconstruction_proved n hn)
    (thm_6_3_bad_density_proved n hn)

theorem thm_1_1_one_seventh_proved (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      1 - cumulativeUniqueness n x ≤ C * x ^ (-(1 / 7 : ℝ)) :=
  thm_1_1_one_seventh_of n hn
    (thm_5_1_reconstruction_proved n hn)
    (thm_6_3_bad_density_proved n hn)

theorem thm_1_1_tendsto_one_proved (n : ℕ) (hn : 3 ≤ n) :
    Tendsto (cumulativeUniqueness n) atTop (nhds 1) :=
  thm_1_1_tendsto_one_of n hn
    (thm_5_1_reconstruction_proved n hn)
    (thm_6_3_bad_density_proved n hn)

theorem thm_1_1_all_dim_given_dim3_proved
    (h_dim3 : ∀ q : ℕ, 1 ≤ q → ∀ s t : Omega 2 q, Isospectral s t → Isometric s t)
    (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (cumulativeUniqueness n) atTop (nhds 1) :=
  thm_1_1_all_dim_given_dim3_of h_dim3 n hn
    thm_5_1_reconstruction_proved
    thm_6_3_bad_density_proved

end LauretLinowitz.Proofs
