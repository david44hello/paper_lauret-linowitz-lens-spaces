module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.Genericity
public import LauretLinowitz.Proofs.CRTLift
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Section 5: Algebraic Reconstruction over Arbitrary Composite Moduli

Proves all three steps and the top-level assembly of Theorem 5.1:
- `thm_5_1_step1_bijection_proved`: spike-matching map `ψ : R → R` is bijective under `(G3a)`.
- `thm_5_1_step2_ratio_eq_proved`: exact full-modulus signed ratio equality `ℛ(t) = ℛ(s)`.
- `thm_5_1_step3_classif_proved`: pure algebraic classification `t ~ s ∨ t ~ s⁻¹` under `(G3b)`.
- `thm_5_1_reconstruction_of`: full Theorem 5.1 assembly parametrized on `lem_2_1_invariants`,
  `isometric_imp_isospectral`, `thm_4_3_band_ladder`, and `thm_4_4_inverse_kill`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz

private lemma indexTriple_finite (n : ℕ) : Finite (IndexTriple n) := by
  refine Finite.of_injective (fun t : IndexTriple n => (t.i, t.j, t.σ)) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

private lemma signUnit_mul_signUnit {q : ℕ} (b₁ b₂ : Bool) :
    (signUnit b₁ : (ZMod q)ˣ) * signUnit b₂ = signUnit (b₁ == b₂) := by
  cases b₁ <;> cases b₂ <;> simp [signUnit]

private lemma signUnit_self_mul {q : ℕ} (b : Bool) :
    (signUnit b : (ZMod q)ˣ) * signUnit b = 1 := by
  cases b <;> simp [signUnit]

private lemma signZMod_eq_signInt {q : ℕ} (b : Bool) :
    (signZMod b : ZMod q) = (signInt b : ZMod q) := by
  cases b <;> simp [signZMod, signInt]

private lemma signZMod_mul_self {q : ℕ} (b : Bool) :
    (signZMod b : ZMod q) * signZMod b = 1 := by
  cases b <;> simp [signZMod]

private lemma signUnit_coe {q : ℕ} (b : Bool) :
    ((signUnit b : (ZMod q)ˣ) : ZMod q) = signZMod b := by
  cases b <;> simp [signUnit, signZMod]

private lemma pairGcd_pos {n q : ℕ} (hq : 1 ≤ q) (s : Omega n q) (t : IndexTriple n) :
    1 ≤ pairGcd q s t :=
  Nat.gcd_pos_of_pos_right _ (by omega)

private lemma pairGcd_dvd {n q : ℕ} (s : Omega n q) (t : IndexTriple n) :
    pairGcd q s t ∣ q :=
  Nat.gcd_dvd_right _ _

/-! ### Step 1: `ψ : R → R` is a bijection -/

theorem thm_5_1_step1_bijection_proved (n q : ℕ) (α κ : ℝ) (hn : 3 ≤ n) (hq : 3 ≤ q)
    (_hsmall : 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ))
    (s t : Omega n q) (hs : s ∈ GenericSet n q α κ hn)
    (ψ : IndexTriple n → IndexTriple n) (u : IndexTriple n → ℤ)
    (hu : ∀ t₀ : IndexTriple n, 1 ≤ |u t₀| ∧ (|u t₀| : ℝ) < spikeBound n q α κ)
    (hgcd : ∀ t₀ : IndexTriple n,
      (pairGcd q s t₀ : ZMod q) *
        (((t (ψ t₀).i * (t (ψ t₀).j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod (ψ t₀).σ) =
        (u t₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ)) :
    Function.Bijective ψ := by
  have : Finite (IndexTriple n) := indexTriple_finite n
  rw [← Finite.injective_iff_bijective]
  intro t₁ t₂ hψ
  by_contra hne
  rcases hs with ⟨_, hG1, _, hG3a, _, _⟩
  set d₁ := pairGcd q s t₁
  set d₂ := pairGcd q s t₂
  have hd₁_dvd : d₁ ∣ q := pairGcd_dvd s t₁
  have hd₂_dvd : d₂ ∣ q := pairGcd_dvd s t₂
  have hd₁_pos : 1 ≤ d₁ := pairGcd_pos (by omega) s t₁
  have hd₂_pos : 1 ≤ d₂ := pairGcd_pos (by omega) s t₂
  have hd₁_le : (d₁ : ℝ) ≤ gcdBound q α := hG1 t₁
  have hd₂_le : (d₂ : ℝ) ≤ gcdBound q α := hG1 t₂
  have hu₁ := hu t₁
  have hu₂ := hu t₂
  have hcong :
      ((d₂ : ZMod q) * (u t₁ : ZMod q) *
          (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
       (d₁ : ZMod q) * (u t₂ : ZMod q) *
          (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) =
      ((0 : ℤ) : ZMod q) := by
    have h1 := hgcd t₁
    have h2 := hgcd t₂
    rw [hψ] at h1
    calc (d₂ : ZMod q) * (u t₁ : ZMod q) *
            (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
         (d₁ : ZMod q) * (u t₂ : ZMod q) *
            (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)
        = (d₂ : ZMod q) * ((u t₁ : ZMod q) *
            (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ)) -
          (d₁ : ZMod q) * ((u t₂ : ZMod q) *
            (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) := by ring
      _ = (d₂ : ZMod q) * ((d₁ : ZMod q) *
            (((t (ψ t₂).i * (t (ψ t₂).j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod (ψ t₂).σ)) -
          (d₁ : ZMod q) * ((d₂ : ZMod q) *
            (((t (ψ t₂).i * (t (ψ t₂).j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod (ψ t₂).σ)) := by
            rw [← h1, ← h2]
      _ = ((0 : ℤ) : ZMod q) := by push_cast; ring
  have hnot_taut :
      ¬ (t₂.i = t₁.i ∧ t₂.j = t₁.j ∧ t₂.σ = !t₁.σ ∧
         (d₂ : ℤ) * u t₁ = (d₁ : ℤ) * u t₂ ∧ (0 : ℤ) = -2 * signInt t₁.σ * (d₂ : ℤ) * u t₁) := by
    rintro ⟨_, _, _, _, h0⟩
    have hsign : signInt t₁.σ = 1 ∨ signInt t₁.σ = -1 := by
      cases t₁.σ <;> simp [signInt]
    have hd₂_z : (1 : ℤ) ≤ (d₂ : ℤ) := by exact_mod_cast hd₂_pos
    have hu₁_ne : u t₁ ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hu₁; omega
    rcases hsign with hs1 | hs1 <;> rw [hs1] at h0
    · have h2 : (-2 : ℤ) * 1 * (d₂ : ℤ) * u t₁ = 0 := h0.symm
      simp only [mul_eq_zero] at h2
      rcases h2 with ((h | h) | h) | h
      · omega
      · omega
      · omega
      · exact hu₁_ne h
    · have h2 : (-2 : ℤ) * (-1) * (d₂ : ℤ) * u t₁ = 0 := h0.symm
      simp only [mul_eq_zero] at h2
      rcases h2 with ((h | h) | h) | h
      · omega
      · omega
      · omega
      · exact hu₁_ne h
  exact hG3a t₁ t₂ hne d₁ d₂ hd₁_dvd hd₂_dvd hd₁_pos hd₂_pos hd₁_le hd₂_le
    (u t₁) (u t₂) hu₁.1 hu₂.1 (le_of_lt hu₁.2) (le_of_lt hu₂.2)
    0 (Or.inl rfl) hnot_taut hcong

/-! ### Step 2: Exact full-modulus ratio equality `ℛ(t) = ℛ(s)` -/

theorem thm_5_1_step2_ratio_eq_proved (n q : ℕ) (α κ : ℝ) (hn : 3 ≤ n) (hq : 3 ≤ q)
    (hsmall : 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ))
    (s t : Omega n q) (hs : s ∈ GenericSet n q α κ hn)
    (ψ : IndexTriple n → IndexTriple n) (u : IndexTriple n → ℤ)
    (hu : ∀ t₀ : IndexTriple n, 1 ≤ |u t₀| ∧ (|u t₀| : ℝ) < spikeBound n q α κ)
    (hunit : ∀ t₀ : IndexTriple n,
      (crtMultiplier q (s t₀.i * (s t₀.j)⁻¹) t₀.σ : ZMod q) *
        (((t (ψ t₀).i * (t (ψ t₀).j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod (ψ t₀).σ) = (u t₀ : ZMod q))
    (hgcd : ∀ t₀ : IndexTriple n,
      (pairGcd q s t₀ : ZMod q) *
        (((t (ψ t₀).i * (t (ψ t₀).j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod (ψ t₀).σ) =
        (u t₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ)) :
    SignedRatioSet t = SignedRatioSet s := by
  have hbij := thm_5_1_step1_bijection_proved n q α κ hn hq hsmall s t hs ψ u hu hgcd
  rcases hs with ⟨hoff_s, hG1, _, hG3a, _, _⟩
  -- For every ordered pair a ≠ b, extract exact pairing of ψ⁻¹(a, b, ±1)
  have hpair : ∀ a b : Fin n, ∀ hab : a ≠ b,
      ∃ t₁ t₂ : IndexTriple n,
        ψ t₁ = ⟨a, b, hab, true⟩ ∧
        ψ t₂ = ⟨a, b, hab, false⟩ ∧
        t₂.i = t₁.i ∧ t₂.j = t₁.j ∧ t₂.σ = !t₁.σ ∧
        t a * (t b)⁻¹ = signUnit t₁.σ * (s t₁.i * (s t₁.j)⁻¹) := by
    intro a b hab
    obtain ⟨t₁, ht₁⟩ := hbij.2 ⟨a, b, hab, true⟩
    obtain ⟨t₂, ht₂⟩ := hbij.2 ⟨a, b, hab, false⟩
    have hne : t₁ ≠ t₂ := by
      intro heq
      subst heq
      rw [ht₁] at ht₂
      cases ht₂
    set d₁ := pairGcd q s t₁
    set d₂ := pairGcd q s t₂
    have h1 := hgcd t₁
    have h2 := hgcd t₂
    rw [ht₁] at h1
    rw [ht₂] at h2
    change (d₁ : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) =
        (u t₁ : ZMod q) * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) at h1
    change (d₂ : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - (-1)) =
        (u t₂ : ZMod q) * (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ) at h2
    have hcong :
        ((d₂ : ZMod q) * (u t₁ : ZMod q) *
            (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
         (d₁ : ZMod q) * (u t₂ : ZMod q) *
            (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) =
        ((-(2 * (d₁ : ℤ) * (d₂ : ℤ)) : ℤ) : ZMod q) := by
      calc (d₂ : ZMod q) * (u t₁ : ZMod q) *
              (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
           (d₁ : ZMod q) * (u t₂ : ZMod q) *
              (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)
          = (d₂ : ZMod q) * ((u t₁ : ZMod q) *
              (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ)) -
            (d₁ : ZMod q) * ((u t₂ : ZMod q) *
              (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) := by ring
        _ = (d₂ : ZMod q) * ((d₁ : ZMod q) *
              (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)) -
            (d₁ : ZMod q) * ((d₂ : ZMod q) *
              (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - (-1))) := by
              rw [← h1, ← h2]
        _ = ((-(2 * (d₁ : ℤ) * (d₂ : ℤ)) : ℤ) : ZMod q) := by push_cast; ring
    have htaut :
        t₂.i = t₁.i ∧ t₂.j = t₁.j ∧ t₂.σ = !t₁.σ ∧
        (d₂ : ℤ) * u t₁ = (d₁ : ℤ) * u t₂ ∧
        -(2 * (d₁ : ℤ) * (d₂ : ℤ)) = -2 * signInt t₁.σ * (d₂ : ℤ) * u t₁ := by
      by_contra hnot
      exact hG3a t₁ t₂ hne d₁ d₂ (pairGcd_dvd s t₁) (pairGcd_dvd s t₂)
        (pairGcd_pos (by omega) s t₁) (pairGcd_pos (by omega) s t₂)
        (hG1 t₁) (hG1 t₂)
        (u t₁) (u t₂) (hu t₁).1 (hu t₂).1 (le_of_lt (hu t₁).2) (le_of_lt (hu t₂).2)
        (-(2 * (d₁ : ℤ) * (d₂ : ℤ))) (Or.inr (Or.inr rfl)) hnot hcong
    rcases htaut with ⟨hi, hj, hσ, _, hC3⟩
    have hd₂_pos : (1 : ℤ) ≤ (d₂ : ℤ) := by exact_mod_cast pairGcd_pos (by omega) s t₂
    have hu₁_eq : u t₁ = signInt t₁.σ * (d₁ : ℤ) := by
      cases hst : t₁.σ <;> simp only [hst, signInt, ↓reduceIte, Bool.false_eq_true] at hC3 ⊢ <;> nlinarith
    -- Substitute u t₁ = signInt t₁.σ * d₁ into hunit t₁ and cancel unit crtMultiplier
    have hu_crt := hunit t₁
    rw [ht₁] at hu_crt
    simp only [signZMod, ↓reduceIte] at hu_crt
    have hrat_ne : ((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ signZMod t₁.σ := by
      intro heq
      have hunit_eq : s t₁.i * (s t₁.j)⁻¹ = signUnit t₁.σ := by
        apply Units.ext
        rw [signUnit_coe]
        exact heq
      have hsi : s t₁.i = signUnit t₁.σ * s t₁.j := by
        rw [← hunit_eq]; group
      have hne_s := hoff_s t₁.i t₁.j t₁.hij
      cases hst : t₁.σ
      · rw [hst] at hsi; simp [signUnit] at hsi; exact hne_s.2 hsi
      · rw [hst] at hsi; simp [signUnit] at hsi; exact hne_s.1 hsi
    have hcrt := (lem_4_1_crt_lift_proved q hq (s t₁.i * (s t₁.j)⁻¹) t₁.σ hrat_ne).1
    set m₁ := crtMultiplier q (s t₁.i * (s t₁.j)⁻¹) t₁.σ
    have hmul_eq :
        (m₁ : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) =
        (m₁ : ZMod q) * (signZMod t₁.σ * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ)) := by
      calc (m₁ : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)
          = (u t₁ : ZMod q) := hu_crt
        _ = (signInt t₁.σ : ZMod q) * (d₁ : ZMod q) := by rw [hu₁_eq]; push_cast; rfl
        _ = signZMod t₁.σ * ((m₁ : ZMod q) * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ)) := by
            rw [← signZMod_eq_signInt, hcrt]; rfl
        _ = (m₁ : ZMod q) * (signZMod t₁.σ * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ)) := by
            ring
    have hcancel :
        (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) =
        signZMod t₁.σ * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) := by
      have hinv := congrArg (fun x => ((m₁⁻¹ : (ZMod q)ˣ) : ZMod q) * x) hmul_eq
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, one_mul] at hinv
      exact hinv
    have hval_eq :
        ((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) =
        signZMod t₁.σ * ((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      have hsq := signZMod_mul_self (q := q) t₁.σ
      rw [mul_sub, hsq] at hcancel
      exact sub_left_inj.mp hcancel
    refine ⟨t₁, t₂, ht₁, ht₂, hi, hj, hσ, ?_⟩
    apply Units.ext
    rw [hval_eq]
    simp [Units.val_mul, signUnit_coe]
  ext r
  constructor
  · rintro ⟨⟨a, b, hab, ε⟩, rfl⟩
    obtain ⟨t₁, _, _, _, _, _, _, hrat⟩ := hpair a b hab
    refine ⟨⟨t₁.i, t₁.j, t₁.hij, (ε == t₁.σ)⟩, ?_⟩
    dsimp only
    rw [mul_assoc, hrat, ← mul_assoc, signUnit_mul_signUnit]
    ac_rfl
  · rintro ⟨t₀, rfl⟩
    set t_out := ψ t₀
    obtain ⟨t₁, t₂, ht₁, ht₂, hi, hj, hσ, hrat⟩ := hpair t_out.i t_out.j t_out.hij
    cases hout : t_out.σ
    · have ht0_eq : t₀ = t₂ := hbij.1 (by
        rw [ht₂]
        change t_out = _
        rcases h_eq : t_out with ⟨i, j, hij, σ⟩
        rw [h_eq] at hout
        dsimp only at hout
        subst hout; rfl)
      subst ht0_eq
      refine ⟨⟨t_out.i, t_out.j, t_out.hij, false⟩, ?_⟩
      dsimp only
      rw [mul_assoc (signUnit false), hrat, hi, hj, hσ]
      cases t₁.σ <;> simp [signUnit]
    · have ht0_eq : t₀ = t₁ := hbij.1 (by
        rw [ht₁]
        change t_out = _
        rcases h_eq : t_out with ⟨i, j, hij, σ⟩
        rw [h_eq] at hout
        dsimp only at hout
        subst hout; rfl)
      subst ht0_eq
      refine ⟨⟨t_out.i, t_out.j, t_out.hij, true⟩, ?_⟩
      dsimp only
      rw [mul_assoc (signUnit true), hrat]
      simp [signUnit]

/-! ### Step 3: Pure algebraic classification `t ~ s ∨ t ~ s⁻¹` -/

private lemma condG3b_of_isometric {n q : ℕ} {s s' : Omega n q}
    (hiso : Isometric s s') (hG3b : CondG3b q s) : CondG3b q s' := by
  rcases hiso with ⟨σ, ε, c, h⟩
  intro i₁ i₂ i₃ j₁ j₂ j₃ hne
  have hrel : ∀ k : Fin n, s' k = signUnit (ε (σ⁻¹ k)) * c * s (σ⁻¹ k) := by
    intro k
    have := h (σ⁻¹ k)
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using this
  have hne' : ({σ⁻¹ i₁, σ⁻¹ i₂, σ⁻¹ i₃} : Multiset (Fin n)) ≠
      ({σ⁻¹ j₁, σ⁻¹ j₂, σ⁻¹ j₃} : Multiset (Fin n)) := by
    intro heq
    apply hne
    have hmap := congrArg (Multiset.map σ) heq
    simpa [Multiset.map_cons] using hmap
  have h3 := hG3b (σ⁻¹ i₁) (σ⁻¹ i₂) (σ⁻¹ i₃) (σ⁻¹ j₁) (σ⁻¹ j₂) (σ⁻¹ j₃) hne'
  rw [hrel i₁, hrel i₂, hrel i₃, hrel j₁, hrel j₂, hrel j₃]
  set sg₁ : (ZMod q)ˣ := signUnit (ε (σ⁻¹ i₁)) * signUnit (ε (σ⁻¹ i₂)) * signUnit (ε (σ⁻¹ i₃))
  set sg₂ : (ZMod q)ˣ := signUnit (ε (σ⁻¹ j₁)) * signUnit (ε (σ⁻¹ j₂)) * signUnit (ε (σ⁻¹ j₃))
  have hsg₁_eq : sg₁ = signUnit (((ε (σ⁻¹ i₁) == ε (σ⁻¹ i₂)) == ε (σ⁻¹ i₃))) := by
    dsimp only [sg₁]
    rw [signUnit_mul_signUnit, signUnit_mul_signUnit]
  have hsg₂_eq : sg₂ = signUnit (((ε (σ⁻¹ j₁) == ε (σ⁻¹ j₂)) == ε (σ⁻¹ j₃))) := by
    dsimp only [sg₂]
    rw [signUnit_mul_signUnit, signUnit_mul_signUnit]
  have hsg_cases : sg₁ = sg₂ ∨ sg₁ = -sg₂ := by
    rw [hsg₁_eq, hsg₂_eq]
    cases ((ε (σ⁻¹ i₁) == ε (σ⁻¹ i₂)) == ε (σ⁻¹ i₃)) <;>
    cases ((ε (σ⁻¹ j₁) == ε (σ⁻¹ j₂)) == ε (σ⁻¹ j₃)) <;>
    simp [signUnit]
  have hlhs :
      (signUnit (ε (σ⁻¹ i₁)) * c * s (σ⁻¹ i₁)) *
      (signUnit (ε (σ⁻¹ i₂)) * c * s (σ⁻¹ i₂)) *
      (signUnit (ε (σ⁻¹ i₃)) * c * s (σ⁻¹ i₃)) =
      sg₁ * (c * c * c) * (s (σ⁻¹ i₁) * s (σ⁻¹ i₂) * s (σ⁻¹ i₃)) := by
    dsimp only [sg₁]; ac_rfl
  have hrhs :
      (signUnit (ε (σ⁻¹ j₁)) * c * s (σ⁻¹ j₁)) *
      (signUnit (ε (σ⁻¹ j₂)) * c * s (σ⁻¹ j₂)) *
      (signUnit (ε (σ⁻¹ j₃)) * c * s (σ⁻¹ j₃)) =
      sg₂ * (c * c * c) * (s (σ⁻¹ j₁) * s (σ⁻¹ j₂) * s (σ⁻¹ j₃)) := by
    dsimp only [sg₂]; ac_rfl
  rw [hlhs, hrhs]
  constructor <;> intro heq
  · rcases hsg_cases with hsg | hsg
    · rw [hsg] at heq
      exact h3.1 (mul_left_cancel heq)
    · rw [hsg, neg_mul, neg_mul] at heq
      have hneg : sg₂ * (c * c * c) * (-(s (σ⁻¹ i₁) * s (σ⁻¹ i₂) * s (σ⁻¹ i₃))) =
          sg₂ * (c * c * c) * (s (σ⁻¹ j₁) * s (σ⁻¹ j₂) * s (σ⁻¹ j₃)) := by
        simpa [mul_neg] using heq
      have hcan := mul_left_cancel hneg
      exact h3.2 (by rw [← hcan, neg_neg])
  · rcases hsg_cases with hsg | hsg
    · rw [hsg] at heq
      have hneg : sg₂ * (c * c * c) * (s (σ⁻¹ i₁) * s (σ⁻¹ i₂) * s (σ⁻¹ i₃)) =
          sg₂ * (c * c * c) * (-(s (σ⁻¹ j₁) * s (σ⁻¹ j₂) * s (σ⁻¹ j₃))) := by
        simpa [mul_neg] using heq
      exact h3.2 (mul_left_cancel hneg)
    · rw [hsg, neg_mul, neg_mul] at heq
      have hneg := congrArg Neg.neg heq
      simp only [neg_neg] at hneg
      exact h3.1 (mul_left_cancel hneg)

private lemma signedRatioSet_of_isometric {n q : ℕ} {s s' : Omega n q}
    (hiso : Isometric s s') : SignedRatioSet s' = SignedRatioSet s := by
  have hsub : ∀ {u v : Omega n q}, Isometric u v → SignedRatioSet v ⊆ SignedRatioSet u := by
    rintro u v ⟨σ, ε, c, h⟩ r ⟨⟨i, j, hij, τ⟩, rfl⟩
    refine ⟨⟨σ⁻¹ i, σ⁻¹ j, fun heq => hij (σ.symm.injective heq),
      ((τ == ε (σ⁻¹ i)) == ε (σ⁻¹ j))⟩, ?_⟩
    dsimp only
    have hinv_apply : ∀ k : Fin n, σ (σ⁻¹ k) = k := fun k => Equiv.apply_symm_apply σ k
    have hi : v i = signUnit (ε (σ⁻¹ i)) * c * u (σ⁻¹ i) := by
      have := h (σ⁻¹ i); rw [hinv_apply i] at this; exact this
    have hj : v j = signUnit (ε (σ⁻¹ j)) * c * u (σ⁻¹ j) := by
      have := h (σ⁻¹ j); rw [hinv_apply j] at this; exact this
    rw [hi, hj]
    have hinv : (signUnit (ε (σ⁻¹ j)) * c * u (σ⁻¹ j))⁻¹ =
        signUnit (ε (σ⁻¹ j)) * c⁻¹ * (u (σ⁻¹ j))⁻¹ := by
      rw [mul_inv, mul_inv]
      have hsj : (signUnit (ε (σ⁻¹ j)) : (ZMod q)ˣ)⁻¹ = signUnit (ε (σ⁻¹ j)) := by
        cases ε (σ⁻¹ j) <;> simp [signUnit]
      rw [hsj]
    rw [hinv, ← signUnit_mul_signUnit, ← signUnit_mul_signUnit]
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel c
    calc signUnit τ * (signUnit (ε (σ⁻¹ i)) * c * u (σ⁻¹ i)) *
          (signUnit (ε (σ⁻¹ j)) * c⁻¹ * (u (σ⁻¹ j))⁻¹)
        = (signUnit τ * signUnit (ε (σ⁻¹ i)) * signUnit (ε (σ⁻¹ j))) *
          (c * c⁻¹) * (u (σ⁻¹ i) * (u (σ⁻¹ j))⁻¹) := by ac_rfl
      _ = signUnit τ * signUnit (ε (σ⁻¹ i)) * signUnit (ε (σ⁻¹ j)) * u (σ⁻¹ i) * (u (σ⁻¹ j))⁻¹ := by
          rw [hcc, mul_one]; ac_rfl
  exact Set.Subset.antisymm (hsub hiso) (hsub ((isometric_equivalence n q).symm hiso))

private lemma isometric_inv {n q : ℕ} {s s' : Omega n q}
    (hiso : Isometric s s') : Isometric (fun j => (s j)⁻¹) (fun j => (s' j)⁻¹) := by
  rcases hiso with ⟨σ, ε, c, h⟩
  refine ⟨σ, ε, c⁻¹, fun j => ?_⟩
  dsimp only
  rw [h j, mul_inv, mul_inv]
  have hsj : (signUnit (ε j) : (ZMod q)ˣ)⁻¹ = signUnit (ε j) := by
    cases ε j <;> simp [signUnit]
  rw [hsj]

private lemma offDiagonal_of_isometric {n q : ℕ} {s s' : Omega n q}
    (hiso : Isometric s s') (hoff : OffDiagonal s) : OffDiagonal s' := by
  rcases hiso with ⟨σ, ε, c, h⟩
  intro i j hij
  have hne : σ⁻¹ i ≠ σ⁻¹ j := fun heq => hij (σ.symm.injective heq)
  have hpair := hoff (σ⁻¹ i) (σ⁻¹ j) hne
  have hinv_apply : ∀ k : Fin n, σ (σ⁻¹ k) = k := fun k => Equiv.apply_symm_apply σ k
  have hi : s' i = signUnit (ε (σ⁻¹ i)) * c * s (σ⁻¹ i) := by
    have := h (σ⁻¹ i); rw [hinv_apply i] at this; exact this
  have hj : s' j = signUnit (ε (σ⁻¹ j)) * c * s (σ⁻¹ j) := by
    have := h (σ⁻¹ j); rw [hinv_apply j] at this; exact this
  rw [hi, hj]
  cases ε (σ⁻¹ i) <;> cases ε (σ⁻¹ j) <;> simp only [signUnit, ↓reduceIte, Bool.false_eq_true,
    one_mul, neg_mul, neg_neg]
  · exact ⟨fun heq => hpair.1 (mul_left_cancel (neg_inj.mp heq)),
           fun heq => hpair.2 (mul_left_cancel (by
             have h1 := congrArg Neg.neg heq
             simpa [mul_neg] using h1))⟩
  · exact ⟨fun heq => hpair.2 (mul_left_cancel (by
             have h1 := congrArg Neg.neg heq
             simpa [mul_neg] using h1)),
           fun heq => hpair.1 (mul_left_cancel (neg_inj.mp heq))⟩
  · exact ⟨fun heq => hpair.2 (mul_left_cancel (by simpa [mul_neg] using heq)),
           fun heq => hpair.1 (mul_left_cancel heq)⟩
  · exact ⟨fun heq => hpair.1 (mul_left_cancel heq),
           fun heq => hpair.2 (mul_left_cancel (by simpa [mul_neg] using heq))⟩

private lemma multiset_triple_eq_mem {α : Type*} [DecidableEq α] {a b c x y z : α}
    (h : ({a, b, c} : Multiset α) = {x, y, z}) :
    a ∈ ({x, y, z} : Multiset α) ∧ b ∈ ({x, y, z} : Multiset α) ∧ c ∈ ({x, y, z} : Multiset α) := by
  rw [← h]
  simp

private lemma multiset_pair_eq {α : Type*} [DecidableEq α] {a b x y : α}
    (h : ({a, b} : Multiset α) = {x, y}) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ha : a ∈ ({x, y} : Multiset α) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    have h1 := congrArg (fun m => m.erase a) h
    simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at h1
    exact Multiset.singleton_inj.mp h1
  · right; refine ⟨rfl, ?_⟩
    have h1 : ({a, b} : Multiset α) = {a, x} := by rw [h, Multiset.pair_comm]
    have h2 := congrArg (fun m => m.erase a) h1
    simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at h2
    exact Multiset.singleton_inj.mp h2

private lemma exists_perm_sending_pair {n : ℕ} (i₀ j₀ a b : Fin n)
    (hij : i₀ ≠ j₀) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin n), σ j₀ = a ∧ σ i₀ = b := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap j₀ a
  have h1 : τ₁ j₀ = a := Equiv.swap_apply_left j₀ a
  have hne : τ₁ i₀ ≠ a := by
    rw [← h1]
    exact fun heq => hij (τ₁.injective heq)
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ i₀) b
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · change τ₂ (τ₁ j₀) = a
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hab
  · change τ₂ (τ₁ i₀) = b
    exact Equiv.swap_apply_left _ _

theorem thm_5_1_step3_classif_proved (n q : ℕ) (hn : 3 ≤ n)
    (s t : Omega n q) (hG3b : CondG3b q s) (ht : OffDiagonal t)
    (hR : SignedRatioSet t = SignedRatioSet s) :
    Isometric t s ∨ Isometric t (fun j => (s j)⁻¹) := by
  set idx0 : Fin n := finZeroOfThreeLe hn
  set idx1 : Fin n := finOneOfThreeLe hn
  have h01 : idx0 ≠ idx1 := by
    intro h; have := congrArg Fin.val h; simp [idx0, idx1, finZeroOfThreeLe, finOneOfThreeLe] at this
  -- Rescale t to t' ~ t with t' 0 = 1
  let t' : Omega n q := fun j => (t idx0)⁻¹ * t j
  have ht_iso : Isometric t t' := ⟨1, fun _ => true, (t idx0)⁻¹, fun j => by simp [t', signUnit]⟩
  have ht'0 : t' idx0 = 1 := by simp [t']
  have ht'_off : OffDiagonal t' := offDiagonal_of_isometric ht_iso ht
  have ht'_R : SignedRatioSet t' = SignedRatioSet s := by
    rw [signedRatioSet_of_isometric ht_iso, hR]
  -- t' 1 = t' 1 * (t' 0)⁻¹ ∈ SignedRatioSet t' = SignedRatioSet s
  have ht'1_mem : t' idx1 ∈ SignedRatioSet s := by
    rw [← ht'_R]
    refine ⟨⟨idx1, idx0, h01.symm, true⟩, ?_⟩
    simp [signUnit, ht'0]
  rcases ht'1_mem with ⟨⟨i₀, j₀, hij₀, σ₀⟩, ht'1_eq⟩
  -- Build s' ~ s with s' 0 = 1 and s' 1 = t' 1
  obtain ⟨π, hπj, hπi⟩ := exists_perm_sending_pair i₀ j₀ idx0 idx1 hij₀ h01
  let εs : Fin n → Bool := fun j => if j = i₀ then σ₀ else true
  let s' : Omega n q := fun k => signUnit (εs (π⁻¹ k)) * (s j₀)⁻¹ * s (π⁻¹ k)
  have hs_iso : Isometric s s' := ⟨π, εs, (s j₀)⁻¹, fun j => by simp [s']⟩
  have hs'0 : s' idx0 = 1 := by
    have hπinv0 : π⁻¹ idx0 = j₀ := by
      apply π.injective; simp [hπj]
    have hne : j₀ ≠ i₀ := hij₀.symm
    dsimp only [s']
    rw [hπinv0]
    simp [εs, hne, signUnit]
  have hs'1 : s' idx1 = t' idx1 := by
    have hπinv1 : π⁻¹ idx1 = i₀ := by
      apply π.injective; simp [hπi]
    dsimp only [s']
    rw [hπinv1]
    simp only [εs, ↓reduceIte]
    rw [ht'1_eq]
    ac_rfl
  have hs'_G3b : CondG3b q s' := condG3b_of_isometric hs_iso hG3b
  have hs'_R : SignedRatioSet t' = SignedRatioSet s' := by
    rw [ht'_R, signedRatioSet_of_isometric hs_iso]
  -- Helper: every k ≥ 2 is either Type I (∃ b ≥ 2, t' k = ± s' b) or Type II (∃ a ≥ 2, t' k = ± s' 1 * (s' a)⁻¹)
  have hclass_k : ∀ k : Fin n, k ≠ idx0 → k ≠ idx1 →
      (∃ b : Fin n, b ≠ idx0 ∧ b ≠ idx1 ∧ (t' k = s' b ∨ t' k = -s' b)) ∨
      (∃ a : Fin n, a ≠ idx0 ∧ a ≠ idx1 ∧ (t' k = s' idx1 * (s' a)⁻¹ ∨ t' k = -(s' idx1 * (s' a)⁻¹))) := by
    intro k hk0 hk1
    have hm1 : t' k ∈ SignedRatioSet s' := by
      rw [← hs'_R]
      refine ⟨⟨k, idx0, hk0, true⟩, ?_⟩
      simp [signUnit, ht'0]
    have hm2 : t' k * (s' idx1)⁻¹ ∈ SignedRatioSet s' := by
      rw [← hs'_R, hs'1]
      refine ⟨⟨k, idx1, hk1, true⟩, ?_⟩
      simp [signUnit]
    rcases hm1 with ⟨⟨b₁, a₁, hba₁, e₁⟩, heq₁⟩
    rcases hm2 with ⟨⟨b₂, a₂, hba₂, e₂⟩, heq₂⟩
    -- Eliminate t' k: s' b₁ * s' a₂ * s' 0 = ± s' 1 * s' b₂ * s' a₁
    have hprod_pm :
        s' b₁ * s' a₂ * s' idx0 = s' idx1 * s' b₂ * s' a₁ ∨
        s' b₁ * s' a₂ * s' idx0 = -(s' idx1 * s' b₂ * s' a₁) := by
      have h1 : signUnit e₁ * s' b₁ * (s' a₁)⁻¹ * (s' idx1)⁻¹ = signUnit e₂ * s' b₂ * (s' a₂)⁻¹ := by
        rw [← heq₁, heq₂]
      have h2 := congrArg (fun x => x * s' a₁ * s' a₂ * s' idx1) h1
      have hl : signUnit e₁ * s' b₁ * (s' a₁)⁻¹ * (s' idx1)⁻¹ * s' a₁ * s' a₂ * s' idx1 =
          signUnit e₁ * (s' b₁ * s' a₂ * s' idx0) := by
        rw [hs'0, mul_one]
        have ha1 : (s' a₁)⁻¹ * s' a₁ = 1 := inv_mul_cancel _
        have hi1 : (s' idx1)⁻¹ * s' idx1 = 1 := inv_mul_cancel _
        calc signUnit e₁ * s' b₁ * (s' a₁)⁻¹ * (s' idx1)⁻¹ * s' a₁ * s' a₂ * s' idx1
            = signUnit e₁ * (s' b₁ * s' a₂) * ((s' a₁)⁻¹ * s' a₁) * ((s' idx1)⁻¹ * s' idx1) := by ac_rfl
          _ = signUnit e₁ * (s' b₁ * s' a₂) := by rw [ha1, hi1, mul_one, mul_one]
      have hr : signUnit e₂ * s' b₂ * (s' a₂)⁻¹ * s' a₁ * s' a₂ * s' idx1 =
          signUnit e₂ * (s' idx1 * s' b₂ * s' a₁) := by
        have ha2 : (s' a₂)⁻¹ * s' a₂ = 1 := inv_mul_cancel _
        calc signUnit e₂ * s' b₂ * (s' a₂)⁻¹ * s' a₁ * s' a₂ * s' idx1
            = signUnit e₂ * (s' idx1 * s' b₂ * s' a₁) * ((s' a₂)⁻¹ * s' a₂) := by ac_rfl
          _ = signUnit e₂ * (s' idx1 * s' b₂ * s' a₁) := by rw [ha2, mul_one]
      rw [hl, hr] at h2
      cases e₁ <;> cases e₂ <;> simp only [signUnit, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at h2
      · left; exact neg_inj.mp h2
      · right; exact neg_eq_iff_eq_neg.mp h2
      · right; exact h2
      · left; exact h2
    -- By CondG3b, multisets {b₁, a₂, idx0} = {idx1, b₂, a₁}
    have hms : ({b₁, a₂, idx0} : Multiset (Fin n)) = {idx1, b₂, a₁} := by
      by_contra hne
      have hbad := hs'_G3b b₁ a₂ idx0 idx1 b₂ a₁ hne
      rcases hprod_pm with h | h
      · exact hbad.1 h
      · exact hbad.2 h
    by_cases ha1_0 : a₁ = idx0
    · -- Type I
      subst ha1_0
      left
      have hb1_ne0 : b₁ ≠ idx0 := hba₁
      have htk : t' k = s' b₁ ∨ t' k = -s' b₁ := by
        rw [hs'0, inv_one, mul_one] at heq₁
        cases e₁ <;> simp [signUnit] at heq₁
        · exact Or.inr heq₁
        · exact Or.inl heq₁
      have hb1_ne1 : b₁ ≠ idx1 := by
        intro hb11
        subst hb11
        rw [hs'1] at htk
        have hne_t := ht'_off k idx1 hk1
        rcases htk with h | h
        · exact hne_t.1 h
        · exact hne_t.2 h
      exact ⟨b₁, hb1_ne0, hb1_ne1, htk⟩
    · by_cases ha1_1 : a₁ = idx1
      · -- Impossible: {b₁, a₂, idx0} = {idx1, b₂, idx1}
        subst ha1_1
        have ha1_mem : idx1 ∈ ({b₁, a₂, idx0} : Multiset (Fin n)) := by
          rw [hms]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha1_mem
        have ha2_eq : a₂ = idx1 := by
          rcases ha1_mem with h | h | h
          · exact (hba₁ h.symm).elim
          · exact h.symm
          · exact (h01 h.symm).elim
        rw [ha2_eq] at hms
        have h2 : ({b₁, idx0} : Multiset (Fin n)) = {b₂, idx1} := by
          have h1 : ({idx1, b₁, idx0} : Multiset (Fin n)) = {idx1, b₂, idx1} := by
            simpa [Multiset.cons_swap] using hms
          have h2 := congrArg (fun m => m.erase idx1) h1
          simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at h2
          exact h2
        rcases multiset_pair_eq h2 with ⟨_, h01'⟩ | ⟨hb1_eq, _⟩
        · exact (h01 h01').elim
        · exact (hba₁ hb1_eq).elim
      · -- Type II: a₁ ≠ idx0, a₁ ≠ idx1
        right
        have ha1_mem : a₁ ∈ ({b₁, a₂, idx0} : Multiset (Fin n)) := by
          rw [hms]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha1_mem
        have ha2_eq : a₂ = a₁ := by
          rcases ha1_mem with h | h | h
          · exact (hba₁ h.symm).elim
          · exact h.symm
          · exact (ha1_0 h).elim
        rw [ha2_eq] at hms
        have h2 : ({b₁, idx0} : Multiset (Fin n)) = {idx1, b₂} := by
          have h1 : ({a₁, b₁, idx0} : Multiset (Fin n)) = {a₁, idx1, b₂} := by
            calc ({a₁, b₁, idx0} : Multiset (Fin n)) = {b₁, a₁, idx0} := Multiset.cons_swap _ _ _
              _ = {idx1, b₂, a₁} := hms
              _ = {idx1, a₁, b₂} := by rw [Multiset.pair_comm b₂ a₁]
              _ = {a₁, idx1, b₂} := Multiset.cons_swap _ _ _
          have h2 := congrArg (fun m => m.erase a₁) h1
          simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at h2
          exact h2
        have hb1_eq : b₁ = idx1 := by
          rcases multiset_pair_eq h2 with ⟨h, _⟩ | ⟨_, h01'⟩
          · exact h
          · exact (h01 h01').elim
        subst hb1_eq
        refine ⟨a₁, ha1_0, ha1_1, ?_⟩
        cases e₁ <;> simp only [signUnit, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at heq₁
        · exact Or.inr heq₁
        · exact Or.inl heq₁
  -- Cannot mix Type I and Type II
  have hno_mix : ∀ k₁ k₂ : Fin n, k₁ ≠ idx0 → k₁ ≠ idx1 → k₂ ≠ idx0 → k₂ ≠ idx1 →
      ∀ a b : Fin n, a ≠ idx0 → a ≠ idx1 → b ≠ idx0 → b ≠ idx1 →
      (t' k₁ = s' a ∨ t' k₁ = -s' a) →
      (t' k₂ = s' idx1 * (s' b)⁻¹ ∨ t' k₂ = -(s' idx1 * (s' b)⁻¹)) → False := by
    intro k₁ k₂ _ _ _ _ a b ha0 ha1 hb0 hb1 hI hII
    have hk_ne : k₂ ≠ k₁ := by
      intro heq; subst heq
      -- If k₁ = k₂, then s' a = ± s' 1 * (s' b)⁻¹, i.e., s' a * s' b * s' 0 = ± s' 1 * s' 0 * s' 0
      have hpm : s' a * s' b * s' idx0 = s' idx1 * s' idx0 * s' idx0 ∨
          s' a * s' b * s' idx0 = -(s' idx1 * s' idx0 * s' idx0) := by
        rw [hs'0, mul_one, mul_one, mul_one]
        rcases hI with h1 | h1 <;> rcases hII with h2 | h2
        · left; rw [← h1, h2]; group
        · right
          have h3 : s' a = -(s' idx1 * (s' b)⁻¹) := h1.symm.trans h2
          calc s' a * s' b = -(s' idx1 * (s' b)⁻¹) * s' b := by rw [h3]
            _ = -s' idx1 := by rw [neg_mul]; congr 1; group
        · right
          have h3 : -s' a = s' idx1 * (s' b)⁻¹ := h1.symm.trans h2
          have h4 := congrArg Neg.neg h3; simp only [neg_neg] at h4
          calc s' a * s' b = -(s' idx1 * (s' b)⁻¹) * s' b := by rw [h4]
            _ = -s' idx1 := by rw [neg_mul]; congr 1; group
        · left
          have h3 : -s' a = -(s' idx1 * (s' b)⁻¹) := h1.symm.trans h2
          have h4 := neg_inj.mp h3
          rw [h4]; group
      have hne : ({a, b, idx0} : Multiset (Fin n)) ≠ {idx1, idx0, idx0} := by
        intro heq
        have ha_mem : a ∈ ({idx1, idx0, idx0} : Multiset (Fin n)) := by rw [← heq]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_mem
        rcases ha_mem with h | h | h
        · exact ha1 h
        · exact ha0 h
        · exact ha0 h
      rcases hpm with h | h
      · exact (hs'_G3b a b idx0 idx1 idx0 idx0 hne).1 h
      · exact (hs'_G3b a b idx0 idx1 idx0 idx0 hne).2 h
    -- k₂ ≠ k₁: t' k₂ * (t' k₁)⁻¹ ∈ SignedRatioSet s'
    have hrat_mem : t' k₂ * (t' k₁)⁻¹ ∈ SignedRatioSet s' := by
      rw [← hs'_R]
      exact ⟨⟨k₂, k₁, hk_ne, true⟩, by simp [signUnit]⟩
    rcases hrat_mem with ⟨⟨u, v, huv, eu⟩, hrat_eq⟩
    have hpm : s' idx1 * s' v * s' idx0 = s' u * s' a * s' b ∨
        s' idx1 * s' v * s' idx0 = -(s' u * s' a * s' b) := by
      have htk_rat : t' k₂ * (t' k₁)⁻¹ = s' idx1 * (s' a)⁻¹ * (s' b)⁻¹ ∨
          t' k₂ * (t' k₁)⁻¹ = -(s' idx1 * (s' a)⁻¹ * (s' b)⁻¹) := by
        rcases hI with h1 | h1 <;> rcases hII with h2 | h2
        · left; rw [h1, h2]; ac_rfl
        · right; rw [h1, h2, neg_mul]; congr 1; ac_rfl
        · right; rw [h1, h2, inv_neg, mul_neg]; congr 1; ac_rfl
        · left; rw [h1, h2, inv_neg, neg_mul_neg]; ac_rfl
      have hcomb :
          s' idx1 * (s' a)⁻¹ * (s' b)⁻¹ = s' u * (s' v)⁻¹ ∨
          s' idx1 * (s' a)⁻¹ * (s' b)⁻¹ = -(s' u * (s' v)⁻¹) := by
        cases eu <;> simp only [signUnit, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hrat_eq
        · rcases htk_rat with h | h
          · exact Or.inr (h.symm.trans hrat_eq)
          · exact Or.inl (neg_inj.mp (h.symm.trans hrat_eq))
        · rcases htk_rat with h | h
          · exact Or.inl (h.symm.trans hrat_eq)
          · exact Or.inr (neg_eq_iff_eq_neg.mp (h.symm.trans hrat_eq))
      rw [hs'0, mul_one]
      rcases hcomb with h | h
      · left
        have hmul := congrArg (fun x => x * s' a * s' b * s' v) h
        calc s' idx1 * s' v
            = s' idx1 * (s' a)⁻¹ * (s' b)⁻¹ * s' a * s' b * s' v := by
                have ha' : (s' a)⁻¹ * s' a = 1 := inv_mul_cancel _
                have hb' : (s' b)⁻¹ * s' b = 1 := inv_mul_cancel _
                calc s' idx1 * s' v
                    = s' idx1 * s' v * ((s' a)⁻¹ * s' a) * ((s' b)⁻¹ * s' b) := by rw [ha', hb', mul_one, mul_one]
                  _ = _ := by ac_rfl
          _ = s' u * (s' v)⁻¹ * s' a * s' b * s' v := hmul
          _ = s' u * s' a * s' b := by
                have hv' : (s' v)⁻¹ * s' v = 1 := inv_mul_cancel _
                calc s' u * (s' v)⁻¹ * s' a * s' b * s' v
                    = s' u * s' a * s' b * ((s' v)⁻¹ * s' v) := by ac_rfl
                  _ = s' u * s' a * s' b := by rw [hv', mul_one]
      · right
        have hmul := congrArg (fun x => x * s' a * s' b * s' v) h
        calc s' idx1 * s' v
            = s' idx1 * (s' a)⁻¹ * (s' b)⁻¹ * s' a * s' b * s' v := by
                have ha' : (s' a)⁻¹ * s' a = 1 := inv_mul_cancel _
                have hb' : (s' b)⁻¹ * s' b = 1 := inv_mul_cancel _
                calc s' idx1 * s' v
                    = s' idx1 * s' v * ((s' a)⁻¹ * s' a) * ((s' b)⁻¹ * s' b) := by rw [ha', hb', mul_one, mul_one]
                  _ = _ := by ac_rfl
          _ = -(s' u * (s' v)⁻¹) * s' a * s' b * s' v := hmul
          _ = -(s' u * s' a * s' b) := by
                rw [neg_mul, neg_mul, neg_mul]
                congr 1
                have hv' : (s' v)⁻¹ * s' v = 1 := inv_mul_cancel _
                calc s' u * (s' v)⁻¹ * s' a * s' b * s' v
                    = s' u * s' a * s' b * ((s' v)⁻¹ * s' v) := by ac_rfl
                  _ = s' u * s' a * s' b := by rw [hv', mul_one]
    -- Multisets {idx1, v, idx0} and {u, a, b} cannot match (count of elements ∉ {idx0, idx1})
    have hne_ms : ({idx1, v, idx0} : Multiset (Fin n)) ≠ {u, a, b} := by
      intro heq
      have hc := congrArg (fun m : Multiset (Fin n) => (m.filter fun x => x ≠ idx0 ∧ x ≠ idx1).card) heq
      have hl_le : (({idx1, v, idx0} : Multiset (Fin n)).filter fun x => x ≠ idx0 ∧ x ≠ idx1).card ≤ 1 := by
        simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
        split_ifs <;> simp_all
      have hr_ge : 2 ≤ (({u, a, b} : Multiset (Fin n)).filter fun x => x ≠ idx0 ∧ x ≠ idx1).card := by
        simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
        split_ifs with h1 h2 h3 <;> simp_all
      omega
    rcases hpm with h | h
    · exact (hs'_G3b idx1 v idx0 u a b hne_ms).1 h
    · exact (hs'_G3b idx1 v idx0 u a b hne_ms).2 h
  -- Since n ≥ 3, pick index 2 to determine whether all k ≥ 2 are Type I or all are Type II
  set idx2 : Fin n := ⟨2, by omega⟩
  have h20 : idx2 ≠ idx0 := by
    intro h; have := congrArg Fin.val h; simp [idx2, idx0, finZeroOfThreeLe] at this
  have h21 : idx2 ≠ idx1 := by
    intro h; have := congrArg Fin.val h; simp [idx2, idx1, finOneOfThreeLe] at this
  rcases hclass_k idx2 h20 h21 with ⟨b2, hb20, hb21, h2I⟩ | ⟨a2, ha20, ha21, h2II⟩
  · -- All k ≥ 2 are Type I → t' ~ s' → t ~ s
    left
    have hallI : ∀ k : Fin n, ∃ (b : Fin n) (e : Bool), t' k = signUnit e * s' b := by
      intro k
      by_cases hk0 : k = idx0
      · subst hk0; exact ⟨idx0, true, by simp [ht'0, hs'0, signUnit]⟩
      · by_cases hk1 : k = idx1
        · subst hk1; exact ⟨idx1, true, by simp [hs'1, signUnit]⟩
        · rcases hclass_k k hk0 hk1 with ⟨b, _, _, hI⟩ | ⟨a, ha0, ha1, hII⟩
          · rcases hI with h | h
            · exact ⟨b, true, by simp [signUnit, h]⟩
            · exact ⟨b, false, by simp [signUnit, h]⟩
          · exact (hno_mix idx2 k h20 h21 hk0 hk1 b2 a hb20 hb21 ha0 ha1 h2I hII).elim
    choose f ef hf using hallI
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hfeq
      by_contra hne
      have h1 := hf k₁
      have h2 := hf k₂
      rw [hfeq] at h1
      have hoff := ht'_off k₁ k₂ hne
      cases he1 : ef k₁ <;> cases he2 : ef k₂ <;>
        simp only [he1, he2, signUnit, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at h1 h2
      · exact hoff.1 (h1.trans h2.symm)
      · exact hoff.2 (h1.trans (congrArg Neg.neg h2.symm))
      · exact hoff.2 (by rw [h1, h2, neg_neg])
      · exact hoff.1 (h1.trans h2.symm)
    let σf : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have ht'_s' : Isometric s' t' := by
      refine ⟨σf⁻¹, fun j => ef (σf⁻¹ j), 1, fun j => ?_⟩
      have h := hf (σf⁻¹ j)
      have hfj : f (σf⁻¹ j) = j := σf.apply_symm_apply j
      rw [hfj] at h
      simpa [mul_one] using h
    exact (isometric_equivalence n q).trans ht_iso
      ((isometric_equivalence n q).trans ((isometric_equivalence n q).symm ht'_s')
        ((isometric_equivalence n q).symm hs_iso))
  · -- All k ≥ 2 are Type II → t' ~ (s')⁻¹ → t ~ s⁻¹
    right
    have hallII : ∀ k : Fin n, ∃ (a : Fin n) (e : Bool), t' k = signUnit e * s' idx1 * (s' a)⁻¹ := by
      intro k
      by_cases hk0 : k = idx0
      · subst hk0; exact ⟨idx1, true, by simp [ht'0, signUnit]⟩
      · by_cases hk1 : k = idx1
        · subst hk1; exact ⟨idx0, true, by simp [hs'0, hs'1, signUnit]⟩
        · rcases hclass_k k hk0 hk1 with ⟨b, hb0, hb1, hI⟩ | ⟨a, _, _, hII⟩
          · exact (hno_mix k idx2 hk0 hk1 h20 h21 b a2 hb0 hb1 ha20 ha21 hI h2II).elim
          · rcases hII with h | h
            · exact ⟨a, true, by simp [signUnit, h]⟩
            · exact ⟨a, false, by simp [signUnit, h, neg_mul]⟩
    choose f ef hf using hallII
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hfeq
      by_contra hne
      have h1 := hf k₁
      have h2 := hf k₂
      rw [hfeq] at h1
      have hoff := ht'_off k₁ k₂ hne
      cases he1 : ef k₁ <;> cases he2 : ef k₂ <;>
        simp only [he1, he2, signUnit, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at h1 h2
      · exact hoff.1 (h1.trans h2.symm)
      · exact hoff.2 (h1.trans (congrArg Neg.neg h2.symm))
      · exact hoff.2 (by rw [h1, h2, neg_neg])
      · exact hoff.1 (h1.trans h2.symm)
    let σf : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have ht'_sinv : Isometric (fun j => (s' j)⁻¹) t' := by
      refine ⟨σf⁻¹, fun j => ef (σf⁻¹ j), s' idx1, fun j => ?_⟩
      have h := hf (σf⁻¹ j)
      have hfj : f (σf⁻¹ j) = j := σf.apply_symm_apply j
      rw [hfj] at h
      exact h
    exact (isometric_equivalence n q).trans ht_iso
      ((isometric_equivalence n q).trans ((isometric_equivalence n q).symm ht'_sinv)
        ((isometric_equivalence n q).symm (isometric_inv hs_iso)))

/-! ### Top-level Assembly of Theorem 5.1 (Hypothesis-Parametrized) -/

theorem thm_5_1_reconstruction_of (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (_hκ : 0 < κ)
    (h_inv : ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ s t : Omega n q, Isospectral s t → OffDiagonal s → OffDiagonal t)
    (h_iso_spec : ∀ q : ℕ, 1 ≤ q → ∀ s t : Omega n q, Isometric s t → Isospectral s t)
    (h_band : ∃ q₀ : ℕ, 3 ≤ q₀ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₀ ≤ q → ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
      ∀ t : Omega n q, OffDiagonal t → Isospectral s t →
      ∀ t₀ : IndexTriple n, ∃ t' : IndexTriple n, ∃ u : ℤ,
        1 ≤ |u| ∧ (|u| : ℝ) < spikeBound n q α κ ∧
        (crtMultiplier q (s t₀.i * (s t₀.j)⁻¹) t₀.σ : ZMod q) *
          (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ) = (u : ZMod q) ∧
        (pairGcd q s t₀ : ZMod q) *
          (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ) =
          (u : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ))
    (h_kill : ∃ q₁ : ℕ, 3 ≤ q₁ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₁ ≤ q → ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
        ¬ Isospectral s (fun j => (s j)⁻¹))
    (h_small : ∃ q₃ : ℕ, 3 ≤ q₃ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₃ ≤ q → 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ)) :
    ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      (∀ q : ℕ, q₂ ≤ q → 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ)) ∧
      ∀ q : ℕ, q₂ ≤ q → ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
        IsSpectrallyUnique s := by
  obtain ⟨q₀, hq₀, hband⟩ := h_band
  obtain ⟨q₁, hq₁, hkill⟩ := h_kill
  obtain ⟨q₃, hq₃, hsm⟩ := h_small
  refine ⟨max (max q₀ q₁) q₃, le_trans hq₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro α hα hsum
  refine ⟨fun q hq => hsm α hα hsum q (le_trans (le_max_right _ _) hq), ?_⟩
  intro q hq s hs t hiso
  have hq0 : q₀ ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hq1 : q₁ ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hq3 : q₃ ≤ q := le_trans (le_max_right _ _) hq
  have hq3' : 3 ≤ q := le_trans hq₀ hq0
  have : NeZero q := ⟨by omega⟩
  have ht_off : OffDiagonal t := h_inv q hq3' s t hiso hs.1
  have hmatch := hband α hα hsum q hq0 s hs t ht_off hiso
  choose ψ u hu1 hu2 hunit hgcd using hmatch
  have hR := thm_5_1_step2_ratio_eq_proved n q α κ hn hq3' (hsm α hα hsum q hq3) s t hs ψ u
    (fun t₀ => ⟨hu1 t₀, hu2 t₀⟩) hunit hgcd
  have hcls := thm_5_1_step3_classif_proved n q hn s t hs.2.2.2.2.1 ht_off hR
  rcases hcls with hts | htsinv
  · exact (isometric_equivalence n q).symm hts
  · exfalso
    have hiso_inv : Isospectral s (fun j => (s j)⁻¹) := by
      have h1 := h_iso_spec q (by omega) t (fun j => (s j)⁻¹) htsinv
      intro z hz
      exact (hiso z hz).trans (h1 z hz)
    exact hkill α hα hsum q hq1 s hs hiso_inv

end LauretLinowitz.Proofs
