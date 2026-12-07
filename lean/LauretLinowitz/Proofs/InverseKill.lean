module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.Genericity
public import LauretLinowitz.Proofs.CRTLift
public import LauretLinowitz.Proofs.FejerAndPrimes
public import LauretLinowitz.Proofs.BandLadder
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Units

@[expose] public section

/-!
# Theorem 4.4: Cofactor Elimination of the Coordinatewise Inverse `s⁻¹`

Proves `thm_4_4_inverse_kill_of`: for every `n ≥ 3` and `κ > 0`, there exists
`q₁ = q₁(n, κ)` uniform in `α > 0` with `α + 2κ < 1/5` such that for all `q ≥ q₁`
and `s ∈ 𝒢_n(q; α, κ)`, the lens spaces `L(q; s)` and `L(q; s⁻¹)` are not isospectral.

Uses our elementary telescoping bound `φ(q) / q ≥ 10^n / log q` (avoiding Rosser--Schoenfeld)
together with the Fejér non-resonance bound (Lemma 4.2), Möbius inversion, and `(G3c)`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz
open scoped Real

/-! ### 1. Formal Exponential Expansion of the Cofactor Polynomial `H(k)` -/

private instance : Fintype FactorChoice where
  elems := {FactorChoice.posTheta, FactorChoice.negTheta, FactorChoice.posAlpha, FactorChoice.negAlpha}
  complete := fun x => by cases x <;> simp

private lemma card_factorChoice : Fintype.card FactorChoice = 4 := by
  decide

private noncomputable def choiceCoeff : FactorChoice → ℂ
  | FactorChoice.posTheta => (1 / 2 : ℂ)
  | FactorChoice.negTheta => (1 / 2 : ℂ)
  | FactorChoice.posAlpha => -(1 / 2 : ℂ)
  | FactorChoice.negAlpha => -(1 / 2 : ℂ)

private lemma norm_choiceCoeff (c : FactorChoice) : ‖choiceCoeff c‖ = 1 / 2 := by
  cases c <;> simp [choiceCoeff]

private lemma cos_sub_cos_eq_sum_choice (k : ℕ) (θ₀ α : ℝ) :
    ((Real.cos (2 * Real.pi * (k : ℝ) * θ₀) - Real.cos (2 * Real.pi * (k : ℝ) * α) : ℝ) : ℂ) =
      ∑ c : FactorChoice, choiceCoeff c *
        eExp ((k : ℝ) * match c with
          | FactorChoice.posTheta => θ₀
          | FactorChoice.negTheta => -θ₀
          | FactorChoice.posAlpha => α
          | FactorChoice.negAlpha => -α) := by
  have hcos : ∀ x : ℝ, ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) = (1 / 2 : ℂ) * (eExp x + eExp (-x)) := by
    intro x
    unfold eExp
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-x : ℝ) : ℂ) = (-((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  have hsum : (∑ c : FactorChoice, choiceCoeff c *
      eExp ((k : ℝ) * match c with
        | FactorChoice.posTheta => θ₀
        | FactorChoice.negTheta => -θ₀
        | FactorChoice.posAlpha => α
        | FactorChoice.negAlpha => -α)) =
      (1 / 2 : ℂ) * eExp ((k : ℝ) * θ₀) + (1 / 2 : ℂ) * eExp ((k : ℝ) * (-θ₀)) +
      (-(1 / 2 : ℂ)) * eExp ((k : ℝ) * α) + (-(1 / 2 : ℂ)) * eExp ((k : ℝ) * (-α)) := by
    change ∑ c ∈ ({FactorChoice.posTheta, FactorChoice.negTheta, FactorChoice.posAlpha, FactorChoice.negAlpha} : Finset FactorChoice), _ = _
    simp [choiceCoeff, add_assoc]
  rw [hsum, Complex.ofReal_sub,
    show 2 * Real.pi * (k : ℝ) * θ₀ = 2 * Real.pi * ((k : ℝ) * θ₀) by ring,
    show 2 * Real.pi * (k : ℝ) * α = 2 * Real.pi * ((k : ℝ) * α) by ring,
    hcos ((k : ℝ) * θ₀), hcos ((k : ℝ) * α), mul_neg, mul_neg]
  ring

private noncomputable def termCoeff (n : ℕ) (τ : CofactorTerm n) : ℂ :=
  (if τ.1 then (1 : ℂ) else -1) * ∏ i : {i : Fin n // 2 ≤ i.val}, choiceCoeff (τ.2 i)

private lemma card_ge_two_fin (n : ℕ) (_hn : 3 ≤ n) :
    Fintype.card {i : Fin n // 2 ≤ i.val} = n - 2 := by
  have hcard : Fintype.card {i : Fin n // 2 ≤ i.val} =
      (Finset.univ.filter fun i : Fin n => 2 ≤ i.val).card := Fintype.card_subtype _
  rw [hcard]
  have hbij : (Finset.univ.filter fun i : Fin n => 2 ≤ i.val).card = (Finset.Ico 2 n).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
      exact ⟨hi, i.isLt⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma norm_termCoeff (n : ℕ) (hn : 3 ≤ n) (τ : CofactorTerm n) :
    ‖termCoeff n τ‖ = (1 / 2 : ℝ) ^ (n - 2) := by
  unfold termCoeff
  rw [norm_mul, norm_prod]
  have h1 : ‖(if τ.1 then (1 : ℂ) else -1)‖ = 1 := by
    cases τ.1 <;> simp
  rw [h1, one_mul]
  have hprod : (∏ i : {i : Fin n // 2 ≤ i.val}, ‖choiceCoeff (τ.2 i)‖) =
      ∏ _i : {i : Fin n // 2 ≤ i.val}, (1 / 2 : ℝ) :=
    Finset.prod_congr rfl fun i _ => norm_choiceCoeff (τ.2 i)
  rw [hprod, Finset.prod_const, Finset.card_univ, card_ge_two_fin n hn]

private lemma card_cofactorTerm (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (CofactorTerm n) = 2 * 4 ^ (n - 2) := by
  dsimp only [CofactorTerm]
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi]
  simp only [card_factorChoice, Finset.prod_const, Finset.card_univ, card_ge_two_fin n hn]

private noncomputable def cofactorPoly {n : ℕ} (q : ℕ) (s : Omega n q) (hn : 3 ≤ n) (k : ℕ) : ℝ :=
  let i₀ := finZeroOfThreeLe hn
  let i₁ := finOneOfThreeLe hn
  let m₀ := crtMultiplier q (s i₁ * (s i₀)⁻¹) true
  let θ₀ : ℝ := (((m₀ : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
  (∏ i : {i : Fin n // 2 ≤ i.val},
    (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
     Real.cos (2 * Real.pi * (k : ℝ) *
       (((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ))))) -
  (∏ i : {i : Fin n // 2 ≤ i.val},
    (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
     Real.cos (2 * Real.pi * (k : ℝ) *
       (((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))))

private lemma prod_eExp_eq {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    (∏ j ∈ S, eExp (g j)) = eExp (∑ j ∈ S, g j) := by
  classical
  induction S using Finset.induction with
  | empty => simp [eExp_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, eExp_add]

private lemma cofactorPoly_eq_sum {n : ℕ} (q : ℕ) (s : Omega n q) (hn : 3 ≤ n) (k : ℕ) :
    (cofactorPoly q s hn k : ℂ) =
      ∑ τ : CofactorTerm n, termCoeff n τ * eExp ((k : ℝ) * cofactorFreq q s hn τ) := by
  set i₀ := finZeroOfThreeLe hn
  set i₁ := finOneOfThreeLe hn
  set m₀ := crtMultiplier q (s i₁ * (s i₀)⁻¹) true
  set θ₀ : ℝ := (((m₀ : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
  have hexp_branch : ∀ (b : Bool),
      ((∏ i : {i : Fin n // 2 ≤ i.val},
        (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
         Real.cos (2 * Real.pi * (k : ℝ) *
           (if b then
             ((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
           else
             ((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))) : ℝ) : ℂ) =
      ∑ f : {i : Fin n // 2 ≤ i.val} → FactorChoice,
        (∏ i : {i : Fin n // 2 ≤ i.val}, choiceCoeff (f i)) *
          eExp ((k : ℝ) * cofactorFreq q s hn (b, f)) := by
    intro b
    rw [Complex.ofReal_prod]
    have hfactor : ∀ i : {i : Fin n // 2 ≤ i.val},
        ((Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
          Real.cos (2 * Real.pi * (k : ℝ) *
            (if b then
              ((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
            else
              ((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ))) : ℝ) : ℂ) =
        ∑ c : FactorChoice, choiceCoeff c *
          eExp ((k : ℝ) * match c with
            | FactorChoice.posTheta => θ₀
            | FactorChoice.negTheta => -θ₀
            | FactorChoice.posAlpha =>
              if b then
                ((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
              else
                ((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
            | FactorChoice.negAlpha =>
              -(if b then
                ((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
              else
                ((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ))) := fun i =>
      cos_sub_cos_eq_sum_choice k θ₀ _
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [prod_eExp_eq Finset.univ, ← Finset.mul_sum]
    rfl
  have hsum_bool :
      (∑ τ : CofactorTerm n, termCoeff n τ * eExp ((k : ℝ) * cofactorFreq q s hn τ)) =
      (∑ f : {i : Fin n // 2 ≤ i.val} → FactorChoice,
        (∏ i : {i : Fin n // 2 ≤ i.val}, choiceCoeff (f i)) * eExp ((k : ℝ) * cofactorFreq q s hn (true, f))) -
      (∑ f : {i : Fin n // 2 ≤ i.val} → FactorChoice,
        (∏ i : {i : Fin n // 2 ≤ i.val}, choiceCoeff (f i)) * eExp ((k : ℝ) * cofactorFreq q s hn (false, f))) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [termCoeff, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [hsum_bool, ← hexp_branch true, ← hexp_branch false]
  dsimp only [cofactorPoly, i₀, i₁, m₀, θ₀]
  simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_sub]

private lemma abs_cofactorPoly_le {n : ℕ} (q : ℕ) (s : Omega n q) (hn : 3 ≤ n) (k : ℕ) :
    |cofactorPoly q s hn k| ≤ (2 : ℝ) ^ (n - 1) := by
  set i₀ := finZeroOfThreeLe hn
  set i₁ := finOneOfThreeLe hn
  set m₀ := crtMultiplier q (s i₁ * (s i₀)⁻¹) true
  set θ₀ : ℝ := (((m₀ : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
  have hprod_le : ∀ (f : {i : Fin n // 2 ≤ i.val} → ℝ),
      |∏ i : {i : Fin n // 2 ≤ i.val},
        (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
         Real.cos (2 * Real.pi * (k : ℝ) * f i))| ≤ (2 : ℝ) ^ (n - 2) := by
    intro f
    rw [Finset.abs_prod]
    have hle : (∏ i : {i : Fin n // 2 ≤ i.val},
        |Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
         Real.cos (2 * Real.pi * (k : ℝ) * f i)|) ≤
        ∏ _i : {i : Fin n // 2 ≤ i.val}, (2 : ℝ) := by
      apply real_prod_le_prod (fun _ _ => abs_nonneg _)
      intro i _
      calc |Real.cos _ - Real.cos _|
          ≤ |Real.cos _| + |Real.cos _| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    refine hle.trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, card_ge_two_fin n hn]
  have h1 := hprod_le (fun i => ((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ))
  have h2 := hprod_le (fun i => ((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ))
  have hpow : (2 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 1) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, pow_succ]
    ring
  change |(∏ i : {i : Fin n // 2 ≤ i.val},
      (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
       Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ))))) -
    (∏ i : {i : Fin n // 2 ≤ i.val},
      (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
       Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))))| ≤
    (2 : ℝ) ^ (n - 1)
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq hpow)

/-! ### 2. Möbius Exponential Sum Cancellation Bound -/

private lemma norm_sum_coprime_eExp_le (L q : ℕ) (hq : 1 ≤ q) (E Δ : ℝ) (hE : 1 ≤ E)
    (hsep : ∀ e : ℕ, e ∣ q → 1 ≤ e → (e : ℝ) ≤ E →
      (q : ℝ) ^ (-(3 / 4 : ℝ)) ≤ distToInt ((e : ℝ) * Δ)) :
    ‖∑ k ∈ (Finset.Icc 1 L).filter (fun k => Nat.Coprime k q), eExp ((k : ℝ) * Δ)‖ ≤
      (q.divisors.card : ℝ) * ((1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / E) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hmob_eq :
      (∑ k ∈ (Finset.Icc 1 L).filter (fun k => Nat.Coprime k q), eExp ((k : ℝ) * Δ)) =
      ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ m ∈ Finset.Icc 1 (L / e), eExp ((m : ℝ) * ((e : ℝ) * Δ)) := by
    have h1 : (∑ k ∈ (Finset.Icc 1 L).filter (fun k => Nat.Coprime k q), eExp ((k : ℝ) * Δ)) =
        ∑ k ∈ Finset.Icc 1 L, ((if Nat.Coprime k q then (1 : ℤ) else 0 : ℤ) : ℂ) * eExp ((k : ℝ) * Δ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    rw [h1]
    have h2 : ∀ k ∈ Finset.Icc 1 L,
        ((if Nat.Coprime k q then (1 : ℤ) else 0 : ℤ) : ℂ) * eExp ((k : ℝ) * Δ) =
        ∑ e ∈ q.divisors, (if e ∣ k then (ArithmeticFunction.moebius e : ℂ) * eExp ((k : ℝ) * Δ) else 0) := by
      intro k _
      have hmc := congrArg (Int.cast (R := ℂ)) (coprime_indicator_mobius k q hq)
      rw [hmc, Int.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun k => k / e) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨⟨hk1, hkL⟩, ⟨m, rfl⟩⟩ := hk
      rw [Nat.mul_div_cancel_left _ he_pos]
      exact ⟨by nlinarith, (Nat.le_div_iff_mul_le he_pos).mpr (by linarith)⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨e * m, ?_, Nat.mul_div_cancel_left m he_pos⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le he_pos).mp hm.2⟩, dvd_mul_right e m⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      congr 1
      have hmul : ((k / e : ℕ) : ℝ) * (e : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hk.2
      calc (k : ℝ) * Δ = (((k / e : ℕ) : ℝ) * (e : ℝ)) * Δ := by rw [hmul]
        _ = ((k / e : ℕ) : ℝ) * ((e : ℝ) * Δ) := by ring
  rw [hmob_eq]
  calc ‖∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℂ) *
          ∑ m ∈ Finset.Icc 1 (L / e), eExp ((m : ℝ) * ((e : ℝ) * Δ))‖
      ≤ ∑ e ∈ q.divisors, ‖(ArithmeticFunction.moebius e : ℂ) *
          ∑ m ∈ Finset.Icc 1 (L / e), eExp ((m : ℝ) * ((e : ℝ) * Δ))‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ q.divisors, ((1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / E) := by
        apply Finset.sum_le_sum
        intro e he
        rw [norm_mul]
        have hmu : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree e
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
        have hsum_le : ‖∑ m ∈ Finset.Icc 1 (L / e), eExp ((m : ℝ) * ((e : ℝ) * Δ))‖ ≤
            (1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / E := by
          by_cases heE : (e : ℝ) ≤ E
          · have hsep_e := hsep e (Nat.dvd_of_mem_divisors he) (Nat.pos_of_mem_divisors he) heE
            have hd_pos : 0 < distToInt ((e : ℝ) * Δ) := lt_of_lt_of_le (by positivity) hsep_e
            have hinv := norm_sum_eExp_Icc_le_inv (L / e) ((e : ℝ) * Δ) (ne_of_gt hd_pos)
            have hbound : 1 / (2 * distToInt ((e : ℝ) * Δ)) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by
              have h1 : 1 / (2 * distToInt ((e : ℝ) * Δ)) ≤ 1 / (2 * (q : ℝ) ^ (-(3 / 4 : ℝ))) :=
                one_div_le_one_div_of_le (by positivity) (by linarith)
              have h2 : 1 / (2 * (q : ℝ) ^ (-(3 / 4 : ℝ))) = (1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by
                rw [Real.rpow_neg (le_of_lt hqpos)]
                field_simp
              linarith
            have hLE_nonneg : 0 ≤ (L : ℝ) / E := by positivity
            linarith
          · push Not at heE
            have htriv := norm_sum_eExp_Icc_le (L / e) ((e : ℝ) * Δ)
            have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
            have hdiv1 : ((L / e : ℕ) : ℝ) ≤ (L : ℝ) / (e : ℝ) := by
              rw [le_div_iff₀ he_pos]
              exact_mod_cast Nat.div_mul_le_self L e
            have hdiv2 : (L : ℝ) / (e : ℝ) ≤ (L : ℝ) / E :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by linarith) (le_of_lt heE)
            have hq_nonneg : 0 ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by positivity
            linarith
        calc ‖(ArithmeticFunction.moebius e : ℂ)‖ *
              ‖∑ m ∈ Finset.Icc 1 (L / e), eExp ((m : ℝ) * ((e : ℝ) * Δ))‖
            ≤ 1 * ((1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / E) :=
              mul_le_mul hmu hsum_le (norm_nonneg _) zero_le_one
          _ = (1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / E := one_mul _
    _ = (q.divisors.card : ℝ) * ((1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / E) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 3. Pointwise Smallness of `|H(k)|` on Good Coprime Multipliers -/

private lemma cofactorPoly_good_bound {n q : ℕ} (hn : 3 ≤ n) (hq3 : 3 ≤ q)
    (α κ : ℝ) (hα : 0 < α) (hκ : 0 < κ) (hsum : α + 2 * κ < 1 / 5)
    (s : Omega n q) (hs_off : OffDiagonal s) (hG1 : CondG1 q α s)
    (hiso : Isospectral s (fun j => (s j)⁻¹))
    (h_phi_eq : ∀ s' t' : Omega n q, OffDiagonal s' → Isospectral s' t' →
      ∀ m : (ZMod q)ˣ, Phi q s' m = Phi q t' m)
    (h_mod_id : ∀ t' : Omega n q, ∀ b : Fin n, ∀ m k : (ZMod q)ˣ,
      |Phi_term q t' b (k * m)| =
        ((2 : ℝ) ^ (n - 1))⁻¹ *
          ∏ a ∈ Finset.univ.erase b,
            (|Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
              ((((m : ZMod q) * (((t' a * (t' b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
             |Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
              ((((m : ZMod q) * (((t' a * (t' b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹)
    (M : ℕ) (hM_pos : 0 < (M : ℝ)) (hq1k : (q : ℝ) ^ (1 - κ) ≤ (q : ℝ) / 4)
    (k : ℕ) (hk1 : 1 ≤ k) (hk_le : (k : ℝ) ≤ (q : ℝ) ^ (1 - α - κ)) (hk_lt_q : k < q)
    (hk_cop : Nat.Coprime k q)
    (hk_good_s : ∀ t₁ : IndexTriple n,
      t₁ ≠ ⟨finOneOfThreeLe hn, finZeroOfThreeLe hn,
        (by intro h; have := congrArg Fin.val h; simp [finZeroOfThreeLe, finOneOfThreeLe] at this), true⟩ →
      1 / (2 * (M : ℝ)) < distToInt ((k : ℝ) * angleOf q s
        ⟨finOneOfThreeLe hn, finZeroOfThreeLe hn,
          (by intro h; have := congrArg Fin.val h; simp [finZeroOfThreeLe, finOneOfThreeLe] at this), true⟩ t₁)) :
    |cofactorPoly q s hn k| ≤
      2 * Real.pi * (q : ℝ) ^ (-κ) * (2 : ℝ) ^ (2 * n - 4) *
        ((2 * ((n - 1 : ℕ) : ℝ)) * ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1))) := by
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  set i₀ : Fin n := finZeroOfThreeLe hn
  set i₁ : Fin n := finOneOfThreeLe hn
  have h10_ne : i₁ ≠ i₀ := by
    intro h; have := congrArg Fin.val h; simp [i₀, i₁, finZeroOfThreeLe, finOneOfThreeLe] at this
  set t₀ : IndexTriple n := ⟨i₁, i₀, h10_ne, true⟩
  set m₀ : (ZMod q)ˣ := crtMultiplier q (s i₁ * (s i₀)⁻¹) true
  set d : ℕ := pairGcd q s t₀
  let kU : (ZMod q)ˣ := ZMod.unitOfCoprime k hk_cop
  have hkU_val : ((kU : (ZMod q)ˣ) : ZMod q).val = k := by
    change (k : ZMod q).val = k
    exact ZMod.val_natCast_of_lt hk_lt_q
  -- Non-spiking summands of s (j ≠ i₀) and s⁻¹ (b ≠ i₁)
  have hs_nonspike : ∀ j : Fin n, j ≠ i₀ →
      |Phi_term q s j (kU * m₀)| ≤ (M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1) := by
    intro j hj
    rw [h_mod_id s j m₀ kU, hkU_val, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hprod : ∏ a ∈ Finset.univ.erase j,
        (|Real.sin (Real.pi * ((k : ℝ) *
            ((((m₀ : ZMod q) * (((s a * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
         |Real.sin (Real.pi * ((k : ℝ) *
            ((((m₀ : ZMod q) * (((s a * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ ≤
        ∏ _a ∈ Finset.univ.erase j, (M : ℝ) ^ 2 := by
      apply real_prod_le_prod (fun _ _ => by positivity)
      intro a ha
      have haj : a ≠ j := Finset.ne_of_mem_erase ha
      have hne1 : (⟨a, j, haj, true⟩ : IndexTriple n) ≠ t₀ := fun h => hj (congrArg IndexTriple.j h)
      have hne2 : (⟨a, j, haj, false⟩ : IndexTriple n) ≠ t₀ := fun h => hj (congrArg IndexTriple.j h)
      have h1 : 1 / (M : ℝ) < |Real.sin (Real.pi * ((k : ℝ) * angleOf q s t₀ ⟨a, j, haj, true⟩))| := by
        have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) * angleOf q s t₀ ⟨a, j, haj, true⟩)
        have hg := hk_good_s ⟨a, j, haj, true⟩ hne1
        have h2 : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp
        linarith [hsin, hg, h2]
      have h2 : 1 / (M : ℝ) < |Real.sin (Real.pi * ((k : ℝ) * angleOf q s t₀ ⟨a, j, haj, false⟩))| := by
        have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) * angleOf q s t₀ ⟨a, j, haj, false⟩)
        have hg := hk_good_s ⟨a, j, haj, false⟩ hne2
        have h2' : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp
        linarith [hsin, hg, h2']
      have heq1 : angleOf q s t₀ ⟨a, j, haj, true⟩ =
          ((((m₀ : ZMod q) * (((s a * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) := rfl
      have heq2 : angleOf q s t₀ ⟨a, j, haj, false⟩ =
          ((((m₀ : ZMod q) * (((s a * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
        dsimp only [angleOf, t₀, m₀]
        rw [show signZMod false = -1 from rfl, sub_neg_eq_add]
      rw [← heq1, ← heq2]
      have hprod_ge := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      have hinv := inv_anti₀ (by positivity) (le_of_lt hprod_ge)
      have hsimp : ((1 / (M : ℝ)) * (1 / (M : ℝ)))⁻¹ = (M : ℝ) ^ 2 := by field_simp
      exact hinv.trans_eq hsimp
    refine hprod.trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
    congr 1; omega
  have hsinv_nonspike : ∀ b : Fin n, b ≠ i₁ →
      |Phi_term q (fun j => (s j)⁻¹) b (kU * m₀)| ≤ (M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1) := by
    intro b hb
    rw [h_mod_id (fun j => (s j)⁻¹) b m₀ kU, hkU_val, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hprod : ∏ a ∈ Finset.univ.erase b,
        (|Real.sin (Real.pi * ((k : ℝ) *
            ((((m₀ : ZMod q) * ((((s a)⁻¹ * ((s b)⁻¹)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
         |Real.sin (Real.pi * ((k : ℝ) *
            ((((m₀ : ZMod q) * ((((s a)⁻¹ * ((s b)⁻¹)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ ≤
        ∏ _a ∈ Finset.univ.erase b, (M : ℝ) ^ 2 := by
      apply real_prod_le_prod (fun _ _ => by positivity)
      intro a ha
      have hba : b ≠ a := (Finset.ne_of_mem_erase ha).symm
      have hne1 : (⟨b, a, hba, true⟩ : IndexTriple n) ≠ t₀ := fun h => hb (congrArg IndexTriple.i h)
      have hne2 : (⟨b, a, hba, false⟩ : IndexTriple n) ≠ t₀ := fun h => hb (congrArg IndexTriple.i h)
      have hrat_eq : (s a)⁻¹ * ((s b)⁻¹)⁻¹ = s b * (s a)⁻¹ := by rw [inv_inv, mul_comm]
      rw [hrat_eq]
      have h1 : 1 / (M : ℝ) < |Real.sin (Real.pi * ((k : ℝ) * angleOf q s t₀ ⟨b, a, hba, true⟩))| := by
        have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) * angleOf q s t₀ ⟨b, a, hba, true⟩)
        have hg := hk_good_s ⟨b, a, hba, true⟩ hne1
        have h2 : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp
        linarith [hsin, hg, h2]
      have h2 : 1 / (M : ℝ) < |Real.sin (Real.pi * ((k : ℝ) * angleOf q s t₀ ⟨b, a, hba, false⟩))| := by
        have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) * angleOf q s t₀ ⟨b, a, hba, false⟩)
        have hg := hk_good_s ⟨b, a, hba, false⟩ hne2
        have h2' : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp
        linarith [hsin, hg, h2']
      have heq1 : angleOf q s t₀ ⟨b, a, hba, true⟩ =
          ((((m₀ : ZMod q) * (((s b * (s a)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) := rfl
      have heq2 : angleOf q s t₀ ⟨b, a, hba, false⟩ =
          ((((m₀ : ZMod q) * (((s b * (s a)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
        dsimp only [angleOf, t₀, m₀]
        rw [show signZMod false = -1 from rfl, sub_neg_eq_add]
      rw [← heq1, ← heq2]
      have hprod_ge := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      have hinv := inv_anti₀ (by positivity) (le_of_lt hprod_ge)
      have hsimp : ((1 / (M : ℝ)) * (1 / (M : ℝ)))⁻¹ = (M : ℝ) ^ 2 := by field_simp
      exact hinv.trans_eq hsimp
    refine hprod.trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
    congr 1; omega
  have hcos_km : ∀ x : (ZMod q)ˣ,
      Real.cos (2 * Real.pi * (((kU * m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * (k : ℝ) * ((((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ))) := by
    intro x
    set y : ZMod q := ((m₀ * x : (ZMod q)ˣ) : ZMod q)
    have hmod : (((kU * m₀ * x : (ZMod q)ˣ) : ZMod q).val : ZMod q) = ((k * y.val : ℕ) : ZMod q) := by
      rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val]
      simp [y, kU, mul_assoc]
    have hmodeq : ((kU * m₀ * x : (ZMod q)ˣ) : ZMod q).val ≡ k * y.val [MOD q] :=
      (ZMod.natCast_eq_natCast_iff _ _ q).mp hmod
    obtain ⟨c, hc⟩ : ∃ c : ℤ,
        (((kU * m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℤ) - ((k * y.val : ℕ) : ℤ) = c * (q : ℤ) := by
      have hsub := Int.ModEq.sub_left (c := ((k * y.val : ℕ) : ℤ))
        (Int.natCast_modEq_iff.mpr hmodeq)
      rw [sub_self] at hsub
      obtain ⟨c, hc⟩ := Int.modEq_zero_iff_dvd.mp hsub
      exact ⟨-c, by linarith⟩
    have hcr : (((kU * m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ) =
        (k : ℝ) * ((y.val : ℝ) / (q : ℝ)) + (c : ℝ) := by
      have hcr0 : (((kU * m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℝ) - (k : ℝ) * (y.val : ℝ) =
          (c : ℝ) * (q : ℝ) := by exact_mod_cast hc
      field_simp [ne_of_gt hqpos]
      linarith
    have harg : 2 * Real.pi * (((kU * m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ) =
        2 * Real.pi * (k : ℝ) * ((y.val : ℝ) / (q : ℝ)) + (c : ℝ) * (2 * Real.pi) := by
      rw [mul_div_assoc, hcr]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  set θ₀ : ℝ := (((m₀ : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
  set D_spike : ℝ :=
    Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
    Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))
  set Ps : ℝ := ∏ i : {i : Fin n // 2 ≤ i.val},
    (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
     Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ))))
  set Psinv : ℝ := ∏ i : {i : Fin n // 2 ≤ i.val},
    (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
     Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ))))
  have hH_eq : cofactorPoly q s hn k = Ps - Psinv := rfl
  have hcos_km_one : Real.cos (2 * Real.pi * (((kU * m₀ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * (k : ℝ) * θ₀) := by
    simpa [θ₀] using hcos_km 1
  have hT_s0 : Phi_term q s i₀ (kU * m₀) = (D_spike * Ps)⁻¹ := by
    unfold Phi_term
    have hmem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨h10_ne, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem, mul_inv]
    congr 1
    · congr 1
      rw [hcos_km_one, mul_assoc (kU * m₀), hcos_km (s i₁ * (s i₀)⁻¹)]
      simp only [D_spike, mul_assoc]
    · rw [← Finset.prod_inv_distrib]
      refine Finset.prod_bij (fun i hi => ⟨i, by
          have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have hne0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have h0 : i.val ≠ 0 := fun hv => hne0 (Fin.ext hv)
          have h1 : i.val ≠ 1 := fun hv => hne1 (Fin.ext hv)
          omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ heq; exact congrArg Subtype.val heq
      · intro ⟨j, hj⟩ _
        refine ⟨j, ?_, rfl⟩
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun h => by have := congrArg Fin.val h; simp [i₁, finOneOfThreeLe] at this; omega,
                fun h => by have := congrArg Fin.val h; simp [i₀, finZeroOfThreeLe] at this; omega,
                Finset.mem_univ _⟩
      · intro i _
        congr 1
        rw [hcos_km_one, mul_assoc (kU * m₀), hcos_km (s i * (s i₀)⁻¹)]
        simp only [mul_assoc]
  have hT_sinv1 : Phi_term q (fun j => (s j)⁻¹) i₁ (kU * m₀) = (D_spike * Psinv)⁻¹ := by
    unfold Phi_term
    have hmem : i₀ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h10_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem, mul_inv]
    congr 1
    · congr 1
      have hrat : (s i₀)⁻¹ * ((s i₁)⁻¹)⁻¹ = s i₁ * (s i₀)⁻¹ := by rw [inv_inv, mul_comm]
      rw [hcos_km_one, mul_assoc (kU * m₀), hrat, hcos_km (s i₁ * (s i₀)⁻¹)]
      simp only [D_spike, mul_assoc]
    · rw [← Finset.prod_inv_distrib]
      refine Finset.prod_bij (fun i hi => ⟨i, by
          have hne0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have h0 : i.val ≠ 0 := fun hv => hne0 (Fin.ext hv)
          have h1 : i.val ≠ 1 := fun hv => hne1 (Fin.ext hv)
          omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ heq; exact congrArg Subtype.val heq
      · intro ⟨j, hj⟩ _
        refine ⟨j, ?_, rfl⟩
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun h => by have := congrArg Fin.val h; simp [i₀, finZeroOfThreeLe] at this; omega,
                fun h => by have := congrArg Fin.val h; simp [i₁, finOneOfThreeLe] at this; omega,
                Finset.mem_univ _⟩
      · intro i _
        congr 1
        have hrat : (s i)⁻¹ * ((s i₁)⁻¹)⁻¹ = s i₁ * (s i)⁻¹ := by rw [inv_inv, mul_comm]
        rw [hcos_km_one, mul_assoc (kU * m₀), hrat, hcos_km (s i₁ * (s i)⁻¹)]
        simp only [mul_assoc]
  have hcos_abs_sin : ∀ x : (ZMod q)ˣ,
      |Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
       Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))| =
      2 * |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * ((x : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
          |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * ((x : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
    intro x
    set αx : ℝ := ((((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
    have htrig : Real.cos (2 * Real.pi * (k : ℝ) * θ₀) - Real.cos (2 * Real.pi * (k : ℝ) * αx) =
        2 * Real.sin (Real.pi * ((k : ℝ) * (αx - θ₀))) * Real.sin (Real.pi * ((k : ℝ) * (αx + θ₀))) := by
      have h := Real.cos_sub_cos (2 * Real.pi * (k : ℝ) * θ₀) (2 * Real.pi * (k : ℝ) * αx)
      have ha : (2 * Real.pi * (k : ℝ) * θ₀ + 2 * Real.pi * (k : ℝ) * αx) / 2 =
          Real.pi * ((k : ℝ) * (αx + θ₀)) := by ring
      have hb : (2 * Real.pi * (k : ℝ) * θ₀ - 2 * Real.pi * (k : ℝ) * αx) / 2 =
          -(Real.pi * ((k : ℝ) * (αx - θ₀))) := by ring
      rw [ha, hb, Real.sin_neg] at h
      linarith
    rw [htrig, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmod_sin : ∀ (a b : ℝ), (∃ c : ℤ, a - b = (c : ℝ)) →
        |Real.sin (Real.pi * ((k : ℝ) * a))| = |Real.sin (Real.pi * ((k : ℝ) * b))| := by
      intro a b ⟨c, hc⟩
      have heq : Real.pi * ((k : ℝ) * a) = Real.pi * ((k : ℝ) * b) + (((k : ℤ) * c : ℤ) : ℝ) * Real.pi := by
        have ha : a = b + (c : ℝ) := by linarith
        rw [ha]; push_cast; ring
      rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hdiff_int : ∃ c : ℤ, αx - θ₀ - ((((m₀ : ZMod q) * ((x : ZMod q) - 1)).val : ℝ) / (q : ℝ)) = (c : ℝ) := by
      have hm : (((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ZMod q) - ((m₀ : ZMod q).val : ZMod q) =
          (((m₀ : ZMod q) * ((x : ZMod q) - 1)).val : ZMod q) := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_mul]
        ring
      have hdvd : (q : ℤ) ∣ (((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℤ) - ((m₀ : ZMod q).val : ℤ) -
          (((m₀ : ZMod q) * ((x : ZMod q) - 1)).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hm
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      have hcr : (((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℝ) - ((m₀ : ZMod q).val : ℝ) -
          (((m₀ : ZMod q) * ((x : ZMod q) - 1)).val : ℝ) = (q : ℝ) * (c : ℝ) := by exact_mod_cast hc
      dsimp only [αx, θ₀]
      field_simp [ne_of_gt hqpos]
      linarith
    have hsum_int : ∃ c : ℤ, αx + θ₀ - ((((m₀ : ZMod q) * ((x : ZMod q) + 1)).val : ℝ) / (q : ℝ)) = (c : ℝ) := by
      have hm : (((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ZMod q) + ((m₀ : ZMod q).val : ZMod q) =
          (((m₀ : ZMod q) * ((x : ZMod q) + 1)).val : ZMod q) := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_mul]
        ring
      have hdvd : (q : ℤ) ∣ (((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℤ) + ((m₀ : ZMod q).val : ℤ) -
          (((m₀ : ZMod q) * ((x : ZMod q) + 1)).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hm
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      have hcr : (((m₀ * x : (ZMod q)ˣ) : ZMod q).val : ℝ) + ((m₀ : ZMod q).val : ℝ) -
          (((m₀ : ZMod q) * ((x : ZMod q) + 1)).val : ℝ) = (q : ℝ) * (c : ℝ) := by exact_mod_cast hc
      dsimp only [αx, θ₀]
      field_simp [ne_of_gt hqpos]
      linarith
    rw [hmod_sin _ _ hdiff_int, hmod_sin _ _ hsum_int]
  have hrat_ne : ((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ signZMod true := by
    intro heq
    have hunit_eq : s i₁ * (s i₀)⁻¹ = 1 := by apply Units.ext; simpa [signZMod] using heq
    have hsi : s i₁ = s i₀ := mul_inv_eq_one.mp hunit_eq
    exact (hs_off i₁ i₀ h10_ne).1 hsi
  have hcrt := (lem_4_1_crt_lift_proved q hq3 (s i₁ * (s i₀)⁻¹) true hrat_ne).1
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hd_le_D : (d : ℝ) ≤ (q : ℝ) ^ α := hG1 t₀
  have hd_lt_q : d < q := by
    have : (d : ℝ) < (q : ℝ) := by
      have h1 : (q : ℝ) ^ α ≤ (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
      have h2 : (q : ℝ) ^ (1 / 5 : ℝ) < (q : ℝ) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < q)) (by norm_num : (1 / 5 : ℝ) < 1)
      exact lt_of_le_of_lt (hd_le_D.trans h1) h2
    exact_mod_cast this
  have hval_spike : ((m₀ : ZMod q) * (((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val = d := by
    have h1 : (m₀ : ZMod q) * (((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) = (d : ZMod q) := hcrt
    rw [h1, ZMod.val_natCast_of_lt hd_lt_q]
  have hkd_le : (k : ℝ) * (d : ℝ) / (q : ℝ) ≤ (q : ℝ) ^ (-κ) := by
    have h1 : (k : ℝ) * (d : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) * (q : ℝ) ^ α :=
      mul_le_mul hk_le hd_le_D (by positivity) (by positivity)
    have h2 : (q : ℝ) ^ (1 - α - κ) * (q : ℝ) ^ α = (q : ℝ) ^ (1 - κ) := by
      rw [← Real.rpow_add hqpos]; ring_nf
    rw [div_le_iff₀ hqpos]
    have h3 : (q : ℝ) ^ (-κ) * (q : ℝ) = (q : ℝ) ^ (1 - κ) := by
      conv_rhs => rw [show (1 - κ : ℝ) = -κ + 1 by ring]
      rw [Real.rpow_add hqpos, Real.rpow_one]
    linarith [h1, h2, h3]
  have hD_spike_le : |D_spike| ≤ 2 * Real.pi * (q : ℝ) ^ (-κ) := by
    have hD_eq : |D_spike| =
        2 * |Real.sin (Real.pi * ((k : ℝ) * ((d : ℝ) / (q : ℝ))))| *
            |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
      have h := hcos_abs_sin (s i₁ * (s i₀)⁻¹)
      rw [hval_spike] at h
      simpa [D_spike, mul_assoc] using h
    rw [hD_eq]
    have hs1 : |Real.sin (Real.pi * ((k : ℝ) * ((d : ℝ) / (q : ℝ))))| ≤ Real.pi * (q : ℝ) ^ (-κ) := by
      have h1 := abs_sin_le_pi_mul_distToInt ((k : ℝ) * ((d : ℝ) / (q : ℝ)))
      have h2 : distToInt ((k : ℝ) * ((d : ℝ) / (q : ℝ))) ≤ (k : ℝ) * (d : ℝ) / (q : ℝ) := by
        refine (distToInt_le_abs _).trans ?_
        rw [abs_of_nonneg (by positivity)]
        ring_nf; rfl
      calc |Real.sin (Real.pi * ((k : ℝ) * ((d : ℝ) / (q : ℝ))))|
          ≤ Real.pi * distToInt ((k : ℝ) * ((d : ℝ) / (q : ℝ))) := h1
        _ ≤ Real.pi * ((k : ℝ) * (d : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left h2 (le_of_lt Real.pi_pos)
        _ ≤ Real.pi * (q : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_left hkd_le (le_of_lt Real.pi_pos)
    calc 2 * |Real.sin (Real.pi * ((k : ℝ) * ((d : ℝ) / (q : ℝ))))| * |Real.sin _|
        ≤ 2 * (Real.pi * (q : ℝ) ^ (-κ)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * (q : ℝ) ^ (-κ) := by ring
  have hD_spike_ne : D_spike ≠ 0 := by
    intro hz
    have habs : |D_spike| = 0 := by rw [hz, abs_zero]
    have hD_eq := hcos_abs_sin (s i₁ * (s i₀)⁻¹)
    rw [hval_spike] at hD_eq
    have hkd_pos : 0 < (k : ℝ) * ((d : ℝ) / (q : ℝ)) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      positivity
    have hkd_lt : (k : ℝ) * ((d : ℝ) / (q : ℝ)) ≤ 1 / 4 := by
      have h1 : (k : ℝ) * (d : ℝ) ≤ (q : ℝ) ^ (1 - κ) := by
        have ha := mul_le_mul hk_le hd_le_D (by positivity) (by positivity)
        have hb : (q : ℝ) ^ (1 - α - κ) * (q : ℝ) ^ α = (q : ℝ) ^ (1 - κ) := by
          rw [← Real.rpow_add hqpos]; ring_nf
        exact ha.trans_eq hb
      have h2 : (k : ℝ) * ((d : ℝ) / (q : ℝ)) = (k : ℝ) * (d : ℝ) / (q : ℝ) := by ring
      rw [h2, div_le_iff₀ hqpos]
      linarith [h1, hq1k]
    have hsin1_pos : 0 < |Real.sin (Real.pi * ((k : ℝ) * ((d : ℝ) / (q : ℝ))))| :=
      abs_pos.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, hkd_lt])))
    have hne_f : (⟨i₁, i₀, h10_ne, false⟩ : IndexTriple n) ≠ t₀ := by
      intro h; have := congrArg IndexTriple.σ h; simp [t₀] at this
    have hsin2_pos : 0 < |Real.sin (Real.pi * ((k : ℝ) *
        ((((m₀ : ZMod q) * (((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
      have hg := hk_good_s ⟨i₁, i₀, h10_ne, false⟩ hne_f
      have hang : angleOf q s t₀ ⟨i₁, i₀, h10_ne, false⟩ =
          ((((m₀ : ZMod q) * (((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
        dsimp only [angleOf, t₀, m₀]; rw [show signZMod false = -1 from rfl, sub_neg_eq_add]
      rw [hang] at hg
      have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) *
          ((((m₀ : ZMod q) * (((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)))
      have hpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
      linarith [hg, hsin, hpos]
    have hprod_pos : 0 < 2 * |Real.sin (Real.pi * ((k : ℝ) * ((d : ℝ) / (q : ℝ))))| *
        |Real.sin (Real.pi * ((k : ℝ) *
          ((((m₀ : ZMod q) * (((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
      positivity
    have hD_zero : |D_spike| = 2 * |Real.sin (Real.pi * ((k : ℝ) * ((d : ℝ) / (q : ℝ))))| *
        |Real.sin (Real.pi * ((k : ℝ) *
          ((((m₀ : ZMod q) * (((s i₁ * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
      simpa [D_spike, mul_assoc] using hD_eq
    linarith [habs, hD_zero, hprod_pos]
  have hPs_ne : Ps ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ⟨i, hi⟩ _ hz
    have habs : |Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
        Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))| = 0 := by
      rw [hz, abs_zero]
    have hcs := hcos_abs_sin (s i * (s i₀)⁻¹)
    have hi0 : i ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i₀, finZeroOfThreeLe] at this; omega
    have hi1 : i ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₁, finOneOfThreeLe] at this; omega
    have hne1 : (⟨i, i₀, hi0, true⟩ : IndexTriple n) ≠ t₀ := fun h => hi1 (congrArg IndexTriple.i h)
    have hne2 : (⟨i, i₀, hi0, false⟩ : IndexTriple n) ≠ t₀ := fun h => hi1 (congrArg IndexTriple.i h)
    have h1 : 0 < |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| := by
      have hg := hk_good_s ⟨i, i₀, hi0, true⟩ hne1
      have hang : angleOf q s t₀ ⟨i, i₀, hi0, true⟩ = ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) := rfl
      rw [hang] at hg
      have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) * ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)))
      have hpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
      linarith [hg, hsin, hpos]
    have h2 : 0 < |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
      have hg := hk_good_s ⟨i, i₀, hi0, false⟩ hne2
      have hang : angleOf q s t₀ ⟨i, i₀, hi0, false⟩ = ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
        dsimp only [angleOf, t₀, m₀]; rw [show signZMod false = -1 from rfl, sub_neg_eq_add]
      rw [hang] at hg
      have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) * ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)))
      have hpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
      linarith [hg, hsin, hpos]
    have hprod_pos : 0 < 2 * |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
        |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by positivity
    have hcs' : |Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
        Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))| =
        2 * |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
        |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
      simpa [mul_assoc] using hcs
    linarith [habs, hcs', hprod_pos]
  have hPsinv_ne : Psinv ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ⟨i, hi⟩ _ hz
    have habs : |Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
        Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))| = 0 := by
      rw [hz, abs_zero]
    have hcs := hcos_abs_sin (s i₁ * (s i)⁻¹)
    have hi0 : i ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i₀, finZeroOfThreeLe] at this; omega
    have h1i : i₁ ≠ i := fun h => by have := congrArg Fin.val h; simp [i₁, finOneOfThreeLe] at this; omega
    have hne1 : (⟨i₁, i, h1i, true⟩ : IndexTriple n) ≠ t₀ := fun h => hi0 (congrArg IndexTriple.j h)
    have hne2 : (⟨i₁, i, h1i, false⟩ : IndexTriple n) ≠ t₀ := fun h => hi0 (congrArg IndexTriple.j h)
    have h1 : 0 < |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| := by
      have hg := hk_good_s ⟨i₁, i, h1i, true⟩ hne1
      have hang : angleOf q s t₀ ⟨i₁, i, h1i, true⟩ = ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)) := rfl
      rw [hang] at hg
      have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ)))
      have hpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
      linarith [hg, hsin, hpos]
    have h2 : 0 < |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
      have hg := hk_good_s ⟨i₁, i, h1i, false⟩ hne2
      have hang : angleOf q s t₀ ⟨i₁, i, h1i, false⟩ = ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)) := by
        dsimp only [angleOf, t₀, m₀]; rw [show signZMod false = -1 from rfl, sub_neg_eq_add]
      rw [hang] at hg
      have hsin := two_mul_distToInt_le_abs_sin ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ)))
      have hpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
      linarith [hg, hsin, hpos]
    have hprod_pos : 0 < 2 * |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
        |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by positivity
    have hcs' : |Real.cos (2 * Real.pi * (k : ℝ) * θ₀) -
        Real.cos (2 * Real.pi * (k : ℝ) * (((((m₀ * s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))| =
        2 * |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
        |Real.sin (Real.pi * ((k : ℝ) * ((((m₀ : ZMod q) * (((s i₁ * (s i)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))| := by
      simpa [mul_assoc] using hcs
    linarith [habs, hcs', hprod_pos]
  have hPhi := h_phi_eq s (fun j => (s j)⁻¹) hs_off hiso (kU * m₀)
  have hdiff_eq : (D_spike * Ps)⁻¹ - (D_spike * Psinv)⁻¹ =
      (∑ b ∈ Finset.univ.erase i₁, Phi_term q (fun j => (s j)⁻¹) b (kU * m₀)) -
      (∑ j ∈ Finset.univ.erase i₀, Phi_term q s j (kU * m₀)) := by
    have hs_sum : Phi q s (kU * m₀) =
        Phi_term q s i₀ (kU * m₀) + ∑ j ∈ Finset.univ.erase i₀, Phi_term q s j (kU * m₀) := by
      unfold Phi; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hsinv_sum : Phi q (fun j => (s j)⁻¹) (kU * m₀) =
        Phi_term q (fun j => (s j)⁻¹) i₁ (kU * m₀) +
        ∑ b ∈ Finset.univ.erase i₁, Phi_term q (fun j => (s j)⁻¹) b (kU * m₀) := by
      unfold Phi; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    rw [hT_s0] at hs_sum
    rw [hT_sinv1] at hsinv_sum
    linarith [hPhi, hs_sum, hsinv_sum]
  have hH_factor : -(cofactorPoly q s hn k) =
      D_spike * Ps * Psinv *
        ((∑ b ∈ Finset.univ.erase i₁, Phi_term q (fun j => (s j)⁻¹) b (kU * m₀)) -
         (∑ j ∈ Finset.univ.erase i₀, Phi_term q s j (kU * m₀))) := by
    rw [← hdiff_eq, hH_eq]
    field_simp [hD_spike_ne, hPs_ne, hPsinv_ne]
    ring
  have hcos_prod_le : ∀ f : {i : Fin n // 2 ≤ i.val} → ℝ,
      |∏ i : {i : Fin n // 2 ≤ i.val}, (Real.cos (2 * Real.pi * (k : ℝ) * θ₀) - Real.cos (f i))| ≤
      (2 : ℝ) ^ (n - 2) := by
    intro f
    rw [Finset.abs_prod]
    have hle : (∏ i : {i : Fin n // 2 ≤ i.val}, |Real.cos (2 * Real.pi * (k : ℝ) * θ₀) - Real.cos (f i)|) ≤
        ∏ _i : {i : Fin n // 2 ≤ i.val}, (2 : ℝ) :=
      real_prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => by
        calc |Real.cos (2 * Real.pi * (k : ℝ) * θ₀) - Real.cos (f i)|
            ≤ |Real.cos (2 * Real.pi * (k : ℝ) * θ₀)| + |Real.cos (f i)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          _ = 2 := by norm_num)
    refine hle.trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, card_ge_two_fin n hn]
  have hPs_le : |Ps| ≤ (2 : ℝ) ^ (n - 2) := hcos_prod_le _
  have hPsinv_le : |Psinv| ≤ (2 : ℝ) ^ (n - 2) := hcos_prod_le _
  have hsum_diff_le :
      |(∑ b ∈ Finset.univ.erase i₁, Phi_term q (fun j => (s j)⁻¹) b (kU * m₀)) -
       (∑ j ∈ Finset.univ.erase i₀, Phi_term q s j (kU * m₀))| ≤
      (2 * ((n - 1 : ℕ) : ℝ)) * ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1)) := by
    calc |(∑ b ∈ Finset.univ.erase i₁, Phi_term q (fun j => (s j)⁻¹) b (kU * m₀)) -
          (∑ j ∈ Finset.univ.erase i₀, Phi_term q s j (kU * m₀))|
        ≤ |∑ b ∈ Finset.univ.erase i₁, Phi_term q (fun j => (s j)⁻¹) b (kU * m₀)| +
          |∑ j ∈ Finset.univ.erase i₀, Phi_term q s j (kU * m₀)| := abs_sub _ _
      _ ≤ (∑ b ∈ Finset.univ.erase i₁, |Phi_term q (fun j => (s j)⁻¹) b (kU * m₀)|) +
          (∑ j ∈ Finset.univ.erase i₀, |Phi_term q s j (kU * m₀)|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _b ∈ Finset.univ.erase i₁, ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1))) +
          (∑ _j ∈ Finset.univ.erase i₀, ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1))) :=
          add_le_add
            (Finset.sum_le_sum fun b hb => hsinv_nonspike b (Finset.ne_of_mem_erase hb))
            (Finset.sum_le_sum fun j hj => hs_nonspike j (Finset.ne_of_mem_erase hj))
      _ = (2 * ((n - 1 : ℕ) : ℝ)) * ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1)) := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h2pow : (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (2 * n - 4) := by
    rw [← pow_add]; congr 1; omega
  have hH_abs : |cofactorPoly q s hn k| =
      |D_spike| * |Ps| * |Psinv| *
        |(∑ b ∈ Finset.univ.erase i₁, Phi_term q (fun j => (s j)⁻¹) b (kU * m₀)) -
         (∑ j ∈ Finset.univ.erase i₀, Phi_term q s j (kU * m₀))| := by
    rw [← abs_neg, hH_factor, abs_mul, abs_mul, abs_mul]
  rw [hH_abs]
  have h12 : |D_spike| * |Ps| ≤ (2 * Real.pi * (q : ℝ) ^ (-κ)) * (2 : ℝ) ^ (n - 2) :=
    mul_le_mul hD_spike_le hPs_le (abs_nonneg _) (by positivity)
  have h123 : |D_spike| * |Ps| * |Psinv| ≤ (2 * Real.pi * (q : ℝ) ^ (-κ)) * (2 : ℝ) ^ (2 * n - 4) := by
    calc |D_spike| * |Ps| * |Psinv|
        ≤ (2 * Real.pi * (q : ℝ) ^ (-κ)) * (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2) :=
          mul_le_mul h12 hPsinv_le (abs_nonneg _) (by positivity)
      _ = (2 * Real.pi * (q : ℝ) ^ (-κ)) * ((2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2)) := by ring
      _ = (2 * Real.pi * (q : ℝ) ^ (-κ)) * (2 : ℝ) ^ (2 * n - 4) := by rw [h2pow]
  exact mul_le_mul h123 hsum_diff_le (abs_nonneg _) (by positivity)

/-! ### 4. Main Theorem 4.4 (`thm_4_4_inverse_kill_of`) -/

set_option maxHeartbeats 600000 in
theorem thm_4_4_inverse_kill_of (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ)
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
    ∃ q₁ : ℕ, 3 ≤ q₁ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₁ ≤ q →
      ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
        ¬ Isospectral s (fun j => (s j)⁻¹) := by
  obtain ⟨q_band, hq_band, hthresh_band⟩ := exists_band_ladder_threshold n hn κ hκ
  obtain ⟨q_tot, hq_tot, htot_ge⟩ := exists_totient_div_ge_const_div_log ((10 : ℝ) ^ n) (by positivity)
  set ε₀ : ℝ := min (κ / (8 * (n : ℝ))) (1 / 40)
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨Cdiv, hCdiv_pos, hdiv_le⟩ := divisors_card_le_rpow ε₀ hε₀_pos
  obtain ⟨Clog, hClog_pos, hlog_le⟩ := log_le_rpow_const ε₀ hε₀_pos
  set K_M : ℝ := 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Clog + 1
  set K_H : ℝ := 2 * Real.pi * (2 : ℝ) ^ (2 * n - 4) * (2 * ((n - 1 : ℕ) : ℝ)) * (K_M ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1))
  set A_tau : ℝ := (2 * Cdiv * Clog + 1) ^ (2 : ℝ)
  set A_H : ℝ := (K_H + 1) ^ (4 / κ)
  set A_u : ℝ := (8 * (2 : ℝ) ^ (n - 2) + 1) ^ (2 / κ)
  set A_mob : ℝ := (6 * (2 : ℝ) ^ (2 * n - 3) * Cdiv * Clog + 1) ^ (4 / κ)
  set q₁ : ℕ := max (max q_band q_tot) (Nat.ceil (max A_tau (max A_H (max A_u A_mob))) + 2)
  refine ⟨q₁, le_trans hq_band (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro α hα hsum q hq s hs hiso
  have hq_b : q_band ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hq_t : q_tot ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hq3 : 3 ≤ q := le_trans hq_band hq_b
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hq_gt : max A_tau (max A_H (max A_u A_mob)) < (q : ℝ) := by
    have h1 : max A_tau (max A_H (max A_u A_mob)) ≤
        (Nat.ceil (max A_tau (max A_H (max A_u A_mob))) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (max A_tau (max A_H (max A_u A_mob))) + 2 ≤ q := le_trans (le_max_right _ _) hq
    have h2r : (Nat.ceil (max A_tau (max A_H (max A_u A_mob))) : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast h2
    linarith [h1, h2r]
  have hq_Atau : A_tau < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hq_AH : A_H < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hq_gt
  have hq_Au : A_u < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_gt
  have hq_Amob : A_mob < (q : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_gt
  rcases hthresh_band q hq_b with ⟨hM_ge2, h10M, hq45_big, _, hq1k, _, _, _⟩
  rcases hs with ⟨hs_off, hG1, hG2, _, _, hG3c⟩
  set i₀ : Fin n := finZeroOfThreeLe hn
  set i₁ : Fin n := finOneOfThreeLe hn
  have h10_ne : i₁ ≠ i₀ := by
    intro h; have := congrArg Fin.val h; simp [i₀, i₁, finZeroOfThreeLe, finOneOfThreeLe] at this
  set t₀ : IndexTriple n := ⟨i₁, i₀, h10_ne, true⟩
  set M : ℕ := fejerParam n q
  set L : ℕ := bandLen n q α κ 0
  set B : ℕ := bandCount n
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM10_ge1 : (1 : ℝ) ≤ 10 * (M : ℝ) := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    linarith [hM2]
  have hL_le : (L : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) := by
    simpa [L, bandLen] using Nat.floor_le (show (0 : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) by positivity)
  have hL_ge45 : (q : ℝ) ^ (4 / 5 : ℝ) ≤ (L : ℝ) := by
    have hq_ge : (q : ℝ) ^ (4 / 5 : ℝ) + 1 ≤ (q : ℝ) ^ (1 - α - κ) := by
      have h1 : (q : ℝ) ^ (4 / 5 : ℝ) ≤ (q : ℝ) ^ (1 - α - 2 * κ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
      have h2 : (q : ℝ) ^ (1 - α - 2 * κ) * (q : ℝ) ^ κ = (q : ℝ) ^ (1 - α - κ) := by
        rw [← Real.rpow_add hqpos]; ring_nf
      have hqκ_ge2 : (2 : ℝ) ≤ (q : ℝ) ^ κ := by
        have hM10 : (1 : ℝ) ≤ (10 * (M : ℝ)) ^ (B - 1) := one_le_pow₀ hM10_ge1
        linarith [hM10, h10M]
      nlinarith [h1, h2, hqκ_ge2, hq45_big]
    have hfl := Nat.sub_one_lt_floor ((q : ℝ) ^ (1 - α - κ))
    change (q : ℝ) ^ (4 / 5 : ℝ) ≤ ((Nat.floor ((q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ 0) : ℕ) : ℝ)
    simp only [pow_zero, div_one]
    linarith [hq_ge, hfl]
  have hL_pos : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith [hL_ge45, hq45_big]
    exact_mod_cast this
  have hL_lt_q : L < q := by
    have h1 : (q : ℝ) ^ (1 - α - κ) ≤ (q : ℝ) ^ (1 - κ) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
    have : (L : ℝ) < (q : ℝ) := by linarith [hL_le, h1, hq1k, hqpos]
    exact_mod_cast this
  have hLB_le_L : (bandLen n q α κ (B - 1) : ℝ) ≤ (L : ℝ) := by
    have hnat : bandLen n q α κ (B - 1) ≤ L := by
      dsimp only [L, bandLen]
      rw [pow_zero, div_one]
      exact Nat.floor_mono (div_le_self (by positivity) (one_le_pow₀ hM10_ge1))
    exact_mod_cast hnat
  have hLB_pos : 0 < (bandLen n q α κ (B - 1) : ℝ) := by
    have h1 : 2 * (q : ℝ) ^ (4 / 5 : ℝ) ≤ (q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ (B - 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (q : ℝ) ^ (4 / 5 : ℝ) ≤ (q : ℝ) ^ (1 - α - 2 * κ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
      have h3 : (q : ℝ) ^ (1 - α - 2 * κ) * (q : ℝ) ^ κ = (q : ℝ) ^ (1 - α - κ) := by
        rw [← Real.rpow_add hqpos]; ring_nf
      calc 2 * (q : ℝ) ^ (4 / 5 : ℝ) * (10 * (M : ℝ)) ^ (B - 1)
          ≤ 2 * (q : ℝ) ^ (1 - α - 2 * κ) * ((1 / 2 : ℝ) * (q : ℝ) ^ κ) :=
            mul_le_mul (by linarith [h2]) h10M (by positivity) (by positivity)
        _ = (q : ℝ) ^ (1 - α - κ) := by linarith [h3]
    have hfl := Nat.sub_one_lt_floor ((q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ (B - 1))
    change 0 < ((Nat.floor ((q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ (B - 1)) : ℕ) : ℝ)
    linarith [h1, hfl, hq45_big]
  -- Bound #𝒦(L; q) ≥ (10^n / 2) * L / log q
  set Kset : Finset ℕ := (Finset.Icc 1 L).filter (fun k => Nat.Coprime k q)
  have hK_ge : ((10 : ℝ) ^ n / 2) * (L : ℝ) / Real.log (q : ℝ) ≤ (Kset.card : ℝ) := by
    have hmob := coprime_count_mobius_bound L q (by omega)
    have htot := htot_ge q hq_t
    have htau_small : (q.divisors.card : ℝ) ≤ ((10 : ℝ) ^ n / 2) * (L : ℝ) / Real.log (q : ℝ) := by
      have h1 : (q.divisors.card : ℝ) * Real.log (q : ℝ) ≤ Cdiv * Clog * (q : ℝ) ^ (2 * ε₀) := by
        have ha := hdiv_le q (by omega)
        have hb := hlog_le (q : ℝ) hq_ge1
        have hpow : (q : ℝ) ^ ε₀ * (q : ℝ) ^ ε₀ = (q : ℝ) ^ (2 * ε₀) := by
          rw [← Real.rpow_add hqpos]; ring_nf
        calc (q.divisors.card : ℝ) * Real.log (q : ℝ)
            ≤ (Cdiv * (q : ℝ) ^ ε₀) * (Clog * (q : ℝ) ^ ε₀) :=
              mul_le_mul ha hb (le_of_lt hlogq_pos) (by positivity)
          _ = Cdiv * Clog * ((q : ℝ) ^ ε₀ * (q : ℝ) ^ ε₀) := by ring
          _ = Cdiv * Clog * (q : ℝ) ^ (2 * ε₀) := by rw [hpow]
      have hq12 : 2 * Cdiv * Clog + 1 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
        have ha : A_tau ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (le_of_lt hq_Atau) (by norm_num)
        have hb : A_tau ^ (1 / 2 : ℝ) = 2 * Cdiv * Clog + 1 := by
          dsimp only [A_tau]; rw [← Real.rpow_mul (by positivity)]; norm_num
        linarith [ha, hb]
      have hε_le : 2 * ε₀ ≤ 1 / 20 := by
        have : ε₀ ≤ 1 / 40 := min_le_right _ _
        linarith
      have hprod : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (2 * ε₀) ≤ (q : ℝ) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_add hqpos]
        exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
      have h10ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [le_div_iff₀ hlogq_pos]
      have h2 : 2 * ((q.divisors.card : ℝ) * Real.log (q : ℝ)) ≤ (L : ℝ) := by
        calc 2 * ((q.divisors.card : ℝ) * Real.log (q : ℝ))
            ≤ (2 * Cdiv * Clog) * (q : ℝ) ^ (2 * ε₀) := by linarith [h1]
          _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (2 * ε₀) :=
              mul_le_mul_of_nonneg_right (by linarith [hq12]) (by positivity)
          _ ≤ (q : ℝ) ^ (4 / 5 : ℝ) := hprod
          _ ≤ (L : ℝ) := hL_ge45
      have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith [h2, h10ge1, hL_nonneg]
    have hLtot : (10 : ℝ) ^ n * (L : ℝ) / Real.log (q : ℝ) ≤ (L : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) := by
      have := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg L)
      calc (10 : ℝ) ^ n * (L : ℝ) / Real.log (q : ℝ) = (L : ℝ) * ((10 : ℝ) ^ n / Real.log (q : ℝ)) := by ring
        _ ≤ (L : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) := this
    have habs : (L : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) - (Kset.card : ℝ) ≤ (q.divisors.card : ℝ) :=
      (abs_sub_le_iff.mp hmob).2
    have hsplit : (10 : ℝ) ^ n * (L : ℝ) / Real.log (q : ℝ) =
        ((10 : ℝ) ^ n / 2) * (L : ℝ) / Real.log (q : ℝ) + ((10 : ℝ) ^ n / 2) * (L : ℝ) / Real.log (q : ℝ) := by ring
    linarith [habs, hLtot, htau_small, hsplit]
  have hK_pos : (0 : ℝ) < (Kset.card : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  -- Good subset K_good ⊆ Kset
  classical
  have : Finite (IndexTriple n) := indexTriple_finite_bl n
  have : Fintype (IndexTriple n) := Fintype.ofFinite (IndexTriple n)
  let Kbad : Finset ℕ :=
    (Finset.univ.erase t₀).biUnion fun t₁ : IndexTriple n =>
      Kset.filter fun k : ℕ => distToInt ((k : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))
  set Kgood : Finset ℕ := Kset \ Kbad
  have hKbad_le : (Kbad.card : ℝ) ≤ (1 / (100 * (10 : ℝ) ^ n)) * (Kset.card : ℝ) := by
    have h1_nat : Kbad.card ≤ ∑ t₁ ∈ Finset.univ.erase t₀,
        (Kset.filter fun k : ℕ => distToInt ((k : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))).card :=
      Finset.card_biUnion_le
    have h1 : (Kbad.card : ℝ) ≤ ∑ t₁ ∈ Finset.univ.erase t₀,
        ((Kset.filter fun k : ℕ => distToInt ((k : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))).card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast h1_nat
    have hterm : ∀ t₁ ∈ Finset.univ.erase t₀,
        ((Kset.filter fun k : ℕ => distToInt ((k : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))).card : ℝ) ≤
        Real.pi ^ 2 * (L : ℝ) / (2 * (M : ℝ)) := by
      intro t₁ ht₁
      have hne : t₁ ≠ t₀ := Finset.ne_of_mem_erase ht₁
      have hsub : Kset.filter (fun k : ℕ => distToInt ((k : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))) ⊆
          (Finset.Icc 1 (Nat.floor (L : ℝ))).filter (fun k : ℕ => distToInt ((k : ℝ) * angleOf q s t₀ t₁) ≤ 1 / (2 * (M : ℝ))) := by
        intro k hk
        simp only [Finset.mem_filter, Kset, Nat.floor_natCast] at hk ⊢
        exact ⟨hk.1.1, hk.2⟩
      have hsep : ∀ h : ℕ, 1 ≤ h → h ≤ M - 1 → (M : ℝ) / (L : ℝ) ≤ distToInt ((h : ℝ) * angleOf q s t₀ t₁) := by
        intro h hh1 hh2
        exact (div_le_div_of_nonneg_left (le_of_lt hMpos) hLB_pos hLB_le_L).trans (hG2 t₀ t₁ hne h hh1 (by omega))
      have hclean := lem_4_2_fejer_clean_proved M hM_ge2 (L : ℝ) (by exact_mod_cast hL_pos) (angleOf q s t₀ t₁) hsep
      exact le_of_lt (lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hclean)
    have hsum_bad := h1.trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_bad
    have hcard_le : ((Finset.univ.erase t₀).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
      have hle : (Finset.univ.erase t₀).card ≤ 2 * n ^ 2 := by
        have hc : (Finset.univ.erase t₀).card ≤ Fintype.card (IndexTriple n) := Finset.card_le_univ _
        rw [← Nat.card_eq_fintype_card, indexTriple_card_eq] at hc
        have : n - 1 ≤ n := Nat.sub_le n 1
        nlinarith
      exact_mod_cast hle
    have hM_ge_log : 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have h2 : (Kbad.card : ℝ) ≤ (L : ℝ) / (200 * Real.log (q : ℝ)) := by
      have ha : (Kbad.card : ℝ) ≤ (2 * (n : ℝ) ^ 2) * (Real.pi ^ 2 * (L : ℝ) / (2 * (M : ℝ))) :=
        hsum_bad.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      have hb : (2 * (n : ℝ) ^ 2) * (Real.pi ^ 2 * (L : ℝ) / (2 * (M : ℝ))) ≤ (L : ℝ) / (200 * Real.log (q : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have hcalc : 2 * (n : ℝ) ^ 2 * (Real.pi ^ 2 * (L : ℝ)) * (200 * Real.log (q : ℝ)) =
            (L : ℝ) * (2 * (200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ))) := by ring
        rw [hcalc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_ge_log (by norm_num)) hL_nonneg
      exact ha.trans hb
    have h3 : (L : ℝ) / (200 * Real.log (q : ℝ)) =
        (1 / (100 * (10 : ℝ) ^ n)) * (((10 : ℝ) ^ n / 2) * (L : ℝ) / Real.log (q : ℝ)) := by
      have h10ne : (10 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h10ne, ne_of_gt hlogq_pos]
      ring
    calc (Kbad.card : ℝ) ≤ (L : ℝ) / (200 * Real.log (q : ℝ)) := h2
      _ = (1 / (100 * (10 : ℝ) ^ n)) * (((10 : ℝ) ^ n / 2) * (L : ℝ) / Real.log (q : ℝ)) := h3
      _ ≤ (1 / (100 * (10 : ℝ) ^ n)) * (Kset.card : ℝ) :=
          mul_le_mul_of_nonneg_left hK_ge (by positivity)
  -- Pointwise bound |H(k)| ≤ q^{-κ/2} on k ∈ Kgood
  have hH_good : ∀ k ∈ Kgood, |cofactorPoly q s hn k| ≤ (q : ℝ) ^ (-(κ / 2)) := by
    intro k hk
    have hk_mem : k ∈ Kset := (Finset.mem_sdiff.mp hk).1
    have hk_notbad : k ∉ Kbad := (Finset.mem_sdiff.mp hk).2
    have hk_Icc : 1 ≤ k ∧ k ≤ L := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
    have hk_cop : Nat.Coprime k q := (Finset.mem_filter.mp hk_mem).2
    have hk_good_s : ∀ t₁ : IndexTriple n, t₁ ≠ t₀ →
        1 / (2 * (M : ℝ)) < distToInt ((k : ℝ) * angleOf q s t₀ t₁) := by
      intro t₁ ht₁
      by_contra hle
      push Not at hle
      apply hk_notbad
      simp only [Kbad, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter]
      exact ⟨t₁, ht₁, hk_mem, hle⟩
    have hpt := cofactorPoly_good_bound hn hq3 α κ hα hκ hsum s hs_off hG1 hiso
      (h_phi_eq q hq3) (h_mod_id q hq3) M hMpos hq1k k hk_Icc.1
      ((by exact_mod_cast hk_Icc.2 : (k : ℝ) ≤ (L : ℝ)).trans hL_le)
      (lt_of_le_of_lt hk_Icc.2 hL_lt_q) hk_cop hk_good_s
    have hM_le : (M : ℝ) ≤ K_M * (q : ℝ) ^ ε₀ := by
      have hceil : (M : ℝ) < 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hlog := hlog_le (q : ℝ) hq_ge1
      have hqε : (1 : ℝ) ≤ (q : ℝ) ^ ε₀ := Real.one_le_rpow hq_ge1 (le_of_lt hε₀_pos)
      have h1 : 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) ≤
          200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (Clog * (q : ℝ) ^ ε₀) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have hKM_mul : K_M * (q : ℝ) ^ ε₀ =
          200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (Clog * (q : ℝ) ^ ε₀) + (q : ℝ) ^ ε₀ := by
        dsimp only [K_M]; ring
      linarith [hceil, h1, hqε, hKM_mul]
    have hM_pow : (M : ℝ) ^ (2 * n - 2) ≤ K_M ^ (2 * n - 2) * (q : ℝ) ^ (κ / 4) := by
      have h1 : (M : ℝ) ^ (2 * n - 2) ≤ K_M ^ (2 * n - 2) * ((q : ℝ) ^ ε₀) ^ (2 * n - 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hM_le _
      have h2 : ((q : ℝ) ^ ε₀) ^ (2 * n - 2) ≤ (q : ℝ) ^ (κ / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqpos)]
        apply Real.rpow_le_rpow_of_exponent_le hq_ge1
        have hε1 : ε₀ ≤ κ / (8 * (n : ℝ)) := min_le_left _ _
        have h2n : ((2 * n - 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * n - 2 ≤ 2 * n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        calc ε₀ * ((2 * n - 2 : ℕ) : ℝ)
            ≤ (κ / (8 * (n : ℝ))) * (2 * (n : ℝ)) := mul_le_mul hε1 h2n (by positivity) (by positivity)
          _ = κ / 4 := by field_simp; ring
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hKH_le : K_H ≤ (q : ℝ) ^ (κ / 4) := by
      have h1 : A_H ^ (κ / 4) ≤ (q : ℝ) ^ (κ / 4) :=
        Real.rpow_le_rpow (by positivity) (le_of_lt hq_AH) (by positivity)
      have h2 : A_H ^ (κ / 4) = K_H + 1 := by
        dsimp only [A_H]
        rw [← Real.rpow_mul (by positivity)]
        have : (4 / κ) * (κ / 4) = 1 := by field_simp
        rw [this, Real.rpow_one]
      linarith [h1, h2]
    have hexp_comb : (q : ℝ) ^ (-κ) * (q : ℝ) ^ (κ / 4) * (q : ℝ) ^ (κ / 4) = (q : ℝ) ^ (-(κ / 2)) := by
      rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      congr 1; ring
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hqpos
    have hq_nk_nn : (0 : ℝ) ≤ (q : ℝ) ^ (-κ) := Real.rpow_nonneg hq_nn _
    have hq_k4_nn : (0 : ℝ) ≤ (q : ℝ) ^ (κ / 4) := Real.rpow_nonneg hq_nn _
    calc |cofactorPoly q s hn k|
        ≤ 2 * Real.pi * (q : ℝ) ^ (-κ) * (2 : ℝ) ^ (2 * n - 4) *
            ((2 * ((n - 1 : ℕ) : ℝ)) * ((M : ℝ) ^ (2 * n - 2) / (2 : ℝ) ^ (n - 1))) := hpt
      _ ≤ 2 * Real.pi * (q : ℝ) ^ (-κ) * (2 : ℝ) ^ (2 * n - 4) *
            ((2 * ((n - 1 : ℕ) : ℝ)) * ((K_M ^ (2 * n - 2) * (q : ℝ) ^ (κ / 4)) / (2 : ℝ) ^ (n - 1))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos)) hq_nk_nn) (pow_nonneg (by norm_num) _))
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          exact div_le_div_of_nonneg_right hM_pow (pow_nonneg (by norm_num) _)
      _ = K_H * ((q : ℝ) ^ (-κ) * (q : ℝ) ^ (κ / 4)) := by dsimp only [K_H]; ring
      _ ≤ (q : ℝ) ^ (κ / 4) * ((q : ℝ) ^ (-κ) * (q : ℝ) ^ (κ / 4)) :=
          mul_le_mul_of_nonneg_right hKH_le (mul_nonneg hq_nk_nn hq_k4_nn)
      _ = (q : ℝ) ^ (-κ) * (q : ℝ) ^ (κ / 4) * (q : ℝ) ^ (κ / 4) := by ring
      _ = (q : ℝ) ^ (-(κ / 2)) := hexp_comb
  -- Compare upper and lower bounds on S_I := ∑ k ∈ Kset, H(k) * eExp (-k * ω_*)
  set ωstar : ℝ := cofactorFreqStar q s hn
  set S_I : ℂ := ∑ k ∈ Kset, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))
  have hSI_upper : ‖S_I‖ ≤ (Kset.card : ℝ) * ((q : ℝ) ^ (-(κ / 2)) + (2 : ℝ) ^ (n - 1) / (100 * (10 : ℝ) ^ n)) := by
    have hsplit : Kset = Kgood ∪ (Kset ∩ Kbad) := by
      ext k; simp only [Kgood, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj : Disjoint Kgood (Kset ∩ Kbad) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hS_split : S_I = (∑ k ∈ Kgood, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))) +
        (∑ k ∈ Kset ∩ Kbad, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))) := by
      dsimp only [S_I]; conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    have hgood_bound : ‖∑ k ∈ Kgood, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))‖ ≤
        (Kset.card : ℝ) * (q : ℝ) ^ (-(κ / 2)) := by
      calc ‖∑ k ∈ Kgood, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))‖
          ≤ ∑ k ∈ Kgood, ‖(cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Kgood, (q : ℝ) ^ (-(κ / 2)) := by
            apply Finset.sum_le_sum
            intro k hk
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eExp, mul_one]
            exact hH_good k hk
        _ = (Kgood.card : ℝ) * (q : ℝ) ^ (-(κ / 2)) := by simp
        _ ≤ (Kset.card : ℝ) * (q : ℝ) ^ (-(κ / 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hbad_bound : ‖∑ k ∈ Kset ∩ Kbad, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))‖ ≤
        (Kset.card : ℝ) * ((2 : ℝ) ^ (n - 1) / (100 * (10 : ℝ) ^ n)) := by
      calc ‖∑ k ∈ Kset ∩ Kbad, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))‖
          ≤ ∑ k ∈ Kset ∩ Kbad, ‖(cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Kset ∩ Kbad, (2 : ℝ) ^ (n - 1) := by
            apply Finset.sum_le_sum
            intro k _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eExp, mul_one]
            exact abs_cofactorPoly_le q s hn k
        _ = ((Kset ∩ Kbad).card : ℝ) * (2 : ℝ) ^ (n - 1) := by simp
        _ ≤ (Kbad.card : ℝ) * (2 : ℝ) ^ (n - 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        _ ≤ ((1 / (100 * (10 : ℝ) ^ n)) * (Kset.card : ℝ)) * (2 : ℝ) ^ (n - 1) :=
            mul_le_mul_of_nonneg_right hKbad_le (by positivity)
        _ = (Kset.card : ℝ) * ((2 : ℝ) ^ (n - 1) / (100 * (10 : ℝ) ^ n)) := by ring
    calc ‖S_I‖
        ≤ ‖∑ k ∈ Kgood, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))‖ +
          ‖∑ k ∈ Kset ∩ Kbad, (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar))‖ := by
          rw [hS_split]; exact norm_add_le _ _
      _ ≤ (Kset.card : ℝ) * (q : ℝ) ^ (-(κ / 2)) +
          (Kset.card : ℝ) * ((2 : ℝ) ^ (n - 1) / (100 * (10 : ℝ) ^ n)) :=
          add_le_add hgood_bound hbad_bound
      _ = (Kset.card : ℝ) * ((q : ℝ) ^ (-(κ / 2)) + (2 : ℝ) ^ (n - 1) / (100 * (10 : ℝ) ^ n)) := by ring
  have hSI_expand : S_I = (Kset.card : ℂ) * termCoeff n (distinguishedTerm n) +
      ∑ τ ∈ Finset.univ.erase (distinguishedTerm n),
        termCoeff n τ * ∑ k ∈ Kset, eExp ((k : ℝ) * (cofactorFreq q s hn τ - ωstar)) := by
    have h1 : S_I = ∑ τ : CofactorTerm n,
        termCoeff n τ * ∑ k ∈ Kset, eExp ((k : ℝ) * (cofactorFreq q s hn τ - ωstar)) := by
      dsimp only [S_I]
      have hterm : ∀ k ∈ Kset,
          (cofactorPoly q s hn k : ℂ) * eExp (-((k : ℝ) * ωstar)) =
          ∑ τ : CofactorTerm n, termCoeff n τ * eExp ((k : ℝ) * (cofactorFreq q s hn τ - ωstar)) := by
        intro k _
        rw [cofactorPoly_eq_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro τ _
        rw [mul_assoc, ← eExp_add]
        congr 2; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Finset.mul_sum]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (distinguishedTerm n))]
    congr 1
    have hstar : cofactorFreq q s hn (distinguishedTerm n) - ωstar = 0 := sub_self _
    simp [hstar, eExp_zero, mul_comm]
  have herr_sum_le :
      ‖∑ τ ∈ Finset.univ.erase (distinguishedTerm n),
        termCoeff n τ * ∑ k ∈ Kset, eExp ((k : ℝ) * (cofactorFreq q s hn τ - ωstar))‖ ≤
      ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 2)) * (Kset.card : ℝ) := by
    have hE_ge1 : 1 ≤ mobiusSplit q κ := Real.one_le_rpow hq_ge1 (by positivity)
    have hterm_le : ∀ τ ∈ Finset.univ.erase (distinguishedTerm n),
        ‖termCoeff n τ * ∑ k ∈ Kset, eExp ((k : ℝ) * (cofactorFreq q s hn τ - ωstar))‖ ≤
        (1 / 2 : ℝ) ^ (n - 2) *
          ((q.divisors.card : ℝ) * ((1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / mobiusSplit q κ)) := by
      intro τ hτ
      rw [norm_mul, norm_termCoeff n hn τ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_sum_coprime_eExp_le L q (by omega) (mobiusSplit q κ)
        (cofactorFreq q s hn τ - ωstar) hE_ge1 (hG3c τ (Finset.ne_of_mem_erase hτ))
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_le : ((Finset.univ.erase (distinguishedTerm n)).card : ℝ) ≤ 2 * (4 : ℝ) ^ (n - 2) := by
      have hle : (Finset.univ.erase (distinguishedTerm n)).card ≤ Fintype.card (CofactorTerm n) :=
        Finset.card_le_univ _
      rw [card_cofactorTerm n hn] at hle
      exact_mod_cast hle
    have h2 : 2 * (4 : ℝ) ^ (n - 2) * (1 / 2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 1) := by
      rw [mul_assoc, ← mul_pow]
      have : (4 : ℝ) * (1 / 2 : ℝ) = 2 := by norm_num
      rw [this]
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      rw [hn1, pow_succ]; ring
    have hq34_le : (q : ℝ) ^ (3 / 4 : ℝ) ≤ (L : ℝ) * (q : ℝ) ^ (-(κ / 2)) := by
      have hκ_lt : κ / 2 < 1 / 20 := by linarith
      have hpow : (q : ℝ) ^ (3 / 4 : ℝ) ≤ (q : ℝ) ^ (4 / 5 - κ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
      have hsplit : (q : ℝ) ^ (4 / 5 - κ / 2) = (q : ℝ) ^ (4 / 5 : ℝ) * (q : ℝ) ^ (-(κ / 2)) := by
        rw [← Real.rpow_add hqpos]; ring_nf
      calc (q : ℝ) ^ (3 / 4 : ℝ) ≤ (q : ℝ) ^ (4 / 5 : ℝ) * (q : ℝ) ^ (-(κ / 2)) := hpow.trans_eq hsplit
        _ ≤ (L : ℝ) * (q : ℝ) ^ (-(κ / 2)) := mul_le_mul_of_nonneg_right hL_ge45 (by positivity)
    have hLE_eq : (L : ℝ) / mobiusSplit q κ = (L : ℝ) * (q : ℝ) ^ (-(κ / 2)) := by
      dsimp only [mobiusSplit]
      rw [div_eq_mul_inv, Real.rpow_neg (le_of_lt hqpos)]
    have hbracket : (1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / mobiusSplit q κ ≤
        (3 / 2 : ℝ) * (L : ℝ) * (q : ℝ) ^ (-(κ / 2)) := by
      rw [hLE_eq]; linarith [hq34_le]
    have hL_le_K : (L : ℝ) ≤ (2 / (10 : ℝ) ^ n) * Real.log (q : ℝ) * (Kset.card : ℝ) := by
      have h10pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
      have hmul := (div_le_iff₀ hlogq_pos).mp hK_ge
      have h2' := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 / (10 : ℝ) ^ n by positivity)
      have hsimp : 2 / (10 : ℝ) ^ n * ((10 : ℝ) ^ n / 2 * (L : ℝ)) = (L : ℝ) := by field_simp [ne_of_gt h10pos]
      linarith [h2', hsimp]
    have htau_log : (q.divisors.card : ℝ) * Real.log (q : ℝ) * (q : ℝ) ^ (-(κ / 2)) ≤
        Cdiv * Clog * (q : ℝ) ^ (-(κ / 4)) := by
      have ha := hdiv_le q (by omega)
      have hb := hlog_le (q : ℝ) hq_ge1
      have h2ε : 2 * ε₀ ≤ κ / 4 := by
        have hε1 : ε₀ ≤ κ / (8 * (n : ℝ)) := min_le_left _ _
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h1' : κ / (8 * (n : ℝ)) ≤ κ / 8 :=
          div_le_div_of_nonneg_left (le_of_lt hκ) (by norm_num) (by linarith)
        linarith [hε1, h1']
      have hpow : (q : ℝ) ^ ε₀ * (q : ℝ) ^ ε₀ * (q : ℝ) ^ (-(κ / 2)) ≤ (q : ℝ) ^ (-(κ / 4)) := by
        rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [h2ε])
      calc (q.divisors.card : ℝ) * Real.log (q : ℝ) * (q : ℝ) ^ (-(κ / 2))
          ≤ (Cdiv * (q : ℝ) ^ ε₀) * (Clog * (q : ℝ) ^ ε₀) * (q : ℝ) ^ (-(κ / 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul ha hb (le_of_lt hlogq_pos) (by positivity)) (by positivity)
        _ = Cdiv * Clog * ((q : ℝ) ^ ε₀ * (q : ℝ) ^ ε₀ * (q : ℝ) ^ (-(κ / 2))) := by ring
        _ ≤ Cdiv * Clog * (q : ℝ) ^ (-(κ / 4)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hmob_small : 3 * (2 : ℝ) ^ (n - 1) * Cdiv * Clog * (q : ℝ) ^ (-(κ / 4)) ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 2) := by
      have hq4 : 6 * (2 : ℝ) ^ (2 * n - 3) * Cdiv * Clog + 1 ≤ (q : ℝ) ^ (κ / 4) := by
        have ha : A_mob ^ (κ / 4) ≤ (q : ℝ) ^ (κ / 4) :=
          Real.rpow_le_rpow (by positivity) (le_of_lt hq_Amob) (by positivity)
        have hb : A_mob ^ (κ / 4) = 6 * (2 : ℝ) ^ (2 * n - 3) * Cdiv * Clog + 1 := by
          dsimp only [A_mob]; rw [← Real.rpow_mul (by positivity)]
          have : (4 / κ) * (κ / 4) = 1 := by field_simp
          rw [this, Real.rpow_one]
        linarith [ha, hb]
      have hpow2 : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (2 * n - 3) := by
        rw [← pow_add]; congr 1; omega
      rw [Real.rpow_neg (le_of_lt hqpos), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hinv2 : (1 / 2 : ℝ) ^ (n - 2) = ((2 : ℝ) ^ (n - 2))⁻¹ := by rw [one_div, inv_pow]
      rw [hinv2]
      have hmul := mul_le_mul_of_nonneg_right hq4 (show 0 ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (n - 2))⁻¹ by positivity)
      have hsimp : (6 * (2 : ℝ) ^ (2 * n - 3) * Cdiv * Clog + 1) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (n - 2))⁻¹) =
          3 * (2 : ℝ) ^ (n - 1) * Cdiv * Clog + (1 / 2 : ℝ) * ((2 : ℝ) ^ (n - 2))⁻¹ := by
        rw [← hpow2]; field_simp; ring
      have hpos_extra : 0 < (1 / 2 : ℝ) * ((2 : ℝ) ^ (n - 2))⁻¹ := by positivity
      linarith [hmul, hsimp, hpos_extra]
    have h10_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hdiv10 : 2 / (10 : ℝ) ^ n ≤ 2 := div_le_self (by norm_num) h10_ge1
    calc ‖∑ τ ∈ Finset.univ.erase (distinguishedTerm n),
            termCoeff n τ * ∑ k ∈ Kset, eExp ((k : ℝ) * (cofactorFreq q s hn τ - ωstar))‖
        ≤ ((Finset.univ.erase (distinguishedTerm n)).card : ℝ) *
            ((1 / 2 : ℝ) ^ (n - 2) *
              ((q.divisors.card : ℝ) * ((1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) + (L : ℝ) / mobiusSplit q κ))) := h1
      _ ≤ (2 * (4 : ℝ) ^ (n - 2)) *
            ((1 / 2 : ℝ) ^ (n - 2) *
              ((q.divisors.card : ℝ) * ((3 / 2 : ℝ) * (L : ℝ) * (q : ℝ) ^ (-(κ / 2))))) := by
          apply mul_le_mul hcard_le _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hbracket (by positivity)
      _ = (2 : ℝ) ^ (n - 1) * ((3 / 2 : ℝ) * (L : ℝ) * (q.divisors.card : ℝ) * (q : ℝ) ^ (-(κ / 2))) := by
          rw [← mul_assoc, h2]; ring
      _ ≤ (2 : ℝ) ^ (n - 1) * ((3 / 2 : ℝ) * (2 * Real.log (q : ℝ) * (Kset.card : ℝ)) *
            (q.divisors.card : ℝ) * (q : ℝ) ^ (-(κ / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hL_le2 : (L : ℝ) ≤ 2 * Real.log (q : ℝ) * (Kset.card : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right hdiv10 (show 0 ≤ Real.log (q : ℝ) * (Kset.card : ℝ) by positivity)
            linarith [hL_le_K, hmul]
          have hmul1 : (3 / 2 : ℝ) * (L : ℝ) ≤ (3 / 2 : ℝ) * (2 * Real.log (q : ℝ) * (Kset.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hL_le2 (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_right hmul1 (show 0 ≤ (q.divisors.card : ℝ) * (q : ℝ) ^ (-(κ / 2)) by positivity)
          linarith [hmul2]
      _ = (3 * (2 : ℝ) ^ (n - 1) * ((q.divisors.card : ℝ) * Real.log (q : ℝ) * (q : ℝ) ^ (-(κ / 2)))) * (Kset.card : ℝ) := by ring
      _ ≤ (3 * (2 : ℝ) ^ (n - 1) * (Cdiv * Clog * (q : ℝ) ^ (-(κ / 4)))) * (Kset.card : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left htau_log (by positivity)
      _ ≤ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 2)) * (Kset.card : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_trans (le_of_eq (by ring)) hmob_small
  have hSI_lower : ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 2)) * (Kset.card : ℝ) ≤ ‖S_I‖ := by
    have hmain_norm : ‖(Kset.card : ℂ) * termCoeff n (distinguishedTerm n)‖ =
        (1 / 2 : ℝ) ^ (n - 2) * (Kset.card : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, norm_termCoeff n hn, mul_comm]
    have hrev := norm_sub_norm_le ((Kset.card : ℂ) * termCoeff n (distinguishedTerm n))
      (-(∑ τ ∈ Finset.univ.erase (distinguishedTerm n),
        termCoeff n τ * ∑ k ∈ Kset, eExp ((k : ℝ) * (cofactorFreq q s hn τ - ωstar))))
    rw [sub_neg_eq_add, norm_neg, ← hSI_expand, hmain_norm] at hrev
    linarith [hrev, herr_sum_le]
  have hupper_lt : (q : ℝ) ^ (-(κ / 2)) + (2 : ℝ) ^ (n - 1) / (100 * (10 : ℝ) ^ n) <
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 2) := by
    have h12 : (1 / 2 : ℝ) ^ (n - 2) = ((2 : ℝ) ^ (n - 2))⁻¹ := by rw [one_div, inv_pow]
    have hq_small : (q : ℝ) ^ (-(κ / 2)) < (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n - 2) := by
      have h1 : 8 * (2 : ℝ) ^ (n - 2) + 1 ≤ (q : ℝ) ^ (κ / 2) := by
        have ha : A_u ^ (κ / 2) ≤ (q : ℝ) ^ (κ / 2) :=
          Real.rpow_le_rpow (by positivity) (le_of_lt hq_Au) (by positivity)
        have hb : A_u ^ (κ / 2) = 8 * (2 : ℝ) ^ (n - 2) + 1 := by
          dsimp only [A_u]; rw [← Real.rpow_mul (by positivity)]
          have : (2 / κ) * (κ / 2) = 1 := by field_simp
          rw [this, Real.rpow_one]
        linarith [ha, hb]
      rw [Real.rpow_neg (le_of_lt hqpos), h12, ← div_eq_mul_inv,
        inv_lt_comm₀ (Real.rpow_pos_of_pos hqpos _) (div_pos (by norm_num) (pow_pos (by norm_num) _))]
      have hsimp : ((1 / 8 : ℝ) / (2 : ℝ) ^ (n - 2))⁻¹ = 8 * (2 : ℝ) ^ (n - 2) := by field_simp
      linarith [h1, hsimp]
    have hbad_small : (2 : ℝ) ^ (n - 1) / (100 * (10 : ℝ) ^ n) < (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n - 2) := by
      rw [h12, ← div_eq_mul_inv,
        div_lt_div_iff₀ (mul_pos (by norm_num) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)]
      have hpow : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 2) ≤ (4 : ℝ) ^ n := by
        have h1 : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (2 * n - 3) := by
          rw [← pow_add]; congr 1; omega
        rw [h1, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul]]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h4_le_10 : (4 : ℝ) ^ n ≤ (10 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have h10_pos : (0 : ℝ) < (10 : ℝ) ^ n := pow_pos (by norm_num) n
      linarith [hpow, h4_le_10, h10_pos]
    have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n - 2) := pow_pos (by norm_num) _
    linarith [hq_small, hbad_small, hpos2]
  have hstrict := mul_lt_mul_of_pos_left hupper_lt hK_pos
  linarith [hSI_lower, hSI_upper, hstrict]

end LauretLinowitz.Proofs
