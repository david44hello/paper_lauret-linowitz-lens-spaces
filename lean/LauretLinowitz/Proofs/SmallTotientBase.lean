module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import LauretLinowitz.Proofs.Residues
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Section 3 Base Proofs: Totient ≤ 8 Enumeration, `φ(q) ≤ 6` Rigidity, and `q = 16, 20` Sharpness

Proves:
- `isometric_imp_coordMult_shift` and `isometric_of_coordMult_shift`: two tuples in `Ω(n, q)`
  are isometric iff their unsigned multiplicity functions differ by multiplication by a unit.
- `sec_3_totient_le_8_enum_proved`: exact enumeration of the 18 positive integers with `φ(q) ≤ 8`.
- `sec_3_1_totient_le_6_proved`: unified all-dimension spectral uniqueness for all 13 orders
  with `φ(q) ≤ 6`.
- `thm_1_2_sharp_q16_proved` and `thm_1_2_sharp_q20_proved`: exact non-isometry and three-line
  cubic-factorization isospectrality at `q = 16` and `q = 20` (`n = 5`).
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz

/-! ### 1. Multiplicity-orbit characterization of lens-space isometry -/

lemma coordMult_neg {n q : ℕ} (s : Omega n q) (a : (ZMod q)ˣ) :
    coordMult s (-a) = coordMult s a := by
  unfold coordMult
  congr 1; ext j
  simp [neg_neg, or_comm]

lemma isometric_imp_coordMult_shift {n q : ℕ} {s t : Omega n q} (hiso : Isometric s t) :
    ∃ c : (ZMod q)ˣ, ∀ a : (ZMod q)ˣ, coordMult t (c * a) = coordMult s a := by
  rcases hiso with ⟨σ, ε, c, h⟩
  refine ⟨c, fun a => ?_⟩
  unfold coordMult
  refine Finset.card_bij (fun j _ => σ⁻¹ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hσ := h (σ⁻¹ j)
    have hinv : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
    rw [hinv] at hσ
    rw [hσ] at hj
    cases hε : ε (σ⁻¹ j)
    · simp only [hε, signUnit, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hj
      rcases hj with h1 | h2
      · right
        have : c * s (σ⁻¹ j) = c * (-a) := by
          calc c * s (σ⁻¹ j) = -(-(c * s (σ⁻¹ j))) := (neg_neg _).symm
            _ = -(c * a) := by rw [h1]
            _ = c * (-a) := (mul_neg c a).symm
        exact mul_left_cancel this
      · left
        have : c * s (σ⁻¹ j) = c * a := by
          calc c * s (σ⁻¹ j) = -(-(c * s (σ⁻¹ j))) := (neg_neg _).symm
            _ = -(-(c * a)) := by rw [h2]
            _ = c * a := neg_neg _
        exact mul_left_cancel this
    · simp only [hε, signUnit, ↓reduceIte, one_mul] at hj
      rcases hj with h1 | h2
      · left; exact mul_left_cancel h1
      · right
        rw [← mul_neg] at h2
        exact mul_left_cancel h2
  · intro j₁ _ j₂ _ heq
    exact σ⁻¹.injective heq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨σ k, ?_, by simp [Equiv.Perm.inv_def]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h k]
    cases hε : ε k
    · simp only [signUnit, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      rcases hk with h1 | h2
      · right; rw [h1]
      · left; rw [h2, mul_neg, neg_neg]
    · simp only [signUnit, ↓reduceIte, one_mul]
      rcases hk with h1 | h2
      · left; rw [h1]
      · right; rw [h2, mul_neg]

/-- Two tuples in `Ω(n, q)` are isometric iff their unsigned multiplicity functions agree up to
multiplication by a single unit `c ∈ (ℤ / qℤ)ˣ`. -/
theorem isometric_of_coordMult_shift {n q : ℕ} [NeZero q] {s t : Omega n q}
    (c : (ZMod q)ˣ) (h : ∀ a : (ZMod q)ˣ, coordMult t (c * a) = coordMult s a) :
    Isometric s t := by
  classical
  let key : (ZMod q)ˣ → Finset (ZMod q)ˣ := fun a => {a, -a}
  let fiberS : Finset (ZMod q)ˣ → Finset (Fin n) := fun K =>
    Finset.univ.filter fun j => key (s j) = K
  let fiberT : Finset (ZMod q)ˣ → Finset (Fin n) := fun K =>
    Finset.univ.filter fun j => key (c⁻¹ * t j) = K
  have hcard : ∀ K : Finset (ZMod q)ˣ, (fiberS K).card = (fiberT K).card := by
    intro K
    by_cases hne : (fiberS K).Nonempty
    · rcases hne with ⟨j₀, hj₀⟩
      simp only [fiberS, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
      have hS : fiberS K = Finset.univ.filter fun j : Fin n => s j = s j₀ ∨ s j = -s j₀ := by
        ext j
        simp only [fiberS, Finset.mem_filter, Finset.mem_univ, true_and, ← hj₀, key]
        constructor
        · intro heq
          have hmem : s j ∈ ({s j₀, -s j₀} : Finset (ZMod q)ˣ) := by
            rw [← heq]; simp
          simpa using hmem
        · rintro (hpos | hneg)
          · rw [hpos]
          · rw [hneg, neg_neg]; exact Finset.pair_comm _ _
      have hT : fiberT K = Finset.univ.filter fun j : Fin n => t j = c * s j₀ ∨ t j = -(c * s j₀) := by
        ext j
        simp only [fiberT, Finset.mem_filter, Finset.mem_univ, true_and, ← hj₀, key]
        constructor
        · intro heq
          have hmem : c⁻¹ * t j ∈ ({s j₀, -s j₀} : Finset (ZMod q)ˣ) := by
            rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · left; calc t j = c * (c⁻¹ * t j) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
              _ = c * s j₀ := by rw [h1]
          · right; calc t j = c * (c⁻¹ * t j) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
              _ = c * (-s j₀) := by rw [h2]
              _ = -(c * s j₀) := mul_neg _ _
        · rintro (h1 | h2)
          · have : c⁻¹ * t j = s j₀ := by rw [h1, ← mul_assoc, inv_mul_cancel, one_mul]
            rw [this]
          · have : c⁻¹ * t j = -s j₀ := by rw [h2, mul_neg, ← mul_assoc, inv_mul_cancel, one_mul]
            rw [this, neg_neg]; exact Finset.pair_comm _ _
      rw [hS, hT]
      exact (h (s j₀)).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      symm
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [fiberT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hpos : 0 < coordMult t (c * (c⁻¹ * t j)) := by
        unfold coordMult
        refine Finset.card_pos.mpr ⟨j, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        left; rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [h (c⁻¹ * t j)] at hpos
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have himem : i ∈ fiberS K := by
        simp only [fiberS, Finset.mem_filter, Finset.mem_univ, true_and, ← hj, key]
        rcases hi with h1 | h2
        · rw [h1]
        · rw [h2, neg_neg]; exact Finset.pair_comm _ _
      rw [hne] at himem
      exact Finset.notMem_empty i himem
  let eFib : ∀ K : Finset (ZMod q)ˣ, {j : Fin n // j ∈ fiberS K} ≃ {j : Fin n // j ∈ fiberT K} :=
    fun K => Fintype.equivOfCardEq (by simp [hcard K])
  let eS : Fin n ≃ Σ K : Finset (ZMod q)ˣ, {j : Fin n // j ∈ fiberS K} :=
    { toFun := fun j => ⟨key (s j), ⟨j, by simp [fiberS]⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨K, ⟨j, hj⟩⟩ => by
        have hK : key (s j) = K := by simpa [fiberS] using hj
        subst hK; rfl }
  let eT : Fin n ≃ Σ K : Finset (ZMod q)ˣ, {j : Fin n // j ∈ fiberT K} :=
    { toFun := fun j => ⟨key (c⁻¹ * t j), ⟨j, by simp [fiberT]⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨K, ⟨j, hj⟩⟩ => by
        have hK : key (c⁻¹ * t j) = K := by simpa [fiberT] using hj
        subst hK; rfl }
  let σ : Equiv.Perm (Fin n) := (eS.trans (Equiv.sigmaCongrRight eFib)).trans eT.symm
  have hσ_key : ∀ j : Fin n, key (c⁻¹ * t (σ j)) = key (s j) := by
    intro j
    have hmem : (eFib (key (s j)) ⟨j, by simp [fiberS]⟩).1 ∈ fiberT (key (s j)) :=
      (eFib (key (s j)) ⟨j, by simp [fiberS]⟩).2
    simp only [fiberT, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  refine ⟨σ, fun j => decide (t (σ j) = c * s j), c, fun j => ?_⟩
  have hmem : c⁻¹ * t (σ j) ∈ ({s j, -s j} : Finset (ZMod q)ˣ) := by
    have hk := hσ_key j
    have : c⁻¹ * t (σ j) ∈ key (c⁻¹ * t (σ j)) := by simp [key]
    rw [hk] at this
    exact this
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  by_cases hpos : t (σ j) = c * s j
  · simp [hpos, signUnit]
  · simp only [hpos, decide_false, signUnit, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    rcases hmem with h1 | h2
    · exfalso; apply hpos
      calc t (σ j) = c * (c⁻¹ * t (σ j)) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = c * s j := by rw [h1]
    · calc t (σ j) = c * (c⁻¹ * t (σ j)) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = c * (-s j) := by rw [h2]
        _ = -(c * s j) := mul_neg _ _

/-! ### 2. Exact enumeration of the 18 positive integers with `φ(q) ≤ 8` -/

lemma prime_le_seven_of_totient_le_eight {q p : ℕ} (hq : 1 ≤ q) (hphi : Nat.totient q ≤ 8)
    (hp : Nat.Prime p) (hdvd : p ∣ q) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hpdvd : Nat.totient p ∣ Nat.totient q := Nat.totient_dvd_of_dvd hdvd
  have hqpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hple : p - 1 ≤ 8 := by
    have h1 : Nat.totient p ≤ Nat.totient q := Nat.le_of_dvd hqpos hpdvd
    rw [Nat.totient_prime hp] at h1
    omega
  have hp2 : 2 ≤ p := hp.two_le
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exfalso; exact (by decide : ¬ Nat.Prime 6) hp
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exfalso; exact (by decide : ¬ Nat.Prime 8) hp
  · exfalso; exact (by decide : ¬ Nat.Prime 9) hp

private lemma smooth7_rep : ∀ q : ℕ, 1 ≤ q →
    (∀ p : ℕ, Nat.Prime p → p ∣ q → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) →
    ∃ a b c d : ℕ, q = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hpf
    by_cases h1 : q = 1
    · exact ⟨0, 0, 0, 0, by simp [h1]⟩
    · have hp : q.minFac.Prime := Nat.minFac_prime h1
      have hdvd : q.minFac ∣ q := Nat.minFac_dvd q
      have hdiv_pos : 1 ≤ q / q.minFac := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hdiv_lt : q / q.minFac < q := Nat.div_lt_self (by omega) hp.one_lt
      have hdiv_pf : ∀ r : ℕ, Nat.Prime r → r ∣ q / q.minFac → r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 :=
        fun r hr hdiv => hpf r hr (dvd_trans hdiv (Nat.div_dvd_of_dvd hdvd))
      obtain ⟨a, b, c, d, hrep⟩ := ih (q / q.minFac) hdiv_lt hdiv_pos hdiv_pf
      have hq_eq : q = q.minFac * (q / q.minFac) := (Nat.mul_div_cancel' hdvd).symm
      rw [hrep] at hq_eq
      rcases hpf q.minFac hp hdvd with hp2 | hp3 | hp5 | hp7
      · exact ⟨a + 1, b, c, d, by rw [hq_eq, hp2, pow_succ]; ring⟩
      · exact ⟨a, b + 1, c, d, by rw [hq_eq, hp3, pow_succ]; ring⟩
      · exact ⟨a, b, c + 1, d, by rw [hq_eq, hp5, pow_succ]; ring⟩
      · exact ⟨a, b, c, d + 1, by rw [hq_eq, hp7, pow_succ]; ring⟩

private def phiPow (p k : ℕ) : ℕ :=
  if k = 0 then 1 else p ^ (k - 1) * (p - 1)

private lemma totient_prime_pow_eq (p k : ℕ) (hp : p.Prime) :
    Nat.totient (p ^ k) = phiPow p k := by
  cases k with
  | zero => simp [phiPow]
  | succ k => simp [phiPow, Nat.totient_prime_pow hp (Nat.succ_pos k)]

theorem sec_3_totient_le_8_enum_proved :
    totientLeEightSet.card = 18 ∧
    ∀ q : ℕ, 1 ≤ q → (Nat.totient q ≤ 8 ↔ q ∈ totientLeEightSet) := by
  refine ⟨by decide, fun q hq => ?_⟩
  constructor
  · intro hphi
    obtain ⟨a, b, c, d, hq_prod⟩ := smooth7_rep q hq (fun p hp hdvd =>
      prime_le_seven_of_totient_le_eight hq hphi hp hdvd)
    have hqpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have hnot_dvd : ∀ m : ℕ, 8 < Nat.totient m → ¬ m ∣ q := by
      intro m hm hdiv
      have := Nat.le_of_dvd hqpos (Nat.totient_dvd_of_dvd hdiv)
      omega
    have ha : a < 5 := by
      by_contra hge; push Not at hge
      apply hnot_dvd 32 (by decide)
      rw [hq_prod]
      exact dvd_trans (Nat.pow_dvd_pow 2 hge)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have hb : b < 3 := by
      by_contra hge; push Not at hge
      apply hnot_dvd 27 (by decide)
      rw [hq_prod]
      exact dvd_trans (Nat.pow_dvd_pow 3 hge)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have hc : c < 2 := by
      by_contra hge; push Not at hge
      apply hnot_dvd 25 (by decide)
      rw [hq_prod]
      exact dvd_trans (Nat.pow_dvd_pow 5 hge)
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have hd : d < 2 := by
      by_contra hge; push Not at hge
      apply hnot_dvd 49 (by decide)
      rw [hq_prod]
      exact dvd_trans (Nat.pow_dvd_pow 7 hge)
        (dvd_mul_left _ _)
    have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by decide)
    have hcop235 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
      Nat.Coprime.mul_left (Nat.Coprime.pow a c (by decide)) (Nat.Coprime.pow b c (by decide))
    have hcop2357 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) :=
      Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.pow a d (by decide)) (Nat.Coprime.pow b d (by decide)))
        (Nat.Coprime.pow c d (by decide))
    have hphi_eq : Nat.totient q = phiPow 2 a * phiPow 3 b * phiPow 5 c * phiPow 7 d := by
      rw [hq_prod, Nat.totient_mul hcop2357, Nat.totient_mul hcop235, Nat.totient_mul hcop23,
          totient_prime_pow_eq 2 a (by decide), totient_prime_pow_eq 3 b (by decide),
          totient_prime_pow_eq 5 c (by decide), totient_prime_pow_eq 7 d (by decide)]
    rw [hphi_eq] at hphi
    rw [hq_prod]
    have hdec : ∀ (a : Fin 5) (b : Fin 3) (c : Fin 2) (d : Fin 2),
        phiPow 2 a.val * phiPow 3 b.val * phiPow 5 c.val * phiPow 7 d.val ≤ 8 →
        2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ d.val ∈ totientLeEightSet := by decide
    exact hdec ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hphi
  · intro hmem
    have hdec : ∀ d ∈ totientLeEightSet, Nat.totient d ≤ 8 := by decide
    exact hdec q hmem

/-! ### 3. Section 3.1: Unified proof for all 13 orders with `φ(q) ≤ 6` -/

lemma rigid_of_q0_le_one (q : ℕ)
    (hunits : ∀ u : (ZMod q)ˣ, u = 1 ∨ u = -1)
    (n : ℕ) (s t : Omega n q) : Isometric s t := by
  refine ⟨1, fun j => decide (t j = s j), 1, fun j => ?_⟩
  simp only [Equiv.Perm.coe_one, id_eq, mul_one]
  rcases hunits (t j * (s j)⁻¹) with h1 | h2
  · have heq : t j = s j := by
      calc t j = (t j * (s j)⁻¹) * s j := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = 1 * s j := by rw [h1]
        _ = s j := one_mul _
    simp [heq, signUnit]
  · by_cases heq : t j = s j
    · simp [heq, signUnit]
    · simp only [heq, decide_false, signUnit, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      calc t j = (t j * (s j)⁻¹) * s j := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = (-1) * s j := by rw [h2]
        _ = -s j := by simp

lemma rigid_of_q0_eq_two (q : ℕ) [NeZero q] (hq : 3 ≤ q) (r : (ZMod q)ˣ)
    (hr : r ≠ 1 ∧ r ≠ -1)
    (hcover : ∀ u : (ZMod q)ˣ, u = 1 ∨ u = -1 ∨ u = r ∨ u = -r)
    (hsq : r * r = 1 ∨ r * r = -1)
    (n : ℕ) (hn : 1 ≤ n) (s t : Omega n q) (hiso : Isospectral s t) : Isometric s t := by
  have hM : maxMult s = maxMult t := (lem_2_1_invariants_proved n q hn hq s t hiso).1
  have hsum : ∀ u : Omega n q, coordMult u 1 + coordMult u r = n := by
    intro u
    unfold coordMult
    rw [← Finset.card_union_of_disjoint]
    · have hun : (Finset.univ.filter fun j : Fin n => u j = 1 ∨ u j = -1) ∪
          (Finset.univ.filter fun j : Fin n => u j = r ∨ u j = -r) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hcover (u j) with h1 | h1 | h1 | h1 <;> simp [h1]
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hr.1 (h2.symm.trans h1)
      · exact hr.2 (neg_eq_iff_eq_neg.mp (h2.symm.trans h1))
      · exact hr.2 (h2.symm.trans h1)
      · exact hr.1 (neg_injective (h2.symm.trans h1))
  have hmax : ∀ u : Omega n q, maxMult u = max (coordMult u 1) (coordMult u r) := by
    intro u
    apply le_antisymm
    · apply Finset.sup_le; intro j _
      rcases hcover (u j) with h1 | h1 | h1 | h1
      · rw [h1]; exact le_max_left _ _
      · rw [h1, coordMult_neg]; exact le_max_left _ _
      · rw [h1]; exact le_max_right _ _
      · rw [h1, coordMult_neg]; exact le_max_right _ _
    · exact max_le (coordMult_le_maxMult u 1) (coordMult_le_maxMult u r)
  have hs_sum := hsum s
  have ht_sum := hsum t
  rw [hmax s, hmax t] at hM
  have hcases : (coordMult t 1 = coordMult s 1 ∧ coordMult t r = coordMult s r) ∨
      (coordMult t r = coordMult s 1 ∧ coordMult t 1 = coordMult s r) := by
    omega
  rcases hcases with ⟨h1, hr'⟩ | ⟨h1, hr'⟩
  · refine isometric_of_coordMult_shift 1 fun a => ?_
    rw [one_mul]
    rcases hcover a with rfl | rfl | rfl | rfl
    · exact h1
    · rw [coordMult_neg, coordMult_neg]; exact h1
    · exact hr'
    · rw [coordMult_neg, coordMult_neg]; exact hr'
  · refine isometric_of_coordMult_shift r fun a => ?_
    rcases hcover a with rfl | rfl | rfl | rfl
    · rw [mul_one]; exact h1
    · rw [mul_neg, mul_one, coordMult_neg, coordMult_neg]; exact h1
    · rcases hsq with hsq1 | hsq2
      · rw [hsq1]; exact hr'
      · rw [hsq2, coordMult_neg]; exact hr'
    · rw [mul_neg, coordMult_neg, coordMult_neg]
      rcases hsq with hsq1 | hsq2
      · rw [hsq1]; exact hr'
      · rw [hsq2, coordMult_neg]; exact hr'

/-- Unified `q_0 = 3` (`G_q = ⟨r⟩ ≅ C_3`) proof for `q ∈ {7, 9, 14, 18}`. -/
lemma rigid_of_q0_eq_three (q : ℕ) [NeZero q] (hq : 3 ≤ q) (r : (ZMod q)ˣ)
    (hord : r * r * r = 1 ∨ r * r * r = -1)
    (hr_dist : r ≠ 1 ∧ r ≠ -1 ∧ r * r ≠ 1 ∧ r * r ≠ -1 ∧ r ≠ r * r ∧ r ≠ -(r * r))
    (hcover : ∀ u : (ZMod q)ˣ, u = 1 ∨ u = -1 ∨ u = r ∨ u = -r ∨ u = r * r ∨ u = -(r * r))
    (hcos_lt :
      0 < Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((r : ZMod q).val : ℝ) / (q : ℝ)) ∧
      Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((r : ZMod q).val : ℝ) / (q : ℝ)) <
      Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * (((r * r : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))
    (n : ℕ) (hn : 1 ≤ n) (s t : Omega n q) (hiso : Isospectral s t) : Isometric s t := by
  set α : ℝ := Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((r : ZMod q).val : ℝ) / (q : ℝ))
  set β : ℝ := Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * (((r * r : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ))
  have hα : 0 < α := hcos_lt.1
  have hαβ : α < β := hcos_lt.2
  have hβ : 0 < β := lt_trans hα hαβ
  have hratio : 1 < β / α := (one_lt_div hα).mpr hαβ
  have hcos_neg : ∀ u : (ZMod q)ˣ,
      Real.cos (2 * Real.pi * (((-u : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) := by
    intro u
    have hq0 : q ≠ 0 := NeZero.ne q
    have h1 := xi_add_xi_neg q (((u : ZMod q).val : ℕ) : ℤ)
    have h2 := xi_add_xi_neg q ((((-u : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ)
    have hxi1 : xi q ((((-u : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) =
        xi q (-(((u : ZMod q).val : ℕ) : ℤ)) := by
      apply xi_eq_of_zmod_eq q hq0; simp
    have hxi2 : xi q (-((((-u : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ)) =
        xi q (((u : ZMod q).val : ℕ) : ℤ) := by
      apply xi_eq_of_zmod_eq q hq0; simp
    rw [hxi1, hxi2, add_comm] at h2
    have heqC : (2 : ℂ) * (Real.cos (2 * Real.pi * (((-u : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) : ℂ) =
        (2 : ℂ) * (Real.cos (2 * Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) : ℂ) := by
      simpa [Int.cast_natCast] using h2.symm.trans h1
    have heqR : 2 * Real.cos (2 * Real.pi * (((-u : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
        2 * Real.cos (2 * Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) := by exact_mod_cast heqC
    linarith
  have hnorm : ∀ u : Omega n q, ∃ u' : Omega n q, Isometric u u' ∧ coordMult u' 1 = maxMult u' := by
    intro u
    have hmax : maxMult u = max (coordMult u 1) (max (coordMult u r) (coordMult u (r * r))) := by
      apply le_antisymm
      · apply Finset.sup_le; intro j _
        rcases hcover (u j) with h1 | h1 | h1 | h1 | h1 | h1
        · rw [h1]; exact le_max_left _ _
        · rw [h1, coordMult_neg]; exact le_max_left _ _
        · rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        · rw [h1, coordMult_neg]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        · rw [h1]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        · rw [h1, coordMult_neg]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · exact max_le (coordMult_le_maxMult u 1)
          (max_le (coordMult_le_maxMult u r) (coordMult_le_maxMult u (r * r)))
    have hpick : ∃ c : (ZMod q)ˣ, coordMult u c = maxMult u := by
      rw [hmax]
      by_cases h1 : coordMult u 1 ≥ max (coordMult u r) (coordMult u (r * r))
      · exact ⟨1, by omega⟩
      · by_cases h2 : coordMult u r ≥ coordMult u (r * r)
        · exact ⟨r, by omega⟩
        · exact ⟨r * r, by omega⟩
    rcases hpick with ⟨c, hc⟩
    let u' : Omega n q := fun j => c⁻¹ * u j
    have hiso' : Isometric u u' := ⟨1, fun _ => true, c⁻¹, fun j => by simp [u', signUnit]⟩
    have hcm : coordMult u' 1 = coordMult u c := by
      unfold coordMult; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, u']
      constructor
      · rintro (h1 | h2)
        · left; calc u j = c * (c⁻¹ * u j) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
            _ = c := by rw [h1, mul_one]
        · right; calc u j = c * (c⁻¹ * u j) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
            _ = -c := by rw [h2, mul_neg, mul_one]
      · rintro (h1 | h2)
        · left; rw [h1, inv_mul_cancel]
        · right; rw [h2, mul_neg, inv_mul_cancel]
    have hM' : maxMult u' = maxMult u :=
      (lem_2_1_invariants_proved n q hn hq u' u (isometric_imp_isospectral u' u ((isometric_equivalence n q).symm hiso'))).1
    exact ⟨u', hiso', by rw [hcm, hc, hM']⟩
  have hC_formula : ∀ u : Omega n q,
      coordMult u 1 + coordMult u r + coordMult u (r * r) = n ∧
      (coordMult u 1 = maxMult u →
        leadingLaurentCoeff q u =
          α⁻¹ ^ coordMult u r * β⁻¹ ^ coordMult u (r * r) +
          (if coordMult u r = maxMult u then α⁻¹ ^ coordMult u (r * r) * β⁻¹ ^ coordMult u 1 else 0) +
          (if coordMult u (r * r) = maxMult u then α⁻¹ ^ coordMult u 1 * β⁻¹ ^ coordMult u r else 0)) := by
    intro u
    have hdisj : ∀ x y : (ZMod q)ˣ, x ≠ y → x ≠ -y →
        Disjoint (Finset.univ.filter fun j : Fin n => u j = x ∨ u j = -x)
                 (Finset.univ.filter fun j : Fin n => u j = y ∨ u j = -y) := by
      intro x y h1 h2
      rw [Finset.disjoint_filter]; intro j _ hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact h1 (hx.symm.trans hy)
      · exact h2 (hx.symm.trans hy)
      · exact h2 (neg_eq_iff_eq_neg.mp (hx.symm.trans hy))
      · exact h1 (neg_injective (hx.symm.trans hy))
    have d12 := hdisj 1 r hr_dist.1.symm (fun h => hr_dist.2.1 (neg_eq_iff_eq_neg.mp h.symm))
    have d13 := hdisj 1 (r * r) hr_dist.2.2.1.symm (fun h => hr_dist.2.2.2.1 (neg_eq_iff_eq_neg.mp h.symm))
    have d23 := hdisj r (r * r) hr_dist.2.2.2.2.1 hr_dist.2.2.2.2.2
    have hsum : coordMult u 1 + coordMult u r + coordMult u (r * r) = n := by
      unfold coordMult
      rw [← Finset.card_union_of_disjoint d12,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩)]
      have hun : (Finset.univ.filter fun j : Fin n => u j = 1 ∨ u j = -1) ∪
          (Finset.univ.filter fun j : Fin n => u j = r ∨ u j = -r) ∪
          (Finset.univ.filter fun j : Fin n => u j = r * r ∨ u j = -(r * r)) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hcover (u j) with h1 | h1 | h1 | h1 | h1 | h1 <;> simp [h1]
      rw [hun, Finset.card_univ, Fintype.card_fin]
    refine ⟨hsum, fun hmax1 => ?_⟩
    have hprod_eval : ∀ h g : (ZMod q)ˣ, h * g = 1 ∨ h * g = -1 →
        (∏ i ∈ Finset.univ.filter (fun j : Fin n => h * u j ≠ 1 ∧ h * u j ≠ -1),
          (Real.cos (2 * Real.pi / (q : ℝ)) -
           Real.cos (2 * Real.pi * (((h * u i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹) =
        α⁻¹ ^ (coordMult u (g * r)) * β⁻¹ ^ (coordMult u (g * (r * r))) := by
      intro h g hg
      have hdisj_g : Disjoint
          (Finset.univ.filter fun j : Fin n => u j = g * r ∨ u j = -(g * r))
          (Finset.univ.filter fun j : Fin n => u j = g * (r * r) ∨ u j = -(g * (r * r))) :=
        hdisj (g * r) (g * (r * r))
          (fun h0 => hr_dist.2.2.2.2.1 (mul_left_cancel h0))
          (fun h0 => hr_dist.2.2.2.2.2 (mul_left_cancel (by rwa [← mul_neg] at h0)))
      have hsplit : (Finset.univ.filter fun j : Fin n => h * u j ≠ 1 ∧ h * u j ≠ -1) =
          (Finset.univ.filter fun j : Fin n => u j = g * r ∨ u j = -(g * r)) ∪
          (Finset.univ.filter fun j : Fin n => u j = g * (r * r) ∨ u j = -(g * (r * r))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hgw : ∃ w : (ZMod q)ˣ, u j = g * w := ⟨g⁻¹ * u j, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
        rcases hgw with ⟨w, hw⟩
        rw [hw, ← mul_assoc]
        have hnr1 : -r ≠ 1 := fun h0 => hr_dist.2.1 (neg_eq_iff_eq_neg.mp h0)
        have hnr2 : -r ≠ -1 := fun h0 => hr_dist.1 (neg_injective h0)
        have hnr21 : -(r * r) ≠ 1 := fun h0 => hr_dist.2.2.2.1 (neg_eq_iff_eq_neg.mp h0)
        have hnr22 : -(r * r) ≠ -1 := fun h0 => hr_dist.2.2.1 (neg_injective h0)
        have hcancel : ∀ a b : (ZMod q)ˣ, (g * a = g * b ↔ a = b) :=
          fun a b => ⟨mul_left_cancel, fun h0 => by rw [h0]⟩
        have hcancel_neg : ∀ a b : (ZMod q)ˣ, (g * a = -(g * b) ↔ a = -b) :=
          fun a b => by rw [← mul_neg]; exact hcancel a (-b)
        simp only [hcancel, hcancel_neg]
        have h1ne_r : (1 : (ZMod q)ˣ) ≠ r := hr_dist.1.symm
        have h1ne_nr : (1 : (ZMod q)ˣ) ≠ -r := fun h0 => hr_dist.2.1 (neg_eq_iff_eq_neg.mp h0.symm)
        have h1ne_r2 : (1 : (ZMod q)ˣ) ≠ r * r := hr_dist.2.2.1.symm
        have h1ne_nr2 : (1 : (ZMod q)ˣ) ≠ -(r * r) := fun h0 => hr_dist.2.2.2.1 (neg_eq_iff_eq_neg.mp h0.symm)
        have hm1ne_r : (-1 : (ZMod q)ˣ) ≠ r := hr_dist.2.1.symm
        have hm1ne_nr : (-1 : (ZMod q)ˣ) ≠ -r := fun h0 => hr_dist.1 (neg_injective h0.symm)
        have hm1ne_r2 : (-1 : (ZMod q)ˣ) ≠ r * r := hr_dist.2.2.2.1.symm
        have hm1ne_nr2 : (-1 : (ZMod q)ˣ) ≠ -(r * r) := fun h0 => hr_dist.2.2.1 (neg_injective h0.symm)
        rcases hg with h1 | h1 <;> rcases hcover w with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [h1, hr_dist.1, hr_dist.2.1, hr_dist.2.2.1, hr_dist.2.2.2.1,
            hnr1, hnr2, hnr21, hnr22, h1ne_r, h1ne_nr, h1ne_r2, h1ne_nr2,
            hm1ne_r, hm1ne_nr, hm1ne_r2, hm1ne_nr2]
      rw [hsplit, Finset.prod_union hdisj_g]
      have hprod1 : (∏ i ∈ Finset.univ.filter (fun j : Fin n => u j = g * r ∨ u j = -(g * r)),
          (Real.cos (2 * Real.pi / (q : ℝ)) -
           Real.cos (2 * Real.pi * (((h * u i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹) =
          α⁻¹ ^ (coordMult u (g * r)) := by
        have hcon : ∀ i ∈ Finset.univ.filter (fun j : Fin n => u j = g * r ∨ u j = -(g * r)),
            (Real.cos (2 * Real.pi / (q : ℝ)) -
             Real.cos (2 * Real.pi * (((h * u i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹ = α⁻¹ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases hi with h1 | h1 <;> rw [h1] <;> rcases hg with hg1 | hg1
          · rw [← mul_assoc, hg1, one_mul]
          · rw [← mul_assoc, hg1, neg_mul, one_mul, hcos_neg]
          · rw [mul_neg, ← mul_assoc, hg1, one_mul, hcos_neg]
          · rw [mul_neg, ← mul_assoc, hg1, neg_mul, one_mul, neg_neg]
        rw [Finset.prod_congr rfl hcon, Finset.prod_const]; rfl
      have hprod2 : (∏ i ∈ Finset.univ.filter (fun j : Fin n => u j = g * (r * r) ∨ u j = -(g * (r * r))),
          (Real.cos (2 * Real.pi / (q : ℝ)) -
           Real.cos (2 * Real.pi * (((h * u i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹) =
          β⁻¹ ^ (coordMult u (g * (r * r))) := by
        have hcon : ∀ i ∈ Finset.univ.filter (fun j : Fin n => u j = g * (r * r) ∨ u j = -(g * (r * r))),
            (Real.cos (2 * Real.pi / (q : ℝ)) -
             Real.cos (2 * Real.pi * (((h * u i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹ = β⁻¹ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases hi with h1 | h1 <;> rw [h1] <;> rcases hg with hg1 | hg1
          · rw [← mul_assoc, hg1, one_mul]
          · rw [← mul_assoc, hg1, neg_mul, one_mul, hcos_neg]
          · rw [mul_neg, ← mul_assoc, hg1, one_mul, hcos_neg]
          · rw [mul_neg, ← mul_assoc, hg1, neg_mul, one_mul, neg_neg]
        rw [Finset.prod_congr rfl hcon, Finset.prod_const]; rfl
      rw [hprod1, hprod2]
    have h6 : (Finset.univ : Finset (ZMod q)ˣ) = {1, -1, r⁻¹, -r⁻¹, (r * r)⁻¹, -(r * r)⁻¹} := by
      ext h; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hcover h⁻¹ with h1 | h1 | h1 | h1 | h1 | h1
      · left; exact inv_eq_one.mp h1
      · right; left; exact (inv_eq_iff_eq_inv.mp h1).trans (by simp)
      · right; right; left; exact inv_eq_iff_eq_inv.mp h1
      · right; right; right; left; exact (inv_eq_iff_eq_inv.mp h1).trans (by simp)
      · right; right; right; right; left; exact inv_eq_iff_eq_inv.mp h1
      · right; right; right; right; right; exact (inv_eq_iff_eq_inv.mp h1).trans (by simp)
    have h1ne : (1 : (ZMod q)ˣ) ≠ -1 := fun h => zmod_one_ne_neg_one q hq (congrArg Units.val h)
    have hpair_d : ∀ x y : (ZMod q)ˣ, x ≠ y → x ≠ -y →
        x⁻¹ ≠ y⁻¹ ∧ x⁻¹ ≠ -(y⁻¹) ∧ -(x⁻¹) ≠ y⁻¹ ∧ -(x⁻¹) ≠ -(y⁻¹) := by
      intro x y h1 h2
      refine ⟨fun h => h1 (inv_injective h),
        fun h => h2 (inv_injective (by rwa [inv_neg])),
        fun h => h2 (inv_injective (by rw [inv_neg]; exact neg_eq_iff_eq_neg.mp h)),
        fun h => h1 (inv_injective (neg_injective h))⟩
    have hself_d : ∀ x : (ZMod q)ˣ, x⁻¹ ≠ -(x⁻¹) := fun x h =>
      h1ne (mul_left_cancel (a := x⁻¹) (by rw [mul_one, mul_neg, mul_one]; exact h))
    have p1r := hpair_d 1 r hr_dist.1.symm (fun h => hr_dist.2.1 (neg_eq_iff_eq_neg.mp h.symm))
    have p1r2 := hpair_d 1 (r * r) hr_dist.2.2.1.symm (fun h => hr_dist.2.2.2.1 (neg_eq_iff_eq_neg.mp h.symm))
    have prr2 := hpair_d r (r * r) hr_dist.2.2.2.2.1 hr_dist.2.2.2.2.2
    dsimp only [leadingLaurentCoeff]
    rw [Finset.sum_filter, h6]
    have hnd1 : (1 : (ZMod q)ˣ) ∉ ({-1, r⁻¹, -r⁻¹, (r * r)⁻¹, -(r * r)⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1ne, by simpa using p1r.1, by simpa using p1r.2.1,
             by simpa using p1r2.1, by simpa using p1r2.2.1⟩
    have hnd2 : (-1 : (ZMod q)ˣ) ∉ ({r⁻¹, -r⁻¹, (r * r)⁻¹, -(r * r)⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by simpa using p1r.2.2.1, by simpa using p1r.2.2.2,
             by simpa using p1r2.2.2.1, by simpa using p1r2.2.2.2⟩
    have hnd3 : r⁻¹ ∉ ({-r⁻¹, (r * r)⁻¹, -(r * r)⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hself_d r, prr2.1, prr2.2.1⟩
    have hnd4 : -r⁻¹ ∉ ({(r * r)⁻¹, -(r * r)⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨prr2.2.2.1, prr2.2.2.2⟩
    have hnd5 : (r * r)⁻¹ ∉ ({-(r * r)⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_singleton]
      exact hself_d (r * r)
    rw [Finset.sum_insert hnd1, Finset.sum_insert hnd2, Finset.sum_insert hnd3,
        Finset.sum_insert hnd4, Finset.sum_insert hnd5, Finset.sum_singleton]
    have hp1 := hprod_eval 1 1 (Or.inl (mul_one 1))
    have hpm1 := hprod_eval (-1) 1 (Or.inr (by simp))
    have hpr := hprod_eval r⁻¹ r (Or.inl (inv_mul_cancel r))
    have hpmr := hprod_eval (-r⁻¹) r (Or.inr (by simp))
    have hpr2 := hprod_eval (r * r)⁻¹ (r * r) (Or.inl (inv_mul_cancel (r * r)))
    have hpmr2 := hprod_eval (-(r * r)⁻¹) (r * r) (Or.inr (by simp))
    have hcm_r3 : coordMult u (r * (r * r)) = coordMult u 1 := by
      have : r * (r * r) = 1 ∨ r * (r * r) = -1 := by simpa [mul_assoc] using hord
      rcases this with h1 | h1
      · rw [h1]
      · rw [h1]; exact coordMult_neg u 1
    have hcm_r3' : coordMult u (r * r * r) = coordMult u 1 := by
      rcases hord with h1 | h1
      · rw [h1]
      · rw [h1]; exact coordMult_neg u 1
    have hcm_r4 : coordMult u (r * r * (r * r)) = coordMult u r := by
      have : r * r * (r * r) = (r * r * r) * r := by group
      rw [this]
      rcases hord with h1 | h1 <;> rw [h1]
      · rw [one_mul]
      · rw [neg_mul, one_mul, coordMult_neg]
    simp only [one_mul] at hp1
    simp only [hp1, hpm1, hpr, hpmr, hpr2, hpmr2, inv_one, inv_neg, inv_inv, coordMult_neg,
      one_mul, hcm_r3, hcm_r3', hcm_r4, hmax1, ↓reduceIte]
    split_ifs <;> ring
  obtain ⟨s', hs'_iso, hs'_max⟩ := hnorm s
  obtain ⟨t', ht'_iso, ht'_max⟩ := hnorm t
  have hiso' : Isospectral s' t' := by
    intro z hz
    rw [← isometric_imp_isospectral s s' hs'_iso z hz, hiso z hz,
        isometric_imp_isospectral t t' ht'_iso z hz]
  have ⟨hM_eq, hC_eq, _⟩ := lem_2_1_invariants_proved n q hn hq s' t' hiso'
  set a := coordMult s' 1
  set b := coordMult s' r
  set c := coordMult s' (r * r)
  set a' := coordMult t' 1
  set b' := coordMult t' r
  set c' := coordMult t' (r * r)
  have haa' : a = a' := by rw [← hs'_max, ← ht'_max] at hM_eq; exact hM_eq
  have ⟨hsum_s, hCs⟩ := hC_formula s'
  have ⟨hsum_t, hCt⟩ := hC_formula t'
  have hCs' : leadingLaurentCoeff q s' =
      α⁻¹ ^ b * β⁻¹ ^ c + (if b = a then α⁻¹ ^ c * β⁻¹ ^ a else 0) +
      (if c = a then α⁻¹ ^ a * β⁻¹ ^ b else 0) := by
    have h1 := hCs hs'_max; rw [← hs'_max] at h1; exact h1
  have hCt' : leadingLaurentCoeff q t' =
      α⁻¹ ^ b' * β⁻¹ ^ c' + (if b' = a then α⁻¹ ^ c' * β⁻¹ ^ a else 0) +
      (if c' = a then α⁻¹ ^ a * β⁻¹ ^ b' else 0) := by
    have h1 := hCt ht'_max
    rw [← ht'_max] at h1
    change leadingLaurentCoeff q t' =
      α⁻¹ ^ b' * β⁻¹ ^ c' + (if b' = a' then α⁻¹ ^ c' * β⁻¹ ^ a' else 0) +
      (if c' = a' then α⁻¹ ^ a' * β⁻¹ ^ b' else 0) at h1
    rw [← haa'] at h1
    exact h1
  have hble : b ≤ a := by rw [hs'_max]; exact coordMult_le_maxMult s' r
  have hcle : c ≤ a := by rw [hs'_max]; exact coordMult_le_maxMult s' (r * r)
  have hb'le : b' ≤ a := by rw [haa', ht'_max]; exact coordMult_le_maxMult t' r
  have hc'le : c' ≤ a := by rw [haa', ht'_max]; exact coordMult_le_maxMult t' (r * r)
  have hshift_eq : ∀ g : (ZMod q)ˣ,
      coordMult t' g = a ∧ coordMult t' (g * r) = b ∧ coordMult t' (g * (r * r)) = c →
      Isometric s t := by
    intro g ⟨h0, h1, h2⟩
    have hs't' : Isometric s' t' := by
      refine isometric_of_coordMult_shift g fun u => ?_
      rcases hcover u with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [mul_one]; exact h0
      · rw [mul_neg, mul_one, coordMult_neg, coordMult_neg]; exact h0
      · exact h1
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h1
      · exact h2
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h2
    exact (isometric_equivalence n q).trans hs'_iso
      ((isometric_equivalence n q).trans hs't' ((isometric_equivalence n q).symm ht'_iso))
  have hmono : ∀ x y : ℕ, x + y = n - a →
      α⁻¹ ^ x * β⁻¹ ^ y = β⁻¹ ^ (n - a) * (β / α) ^ x := by
    intro x y hxy
    have hpow : β⁻¹ ^ (n - a) = β⁻¹ ^ x * β⁻¹ ^ y := by rw [← pow_add, hxy]
    rw [hpow, div_pow, inv_pow, inv_pow, inv_pow]
    field_simp [ne_of_gt hα, ne_of_gt hβ]
  by_cases hs3 : b = a ∧ c = a
  · exact hshift_eq 1 ⟨haa'.symm, by rw [one_mul]; change b' = b; omega, by rw [one_mul]; change c' = c; omega⟩
  by_cases ht3 : b' = a ∧ c' = a
  · exact hshift_eq 1 ⟨haa'.symm, by rw [one_mul]; change b' = b; omega, by rw [one_mul]; change c' = c; omega⟩
  have hcm_r3t : coordMult t' (r * (r * r)) = a' := by
    have : r * (r * r) = 1 ∨ r * (r * r) = -1 := by simpa [mul_assoc] using hord
    rcases this with h1 | h1
    · rw [h1]
    · rw [h1]; exact coordMult_neg t' 1
  have hcm_r3t' : coordMult t' (r * r * r) = a' := by
    rcases hord with h1 | h1
    · rw [h1]
    · rw [h1]; exact coordMult_neg t' 1
  have hcm_r4t : coordMult t' (r * r * (r * r)) = b' := by
    have : r * r * (r * r) = (r * r * r) * r := by group
    rw [this]
    rcases hord with h1 | h1 <;> rw [h1]
    · rw [one_mul]
    · rw [neg_mul, one_mul, coordMult_neg]
  by_cases hs2 : b = a ∨ c = a
  · by_cases ht2 : b' = a ∨ c' = a
    · rcases hs2 with hb | hc <;> rcases ht2 with hb' | hc'
      · exact hshift_eq 1 ⟨haa'.symm, by rw [one_mul]; change b' = b; omega, by rw [one_mul]; change c' = c; omega⟩
      · exact hshift_eq (r * r) ⟨by change c' = a; omega, by rw [hcm_r3t']; omega, by rw [hcm_r4t]; omega⟩
      · exact hshift_eq r ⟨by change b' = a; omega, by change c' = b; omega, by rw [hcm_r3t]; omega⟩
      · exact hshift_eq 1 ⟨haa'.symm, by rw [one_mul]; change b' = b; omega, by rw [one_mul]; change c' = c; omega⟩
    · push Not at ht2
      have hb'lt : b' < a := lt_of_le_of_ne hb'le ht2.1
      have hc'lt : c' < a := lt_of_le_of_ne hc'le ht2.2
      simp only [ne_of_lt hb'lt, ne_of_lt hc'lt, ↓reduceIte, add_zero] at hCt'
      have hT1 : leadingLaurentCoeff q t' = β⁻¹ ^ (n - a) * (β / α) ^ b' := by
        rw [hCt', hmono b' c' (by omega)]
      have hT2 : β⁻¹ ^ (n - a) * (β / α) ^ a < leadingLaurentCoeff q s' := by
        rw [hCs']
        rcases hs2 with hb | hc
        · have hcne : c ≠ a := fun h => hs3 ⟨hb, h⟩
          simp only [hb, hcne, ↓reduceIte, add_zero]
          have hpos : 0 < α⁻¹ ^ c * β⁻¹ ^ a := by positivity
          rw [hmono a c (by omega)]; linarith
        · have hbne : b ≠ a := fun h => hs3 ⟨h, hc⟩
          simp only [hc, hbne, ↓reduceIte, add_zero]
          have hpos : 0 < α⁻¹ ^ b * β⁻¹ ^ a := by positivity
          rw [hmono a b (by omega)]; linarith
      have hlt : leadingLaurentCoeff q t' < β⁻¹ ^ (n - a) * (β / α) ^ a := by
        rw [hT1]; exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hratio hb'lt) (by positivity)
      linarith
  · push Not at hs2
    have hblt : b < a := lt_of_le_of_ne hble hs2.1
    have hclt : c < a := lt_of_le_of_ne hcle hs2.2
    simp only [ne_of_lt hblt, ne_of_lt hclt, ↓reduceIte, add_zero] at hCs'
    have hT1s : leadingLaurentCoeff q s' = β⁻¹ ^ (n - a) * (β / α) ^ b := by
      rw [hCs', hmono b c (by omega)]
    by_cases ht2 : b' = a ∨ c' = a
    · have hT2 : β⁻¹ ^ (n - a) * (β / α) ^ a < leadingLaurentCoeff q t' := by
        rw [hCt']
        rcases ht2 with hb' | hc'
        · have hcne : c' ≠ a := fun h => ht3 ⟨hb', h⟩
          simp only [hb', hcne, ↓reduceIte, add_zero]
          have hpos : 0 < α⁻¹ ^ c' * β⁻¹ ^ a := by positivity
          rw [hmono a c' (by omega)]; linarith
        · have hbne : b' ≠ a := fun h => ht3 ⟨h, hc'⟩
          simp only [hc', hbne, ↓reduceIte, add_zero]
          have hpos : 0 < α⁻¹ ^ b' * β⁻¹ ^ a := by positivity
          rw [hmono a b' (by omega)]; linarith
      have hlt : leadingLaurentCoeff q s' < β⁻¹ ^ (n - a) * (β / α) ^ a := by
        rw [hT1s]; exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hratio hblt) (by positivity)
      linarith
    · push Not at ht2
      have hb'lt : b' < a := lt_of_le_of_ne hb'le ht2.1
      have hc'lt : c' < a := lt_of_le_of_ne hc'le ht2.2
      simp only [ne_of_lt hb'lt, ne_of_lt hc'lt, ↓reduceIte, add_zero] at hCt'
      have hT1t : leadingLaurentCoeff q t' = β⁻¹ ^ (n - a) * (β / α) ^ b' := by
        rw [hCt', hmono b' c' (by omega)]
      rw [hT1s, hT1t] at hC_eq
      have hpow := mul_left_cancel₀ (by positivity : β⁻¹ ^ (n - a) ≠ 0) hC_eq
      have hbb' : b = b' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (pow_lt_pow_right₀ hratio hlt) hpow
        · exact ne_of_gt (pow_lt_pow_right₀ hratio hgt) hpow
      exact hshift_eq 1 ⟨haa'.symm, by rw [one_mul]; exact hbb'.symm, by rw [one_mul]; change c' = c; omega⟩

lemma cos_diff_lt_of_order (q r₁ r₂ : ℕ) (hq : 3 ≤ q) (h1 : 2 ≤ r₁) (h12 : r₁ < r₂)
    (h2 : 2 * r₂ ≤ q) :
    0 < Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * (r₁ : ℝ) / (q : ℝ)) ∧
    Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * (r₁ : ℝ) / (q : ℝ)) <
    Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * (r₂ : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · exact cos_diff_pos_of_range q r₁ hq h1 (by omega)
  · apply sub_lt_sub_left
    have ha : 2 * Real.pi * (r₁ : ℝ) / (q : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor
      · positivity
      · rw [div_le_iff₀ hqpos]
        have : (2 * r₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * r₁ ≤ q)
        nlinarith
    have hb : 2 * Real.pi * (r₂ : ℝ) / (q : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor
      · positivity
      · rw [div_le_iff₀ hqpos]
        have : (2 * r₂ : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
        nlinarith
    have hlt : 2 * Real.pi * (r₁ : ℝ) / (q : ℝ) < 2 * Real.pi * (r₂ : ℝ) / (q : ℝ) := by
      apply div_lt_div_of_pos_right _ hqpos
      have : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast h12
      nlinarith
    exact Real.strictAntiOn_cos ha hb hlt

theorem sec_3_1_totient_le_6_proved (q : ℕ) (hq : q ∈ totientLeSixSet) (n : ℕ) (hn : 1 ≤ n)
    (s t : Omega n q) (hiso : Isospectral s t) : Isometric s t := by
  simp only [totientLeSixSet, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rigid_of_q0_le_one 1 (by decide) n s t
  · exact rigid_of_q0_le_one 2 (by decide) n s t
  · exact rigid_of_q0_le_one 3 (by decide) n s t
  · exact rigid_of_q0_le_one 4 (by decide) n s t
  · exact rigid_of_q0_eq_two 5 (by decide) (mkZModUnit 2 3 rfl rfl)
      (by decide) (by decide) (by decide) n hn s t hiso
  · exact rigid_of_q0_le_one 6 (by decide) n s t
  · let r7 : (ZMod 7)ˣ := mkZModUnit 2 4 rfl rfl
    have hv1 : (r7 : ZMod 7).val = 2 := by decide
    have hv2 : ((r7 * r7 : (ZMod 7)ˣ) : ZMod 7).val = 4 := by decide
    have hcos4 : Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) =
        Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) := by
      have : 2 * Real.pi * ((4 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((3 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.cos_two_pi_sub]
    exact rigid_of_q0_eq_three 7 (by decide) r7 (by decide) (by decide) (by decide)
      (by rw [hv1, hv2, hcos4]; exact cos_diff_lt_of_order 7 2 3 (by decide) (by decide) (by decide) (by decide))
      n hn s t hiso
  · exact rigid_of_q0_eq_two 8 (by decide) (mkZModUnit 3 3 rfl rfl)
      (by decide) (by decide) (by decide) n hn s t hiso
  · let r9 : (ZMod 9)ˣ := mkZModUnit 2 5 rfl rfl
    have hv1 : (r9 : ZMod 9).val = 2 := by decide
    have hv2 : ((r9 * r9 : (ZMod 9)ˣ) : ZMod 9).val = 4 := by decide
    exact rigid_of_q0_eq_three 9 (by decide) r9 (by decide) (by decide) (by decide)
      (by rw [hv1, hv2]; exact cos_diff_lt_of_order 9 2 4 (by decide) (by decide) (by decide) (by decide))
      n hn s t hiso
  · exact rigid_of_q0_eq_two 10 (by decide) (mkZModUnit 3 7 rfl rfl)
      (by decide) (by decide) (by decide) n hn s t hiso
  · exact rigid_of_q0_eq_two 12 (by decide) (mkZModUnit 5 5 rfl rfl)
      (by decide) (by decide) (by decide) n hn s t hiso
  · let r14 : (ZMod 14)ˣ := mkZModUnit 3 5 rfl rfl
    have hv1 : (r14 : ZMod 14).val = 3 := by decide
    have hv2 : ((r14 * r14 : (ZMod 14)ˣ) : ZMod 14).val = 9 := by decide
    have hcos9 : Real.cos (2 * Real.pi * ((9 : ℕ) : ℝ) / ((14 : ℕ) : ℝ)) =
        Real.cos (2 * Real.pi * ((5 : ℕ) : ℝ) / ((14 : ℕ) : ℝ)) := by
      have : 2 * Real.pi * ((9 : ℕ) : ℝ) / ((14 : ℕ) : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((5 : ℕ) : ℝ) / ((14 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.cos_two_pi_sub]
    exact rigid_of_q0_eq_three 14 (by decide) r14 (by decide) (by decide) (by decide)
      (by rw [hv1, hv2, hcos9]; exact cos_diff_lt_of_order 14 3 5 (by decide) (by decide) (by decide) (by decide))
      n hn s t hiso
  · let r18 : (ZMod 18)ˣ := mkZModUnit 5 11 rfl rfl
    have hv1 : (r18 : ZMod 18).val = 5 := by decide
    have hv2 : ((r18 * r18 : (ZMod 18)ˣ) : ZMod 18).val = 7 := by decide
    exact rigid_of_q0_eq_three 18 (by decide) r18 (by decide) (by decide) (by decide)
      (by rw [hv1, hv2]; exact cos_diff_lt_of_order 18 5 7 (by decide) (by decide) (by decide) (by decide))
      n hn s t hiso

/-! ### 4. Section 3.4: Three-line algebraic verification of sharpness at `q = 16` and `q = 20` -/

private noncomputable def quadFactor (q : ℕ) (r : ℤ) (z : ℂ) : ℂ :=
  (z - xi q r) * (z - xi q (-r))

private lemma quadFactor_ne_zero (q : ℕ) (hq : q ≠ 0) (r : ℤ) (z : ℂ) (hz : z ^ q ≠ 1) :
    quadFactor q r z ≠ 0 := by
  unfold quadFactor
  apply mul_ne_zero <;> intro h0 <;> apply hz
  · rw [sub_eq_zero.mp h0]; exact xi_pow_q q hq r
  · rw [sub_eq_zero.mp h0]; exact xi_pow_q q hq (-r)

private lemma quadFactor_eq_of_zmod (q : ℕ) (hq : q ≠ 0) (r₁ r₂ : ℤ) (z : ℂ)
    (h : (r₁ : ZMod q) = (r₂ : ZMod q) ∨ (r₁ : ZMod q) = -(r₂ : ZMod q)) :
    quadFactor q r₁ z = quadFactor q r₂ z := by
  unfold quadFactor
  rcases h with h1 | h2
  · rw [xi_eq_of_zmod_eq q hq r₁ r₂ h1, xi_eq_of_zmod_eq q hq (-r₁) (-r₂) (by simp [h1])]
  · rw [xi_eq_of_zmod_eq q hq r₁ (-r₂) (by simp [h2]),
        xi_eq_of_zmod_eq q hq (-r₁) r₂ (by simp [h2]), mul_comm]

private lemma quadFactor_supp_sum (q : ℕ) (hq : q ≠ 0) (r₁ r₂ : ℤ) (z : ℂ)
    (hsupp : (r₁ + r₂ : ℤ) * 2 = (q : ℤ)) :
    quadFactor q r₁ z + quadFactor q r₂ z = 2 * (z ^ 2 + 1) := by
  have h1 : quadFactor q r₁ z = z ^ 2 - (xi q r₁ + xi q (-r₁)) * z + 1 := by
    unfold quadFactor
    have hprod : xi q r₁ * xi q (-r₁) = 1 := by rw [xi_neg, mul_inv_cancel₀ (xi_ne_zero q r₁)]
    linear_combination hprod
  have h2 : quadFactor q r₂ z = z ^ 2 - (xi q r₂ + xi q (-r₂)) * z + 1 := by
    unfold quadFactor
    have hprod : xi q r₂ * xi q (-r₂) = 1 := by rw [xi_neg, mul_inv_cancel₀ (xi_ne_zero q r₂)]
    linear_combination hprod
  rw [h1, h2]
  have hxi_neg1 : xi q (r₁ + r₂) = -1 := by
    unfold xi
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hcast : ((r₁ + r₂ : ℤ) : ℂ) * 2 = (q : ℂ) := by exact_mod_cast hsupp
    have hne_s : ((r₁ + r₂ : ℤ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcast; exact hqC hcast.symm
    have harg : 2 * ↑Real.pi * Complex.I * ((r₁ + r₂ : ℤ) : ℂ) / (q : ℂ) = ↑Real.pi * Complex.I := by
      rw [← hcast]; field_simp [hne_s]
    rw [harg, Complex.exp_pi_mul_I]
  have hcancel1 : xi q r₂ = -xi q (-r₁) := by
    calc xi q r₂ = xi q (r₁ + r₂) * xi q (-r₁) := by
          rw [← xi_add]; congr 1; ring
      _ = -1 * xi q (-r₁) := by rw [hxi_neg1]
      _ = -xi q (-r₁) := by ring
  have hcancel2 : xi q (-r₂) = -xi q r₁ := by
    calc xi q (-r₂) = (xi q r₂)⁻¹ := xi_neg q r₂
      _ = (-xi q (-r₁))⁻¹ := by rw [hcancel1]
      _ = -(xi q (-r₁))⁻¹ := inv_neg
      _ = -xi q r₁ := by rw [xi_neg, inv_inv]
  rw [hcancel1, hcancel2]
  ring

private lemma cubic_factorization_cancel {pa pc pb pd : ℂ}
    (hpa : pa ≠ 0) (hpc : pc ≠ 0) (hpb : pb ≠ 0) (hpd : pd ≠ 0)
    (hsupp : pa + pd = pb + pc) :
    ((pa ^ 2 * pc ^ 2 * pb)⁻¹ + (pc ^ 2 * pd ^ 2 * pa)⁻¹ +
     (pb ^ 2 * pa ^ 2 * pd)⁻¹ + (pd ^ 2 * pb ^ 2 * pc)⁻¹) =
    ((pa ^ 2 * pc ^ 2 * pd)⁻¹ + (pc ^ 2 * pd ^ 2 * pb)⁻¹ +
     (pb ^ 2 * pa ^ 2 * pc)⁻¹ + (pd ^ 2 * pb ^ 2 * pa)⁻¹) := by
  apply sub_eq_zero.mp
  have hden : pa ^ 2 * pc ^ 2 * pb ^ 2 * pd ^ 2 ≠ 0 := by positivity
  field_simp [hpa, hpc, hpb, hpd]
  linear_combination (pb - pc) * (pd - pa) * (by linear_combination hsupp : (pd + pa) - (pb + pc) = 0)

private lemma spectralTerm_five {q : ℕ} (h : ℕ) (s : Omega 5 q) (z : ℂ) :
    spectralTerm q h s z =
      (quadFactor q ((h : ℤ) * ((s 0 : ZMod q).val : ℤ)) z *
       quadFactor q ((h : ℤ) * ((s 1 : ZMod q).val : ℤ)) z *
       quadFactor q ((h : ℤ) * ((s 2 : ZMod q).val : ℤ)) z *
       quadFactor q ((h : ℤ) * ((s 3 : ZMod q).val : ℤ)) z *
       quadFactor q ((h : ℤ) * ((s 4 : ZMod q).val : ℤ)) z)⁻¹ := by
  unfold spectralTerm quadFactor
  rw [Fin.prod_univ_five]
  simp only [mul_inv]

/-- Fast helper: evaluate `spectralTerm q h s z` when `s = (1, 1, c, c, e)` and `h * (1, c, e) ≡ (±a1, ±a2, ±a3)`. -/
private lemma term5_eq {q : ℕ} (hq : q ≠ 0) (h : ℕ) (s : Omega 5 q) (z : ℂ)
    (c1 c2 c3 : ℤ) (a1 a2 a3 : ℤ)
    (hs0 : ((s 0 : ZMod q).val : ℤ) = c1) (hs1 : ((s 1 : ZMod q).val : ℤ) = c1)
    (hs2 : ((s 2 : ZMod q).val : ℤ) = c2) (hs3 : ((s 3 : ZMod q).val : ℤ) = c2)
    (hs4 : ((s 4 : ZMod q).val : ℤ) = c3)
    (h1 : ((h : ℤ) * c1 : ZMod q) = (a1 : ZMod q) ∨ ((h : ℤ) * c1 : ZMod q) = -(a1 : ZMod q))
    (h2 : ((h : ℤ) * c2 : ZMod q) = (a2 : ZMod q) ∨ ((h : ℤ) * c2 : ZMod q) = -(a2 : ZMod q))
    (h3 : ((h : ℤ) * c3 : ZMod q) = (a3 : ZMod q) ∨ ((h : ℤ) * c3 : ZMod q) = -(a3 : ZMod q)) :
    spectralTerm q h s z =
      (quadFactor q a1 z ^ 2 * quadFactor q a2 z ^ 2 * quadFactor q a3 z)⁻¹ := by
  rw [spectralTerm_five, hs0, hs1, hs2, hs3, hs4,
      quadFactor_eq_of_zmod q hq ((h : ℤ) * c1) a1 z (by simpa using h1),
      quadFactor_eq_of_zmod q hq ((h : ℤ) * c2) a2 z (by simpa using h2),
      quadFactor_eq_of_zmod q hq ((h : ℤ) * c3) a3 z (by simpa using h3)]
  ring

theorem thm_1_2_sharp_q16_proved :
    Isospectral sharpS16 sharpT16 ∧ ¬ Isometric sharpS16 sharpT16 := by
  constructor
  · intro z hz
    unfold spectralGenFun
    apply congrArg (((1 - z ^ 2) / ((16 : ℕ) : ℂ)) * ·)
    set p1 := quadFactor 16 1 z; set p3 := quadFactor 16 3 z
    set p5 := quadFactor 16 5 z; set p7 := quadFactor 16 7 z
    set p0 := quadFactor 16 0 z; set p2 := quadFactor 16 2 z
    set p4 := quadFactor 16 4 z; set p6 := quadFactor 16 6 z
    set p8 := quadFactor 16 8 z
    have hS0 : ((sharpS16 0 : ZMod 16).val : ℤ) = 1 := by decide
    have hS1 : ((sharpS16 1 : ZMod 16).val : ℤ) = 1 := by decide
    have hS2 : ((sharpS16 2 : ZMod 16).val : ℤ) = 3 := by decide
    have hS3 : ((sharpS16 3 : ZMod 16).val : ℤ) = 3 := by decide
    have hS4 : ((sharpS16 4 : ZMod 16).val : ℤ) = 5 := by decide
    have hT0 : ((sharpT16 0 : ZMod 16).val : ℤ) = 1 := by decide
    have hT1 : ((sharpT16 1 : ZMod 16).val : ℤ) = 1 := by decide
    have hT2 : ((sharpT16 2 : ZMod 16).val : ℤ) = 3 := by decide
    have hT3 : ((sharpT16 3 : ZMod 16).val : ℤ) = 3 := by decide
    have hT4 : ((sharpT16 4 : ZMod 16).val : ℤ) = 7 := by decide
    have hS : ∀ (h : ℕ) (a1 a2 a3 : ℤ),
        (((h : ℤ) * 1 : ZMod 16) = a1 ∨ ((h : ℤ) * 1 : ZMod 16) = -a1) →
        (((h : ℤ) * 3 : ZMod 16) = a2 ∨ ((h : ℤ) * 3 : ZMod 16) = -a2) →
        (((h : ℤ) * 5 : ZMod 16) = a3 ∨ ((h : ℤ) * 5 : ZMod 16) = -a3) →
        spectralTerm 16 h sharpS16 z = (quadFactor 16 a1 z ^ 2 * quadFactor 16 a2 z ^ 2 * quadFactor 16 a3 z)⁻¹ :=
      fun h a1 a2 a3 h1 h2 h3 =>
        term5_eq (by decide) h sharpS16 z 1 3 5 a1 a2 a3 hS0 hS1 hS2 hS3 hS4 h1 h2 h3
    have hT : ∀ (h : ℕ) (a1 a2 a3 : ℤ),
        (((h : ℤ) * 1 : ZMod 16) = a1 ∨ ((h : ℤ) * 1 : ZMod 16) = -a1) →
        (((h : ℤ) * 3 : ZMod 16) = a2 ∨ ((h : ℤ) * 3 : ZMod 16) = -a2) →
        (((h : ℤ) * 7 : ZMod 16) = a3 ∨ ((h : ℤ) * 7 : ZMod 16) = -a3) →
        spectralTerm 16 h sharpT16 z = (quadFactor 16 a1 z ^ 2 * quadFactor 16 a2 z ^ 2 * quadFactor 16 a3 z)⁻¹ :=
      fun h a1 a2 a3 h1 h2 h3 =>
        term5_eq (by decide) h sharpT16 z 1 3 7 a1 a2 a3 hT0 hT1 hT2 hT3 hT4 h1 h2 h3
    have hsupp : p1 + p7 = p5 + p3 :=
      (quadFactor_supp_sum 16 (by decide) 1 7 z (by decide)).trans
      (quadFactor_supp_sum 16 (by decide) 5 3 z (by decide)).symm
    have hcub := cubic_factorization_cancel
      (quadFactor_ne_zero 16 (by decide) 1 z hz)
      (quadFactor_ne_zero 16 (by decide) 3 z hz)
      (quadFactor_ne_zero 16 (by decide) 5 z hz)
      (quadFactor_ne_zero 16 (by decide) 7 z hz) hsupp
    have hsum16 : ∀ f : ℕ → ℂ, ∑ h ∈ Finset.range 16, f h =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
      intro f; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hsum16, hsum16]
    rw [hS 0 0 0 0 (by decide) (by decide) (by decide),
        hS 1 1 3 5 (by decide) (by decide) (by decide),
        hS 2 2 6 6 (by decide) (by decide) (by decide),
        hS 3 3 7 1 (by decide) (by decide) (by decide),
        hS 4 4 4 4 (by decide) (by decide) (by decide),
        hS 5 5 1 7 (by decide) (by decide) (by decide),
        hS 6 6 2 2 (by decide) (by decide) (by decide),
        hS 7 7 5 3 (by decide) (by decide) (by decide),
        hS 8 8 8 8 (by decide) (by decide) (by decide),
        hS 9 7 5 3 (by decide) (by decide) (by decide),
        hS 10 6 2 2 (by decide) (by decide) (by decide),
        hS 11 5 1 7 (by decide) (by decide) (by decide),
        hS 12 4 4 4 (by decide) (by decide) (by decide),
        hS 13 3 7 1 (by decide) (by decide) (by decide),
        hS 14 2 6 6 (by decide) (by decide) (by decide),
        hS 15 1 3 5 (by decide) (by decide) (by decide),
        hT 0 0 0 0 (by decide) (by decide) (by decide),
        hT 1 1 3 7 (by decide) (by decide) (by decide),
        hT 2 2 6 2 (by decide) (by decide) (by decide),
        hT 3 3 7 5 (by decide) (by decide) (by decide),
        hT 4 4 4 4 (by decide) (by decide) (by decide),
        hT 5 5 1 3 (by decide) (by decide) (by decide),
        hT 6 6 2 6 (by decide) (by decide) (by decide),
        hT 7 7 5 1 (by decide) (by decide) (by decide),
        hT 8 8 8 8 (by decide) (by decide) (by decide),
        hT 9 7 5 1 (by decide) (by decide) (by decide),
        hT 10 6 2 6 (by decide) (by decide) (by decide),
        hT 11 5 1 3 (by decide) (by decide) (by decide),
        hT 12 4 4 4 (by decide) (by decide) (by decide),
        hT 13 3 7 5 (by decide) (by decide) (by decide),
        hT 14 2 6 2 (by decide) (by decide) (by decide),
        hT 15 1 3 7 (by decide) (by decide) (by decide)]
    have hsw1 : (p6 ^ 2 * p2 ^ 2 * p2)⁻¹ = (p2 ^ 2 * p6 ^ 2 * p2)⁻¹ := by ring
    have hsw2 : (p6 ^ 2 * p2 ^ 2 * p6)⁻¹ = (p2 ^ 2 * p6 ^ 2 * p6)⁻¹ := by ring
    linear_combination 2 * hcub + 2 * hsw1 - 2 * hsw2
  · intro hiso
    obtain ⟨c, hc⟩ := isometric_imp_coordMult_shift hiso
    have hno : ¬ ∃ c : (ZMod 16)ˣ, ∀ a : (ZMod 16)ˣ, coordMult sharpT16 (c * a) = coordMult sharpS16 a := by
      decide
    exact hno ⟨c, hc⟩

theorem thm_1_2_sharp_q20_proved :
    Isospectral sharpS20 sharpT20 ∧ ¬ Isometric sharpS20 sharpT20 := by
  constructor
  · intro z hz
    unfold spectralGenFun
    apply congrArg (((1 - z ^ 2) / ((20 : ℕ) : ℂ)) * ·)
    set p1 := quadFactor 20 1 z; set p3 := quadFactor 20 3 z
    set p7 := quadFactor 20 7 z; set p9 := quadFactor 20 9 z
    set p0 := quadFactor 20 0 z; set p2 := quadFactor 20 2 z
    set p4 := quadFactor 20 4 z; set p5 := quadFactor 20 5 z
    set p6 := quadFactor 20 6 z; set p8 := quadFactor 20 8 z
    set p10 := quadFactor 20 10 z
    have hS0 : ((sharpS20 0 : ZMod 20).val : ℤ) = 1 := by decide
    have hS1 : ((sharpS20 1 : ZMod 20).val : ℤ) = 1 := by decide
    have hS2 : ((sharpS20 2 : ZMod 20).val : ℤ) = 3 := by decide
    have hS3 : ((sharpS20 3 : ZMod 20).val : ℤ) = 3 := by decide
    have hS4 : ((sharpS20 4 : ZMod 20).val : ℤ) = 7 := by decide
    have hT0 : ((sharpT20 0 : ZMod 20).val : ℤ) = 1 := by decide
    have hT1 : ((sharpT20 1 : ZMod 20).val : ℤ) = 1 := by decide
    have hT2 : ((sharpT20 2 : ZMod 20).val : ℤ) = 3 := by decide
    have hT3 : ((sharpT20 3 : ZMod 20).val : ℤ) = 3 := by decide
    have hT4 : ((sharpT20 4 : ZMod 20).val : ℤ) = 9 := by decide
    have hS : ∀ (h : ℕ) (a1 a2 a3 : ℤ),
        (((h : ℤ) * 1 : ZMod 20) = a1 ∨ ((h : ℤ) * 1 : ZMod 20) = -a1) →
        (((h : ℤ) * 3 : ZMod 20) = a2 ∨ ((h : ℤ) * 3 : ZMod 20) = -a2) →
        (((h : ℤ) * 7 : ZMod 20) = a3 ∨ ((h : ℤ) * 7 : ZMod 20) = -a3) →
        spectralTerm 20 h sharpS20 z = (quadFactor 20 a1 z ^ 2 * quadFactor 20 a2 z ^ 2 * quadFactor 20 a3 z)⁻¹ :=
      fun h a1 a2 a3 h1 h2 h3 =>
        term5_eq (by decide) h sharpS20 z 1 3 7 a1 a2 a3 hS0 hS1 hS2 hS3 hS4 h1 h2 h3
    have hT : ∀ (h : ℕ) (a1 a2 a3 : ℤ),
        (((h : ℤ) * 1 : ZMod 20) = a1 ∨ ((h : ℤ) * 1 : ZMod 20) = -a1) →
        (((h : ℤ) * 3 : ZMod 20) = a2 ∨ ((h : ℤ) * 3 : ZMod 20) = -a2) →
        (((h : ℤ) * 9 : ZMod 20) = a3 ∨ ((h : ℤ) * 9 : ZMod 20) = -a3) →
        spectralTerm 20 h sharpT20 z = (quadFactor 20 a1 z ^ 2 * quadFactor 20 a2 z ^ 2 * quadFactor 20 a3 z)⁻¹ :=
      fun h a1 a2 a3 h1 h2 h3 =>
        term5_eq (by decide) h sharpT20 z 1 3 9 a1 a2 a3 hT0 hT1 hT2 hT3 hT4 h1 h2 h3
    have hsupp : p1 + p9 = p7 + p3 :=
      (quadFactor_supp_sum 20 (by decide) 1 9 z (by decide)).trans
      (quadFactor_supp_sum 20 (by decide) 7 3 z (by decide)).symm
    have hcub := cubic_factorization_cancel
      (quadFactor_ne_zero 20 (by decide) 1 z hz)
      (quadFactor_ne_zero 20 (by decide) 3 z hz)
      (quadFactor_ne_zero 20 (by decide) 7 z hz)
      (quadFactor_ne_zero 20 (by decide) 9 z hz) hsupp
    have hsum20 : ∀ f : ℕ → ℂ, ∑ h ∈ Finset.range 20, f h =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
        f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
      intro f; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hsum20, hsum20]
    rw [hS 0 0 0 0 (by decide) (by decide) (by decide),
        hS 1 1 3 7 (by decide) (by decide) (by decide),
        hS 2 2 6 6 (by decide) (by decide) (by decide),
        hS 3 3 9 1 (by decide) (by decide) (by decide),
        hS 4 4 8 8 (by decide) (by decide) (by decide),
        hS 5 5 5 5 (by decide) (by decide) (by decide),
        hS 6 6 2 2 (by decide) (by decide) (by decide),
        hS 7 7 1 9 (by decide) (by decide) (by decide),
        hS 8 8 4 4 (by decide) (by decide) (by decide),
        hS 9 9 7 3 (by decide) (by decide) (by decide),
        hS 10 10 10 10 (by decide) (by decide) (by decide),
        hS 11 9 7 3 (by decide) (by decide) (by decide),
        hS 12 8 4 4 (by decide) (by decide) (by decide),
        hS 13 7 1 9 (by decide) (by decide) (by decide),
        hS 14 6 2 2 (by decide) (by decide) (by decide),
        hS 15 5 5 5 (by decide) (by decide) (by decide),
        hS 16 4 8 8 (by decide) (by decide) (by decide),
        hS 17 3 9 1 (by decide) (by decide) (by decide),
        hS 18 2 6 6 (by decide) (by decide) (by decide),
        hS 19 1 3 7 (by decide) (by decide) (by decide),
        hT 0 0 0 0 (by decide) (by decide) (by decide),
        hT 1 1 3 9 (by decide) (by decide) (by decide),
        hT 2 2 6 2 (by decide) (by decide) (by decide),
        hT 3 3 9 7 (by decide) (by decide) (by decide),
        hT 4 4 8 4 (by decide) (by decide) (by decide),
        hT 5 5 5 5 (by decide) (by decide) (by decide),
        hT 6 6 2 6 (by decide) (by decide) (by decide),
        hT 7 7 1 3 (by decide) (by decide) (by decide),
        hT 8 8 4 8 (by decide) (by decide) (by decide),
        hT 9 9 7 1 (by decide) (by decide) (by decide),
        hT 10 10 10 10 (by decide) (by decide) (by decide),
        hT 11 9 7 1 (by decide) (by decide) (by decide),
        hT 12 8 4 8 (by decide) (by decide) (by decide),
        hT 13 7 1 3 (by decide) (by decide) (by decide),
        hT 14 6 2 6 (by decide) (by decide) (by decide),
        hT 15 5 5 5 (by decide) (by decide) (by decide),
        hT 16 4 8 4 (by decide) (by decide) (by decide),
        hT 17 3 9 7 (by decide) (by decide) (by decide),
        hT 18 2 6 2 (by decide) (by decide) (by decide),
        hT 19 1 3 9 (by decide) (by decide) (by decide)]
    have hsw1 : (p6 ^ 2 * p2 ^ 2 * p2)⁻¹ = (p2 ^ 2 * p6 ^ 2 * p2)⁻¹ := by ring
    have hsw2 : (p6 ^ 2 * p2 ^ 2 * p6)⁻¹ = (p2 ^ 2 * p6 ^ 2 * p6)⁻¹ := by ring
    have hsw3 : (p8 ^ 2 * p4 ^ 2 * p4)⁻¹ = (p4 ^ 2 * p8 ^ 2 * p4)⁻¹ := by ring
    have hsw4 : (p8 ^ 2 * p4 ^ 2 * p8)⁻¹ = (p4 ^ 2 * p8 ^ 2 * p8)⁻¹ := by ring
    linear_combination 2 * hcub + 2 * hsw1 - 2 * hsw2 + 2 * hsw3 - 2 * hsw4
  · intro hiso
    obtain ⟨c, hc⟩ := isometric_imp_coordMult_shift hiso
    have hno : ¬ ∃ c : (ZMod 20)ˣ, ∀ a : (ZMod 20)ˣ, coordMult sharpT20 (c * a) = coordMult sharpS20 a := by
      decide
    exact hno ⟨c, hc⟩

end LauretLinowitz.Proofs
