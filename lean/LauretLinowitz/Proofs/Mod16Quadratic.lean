module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.Genericity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic

@[expose] public section

/-!
# Prime-Power Quadratic Root Counting and Mod-16 Reciprocal Angle Bound (Lemma 6.2)

Proves:
- Reusable prime-power and CRT quadratic congruence root bounds (`quad_roots_zmod_general_bound`,
  `sq_roots_zmod_odd_coprime_le`) for `BadDensity.lean` and Lemma 6.2.
- `lem_6_2_mod16_quadratic_proved`: uniform bound
  `K_C(q; d, h, η₀) ≤ M D + 4 · 4^{ω(q)} τ(q)² (3 η₀ q + 3 M D)`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz

/-! ### Part 1: Elementary Modular Arithmetic and Prime-Power Root Counting -/

/-- `m^2 ≠ 2 * n^2` for all `n ≥ 1`. -/
private lemma sq_ne_two_mul_sq (m n : ℕ) (hn : n ≠ 0) : m ^ 2 ≠ 2 * n ^ 2 := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    intro heq
    have hm_even : 2 ∣ m := by
      have h2 : 2 ∣ m ^ 2 := ⟨n ^ 2, heq⟩
      exact (Nat.prime_two.dvd_of_dvd_pow h2)
    obtain ⟨k, rfl⟩ := hm_even
    have hn2 : n ^ 2 = 2 * k ^ 2 := by linarith
    have hn_even : 2 ∣ n := by
      have h2 : 2 ∣ n ^ 2 := ⟨k ^ 2, hn2⟩
      exact (Nat.prime_two.dvd_of_dvd_pow h2)
    obtain ⟨l, rfl⟩ := hn_even
    have hl0 : l ≠ 0 := by omega
    have hlt : l < 2 * l := by omega
    exact ih l hlt k hl0 (by linarith)

/-- `x^2 ≠ 8 * y^2` in `ℤ` whenever `y ≠ 0`. -/
private lemma int_sq_ne_eight_mul_sq (x y : ℤ) (hy : y ≠ 0) : x ^ 2 ≠ 8 * y ^ 2 := by
  intro heq
  have habs : (x.natAbs) ^ 2 = 2 * (2 * y.natAbs) ^ 2 := by
    have h1 : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    have h2 : ((2 * (2 * y.natAbs) ^ 2 : ℕ) : ℤ) = 8 * y ^ 2 := by
      push_cast
      have : (|y| : ℤ) ^ 2 = y ^ 2 := sq_abs y
      linarith [this]
    exact_mod_cast h1.trans (heq.trans h2.symm)
  exact sq_ne_two_mul_sq x.natAbs (2 * y.natAbs) (by positivity) habs

/-- Number of integers in `(-L, L)` lying in a fixed residue class modulo `m ≥ 1` is at most
`2 * L / m + 1`. -/
lemma int_interval_mod_card_le (m : ℕ) (hm : 1 ≤ m) (L : ℝ) (hL : 0 ≤ L) (c : ZMod m) :
    let B : ℕ := Nat.floor L + 1
    (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun a : ℤ =>
      |(a : ℝ)| < L ∧ (a : ZMod m) = c).card : ℝ) ≤ 2 * L / (m : ℝ) + 1 := by
  intro B
  set S : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun a : ℤ =>
    |(a : ℝ)| < L ∧ (a : ZMod m) = c
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  by_cases hne : S.Nonempty
  · have hstep : ∀ (k : ℕ) (T : Finset ℤ) (hT : T.Nonempty), T.card = k →
        (∀ x ∈ T, ∀ y ∈ T, (m : ℤ) ∣ (x - y)) →
        ((T.card - 1 : ℕ) : ℤ) * (m : ℤ) ≤ T.max' hT - T.min' hT := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro T hT hk hdiv
        by_cases h1 : T.card ≤ 1
        · have hsub : T.card - 1 = 0 := by omega
          rw [hsub, Nat.cast_zero, zero_mul]
          have hle := Finset.min'_le T (T.max' hT) (Finset.max'_mem T hT)
          linarith
        · set mx := T.max' hT
          set T' := T.erase mx
          have hT'card : T'.card = T.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem T hT)
          have hT' : T'.Nonempty := Finset.card_pos.mp (by omega)
          have hdiv' : ∀ x ∈ T', ∀ y ∈ T', (m : ℤ) ∣ (x - y) := fun x hx y hy =>
            hdiv x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
          have hih := ih T'.card (by omega) T' hT' rfl hdiv'
          have hmx' : T'.max' hT' < mx := by
            have hmem := Finset.max'_mem T' hT'
            have hne_mx : T'.max' hT' ≠ mx := (Finset.mem_erase.mp hmem).1
            have hle_mx : T'.max' hT' ≤ mx := Finset.le_max' T _ (Finset.mem_of_mem_erase hmem)
            omega
          have hgap : (m : ℤ) ≤ mx - T'.max' hT' := by
            have hdvd := hdiv mx (Finset.max'_mem T hT) (T'.max' hT')
              (Finset.mem_of_mem_erase (Finset.max'_mem T' hT'))
            exact Int.le_of_dvd (by omega) hdvd
          have hmin_le : T.min' hT ≤ T'.min' hT' :=
            Finset.min'_le T _ (Finset.mem_of_mem_erase (Finset.min'_mem T' hT'))
          have hcard_eq : T.card - 1 = (T'.card - 1) + 1 := by omega
          rw [hcard_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith
    have hdivS : ∀ x ∈ S, ∀ y ∈ S, (m : ℤ) ∣ (x - y) := by
      intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2.2
      have hy' := (Finset.mem_filter.mp hy).2.2
      have hsub : ((x - y : ℤ) : ZMod m) = 0 := by
        rw [Int.cast_sub, hx', hy', sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) m).mp hsub
    have hgap := hstep S.card S hne rfl hdivS
    have hmax_lt : ((S.max' hne : ℤ) : ℝ) < L := by
      have h := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.1
      exact (abs_lt.mp h).2
    have hmin_gt : -L < ((S.min' hne : ℤ) : ℝ) := by
      have h := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.1
      exact (abs_lt.mp h).1
    have hgap_r : ((S.card - 1 : ℕ) : ℝ) * (m : ℝ) ≤
        ((S.max' hne : ℤ) : ℝ) - ((S.min' hne : ℤ) : ℝ) := by
      exact_mod_cast hgap
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hne
    have hsub_cast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub hcard_pos, Nat.cast_one]
    rw [hsub_cast] at hgap_r
    have hmul : ((S.card : ℝ) - 1) * (m : ℝ) ≤ 2 * L := by linarith
    have hdiv_le : (S.card : ℝ) - 1 ≤ 2 * L / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hmul
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Maximum `s ≤ e / 2` such that `p^(2s) ∣ Δ`. -/
def maxSqExp (p e : ℕ) (Δ : ℤ) : ℕ :=
  ((Finset.range (e / 2 + 1)).filter fun s => ((p ^ (2 * s) : ℕ) : ℤ) ∣ Δ).max'
    ⟨0, by simp⟩

lemma maxSqExp_le_half (p e : ℕ) (Δ : ℤ) : maxSqExp p e Δ ≤ e / 2 := by
  have hmem := Finset.max'_mem
    ((Finset.range (e / 2 + 1)).filter fun s => ((p ^ (2 * s) : ℕ) : ℤ) ∣ Δ)
    ⟨0, by simp⟩
  have hlt : maxSqExp p e Δ < e / 2 + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  omega

lemma maxSqExp_dvd (p e : ℕ) (Δ : ℤ) : ((p ^ (2 * maxSqExp p e Δ) : ℕ) : ℤ) ∣ Δ := by
  have hmem := Finset.max'_mem
    ((Finset.range (e / 2 + 1)).filter fun s => ((p ^ (2 * s) : ℕ) : ℤ) ∣ Δ)
    ⟨0, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

lemma maxSqExp_not_dvd_succ (p e : ℕ) (Δ : ℤ) (hs : maxSqExp p e Δ < e / 2) :
    ¬ ((p ^ (2 * (maxSqExp p e Δ + 1)) : ℕ) : ℤ) ∣ Δ := by
  intro hdvd
  have hmem : maxSqExp p e Δ + 1 ∈
      (Finset.range (e / 2 + 1)).filter fun s => ((p ^ (2 * s) : ℕ) : ℤ) ∣ Δ := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hdvd⟩
  have hle : maxSqExp p e Δ + 1 ≤ maxSqExp p e Δ := Finset.le_max' _ _ hmem
  omega

/-- If `p` is prime and `p^(2s) ∣ x^2` in `ℤ`, then `p^s ∣ x`. -/
private lemma prime_pow_dvd_of_sq_dvd {p s : ℕ} (hp : Nat.Prime p) {x : ℤ}
    (h : ((p ^ (2 * s) : ℕ) : ℤ) ∣ x ^ 2) : ((p ^ s : ℕ) : ℤ) ∣ x := by
  have hnat : p ^ (2 * s) ∣ x.natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    simpa [Nat.cast_pow, Int.natAbs_sq] using h
  have hnat' : p ^ s ∣ x.natAbs := by
    by_cases hx0 : x.natAbs = 0
    · simp [hx0]
    · rw [hp.pow_dvd_iff_le_factorization hx0]
      have h2 := (hp.pow_dvd_iff_le_factorization (by positivity : x.natAbs ^ 2 ≠ 0)).mp hnat
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h2
      omega
  exact Int.natCast_dvd.mpr hnat'

/-- For a prime `p` and `p ∣ c₁`, `p ∤ c₂`, a quadratic `c₁ r² + c₂ r + c₃ = 0` in `ZMod (p ^ e)`
has at most `1` root. -/
lemma quad_roots_prime_pow_dvd_a {p e : ℕ} [NeZero (p ^ e)] (hp : Nat.Prime p)
    (c₁ c₂ c₃ : ℤ) (h1 : (p : ℤ) ∣ c₁) (h2 : ¬ (p : ℤ) ∣ c₂) :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter fun r =>
      (c₁ : ZMod (p ^ e)) * r ^ 2 + (c₂ : ZMod (p ^ e)) * r + (c₃ : ZMod (p ^ e)) = 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro r₁ hr₁ r₂ hr₂
  have eq1 := (Finset.mem_filter.mp hr₁).2
  have eq2 := (Finset.mem_filter.mp hr₂).2
  have hsub : (r₁ - r₂) * ((c₁ : ZMod (p ^ e)) * (r₁ + r₂) + (c₂ : ZMod (p ^ e))) = 0 := by
    linear_combination eq1 - eq2
  -- Show `(c₁ * (r₁ + r₂) + c₂ : ZMod (p ^ e))` is a unit (coprime to `p ^ e`).
  set w : ℤ := c₁ * ((r₁ + r₂).val : ℤ) + c₂
  have hw_cast : (w : ZMod (p ^ e)) =
      (c₁ : ZMod (p ^ e)) * (r₁ + r₂) + (c₂ : ZMod (p ^ e)) := by
    simp [w]
  have hp_not_w : ¬ (p : ℤ) ∣ w := by
    intro hdvd
    have h1' : (p : ℤ) ∣ c₁ * ((r₁ + r₂).val : ℤ) := dvd_mul_of_dvd_left h1 _
    have : (p : ℤ) ∣ w - c₁ * ((r₁ + r₂).val : ℤ) := dvd_sub hdvd h1'
    have hsub_eq : w - c₁ * ((r₁ + r₂).val : ℤ) = c₂ := by ring
    rw [hsub_eq] at this
    exact h2 this
  have hcop : Nat.Coprime w.natAbs (p ^ e) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    exact hp_not_w (Int.natCast_dvd.mpr hd)
  -- Since `((r₁ - r₂).val : ℤ) * w ≡ 0 (mod p^e)` and `gcd(w, p^e) = 1`, `p^e ∣ (r₁ - r₂).val`.
  have hdvd_prod : ((p ^ e : ℕ) : ℤ) ∣ ((r₁ - r₂).val : ℤ) * w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hw_cast]
    exact hsub
  have hdvd_nat : p ^ e ∣ (r₁ - r₂).val * w.natAbs := by
    have h := Int.natCast_dvd.mp hdvd_prod
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hdvd_diff : p ^ e ∣ (r₁ - r₂).val :=
    (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd_nat
  have hzero : r₁ - r₂ = 0 := by
    rw [← ZMod.natCast_zmod_val (r₁ - r₂), ZMod.natCast_eq_zero_iff]
    exact hdvd_diff
  exact sub_eq_zero.mp hzero

/-- If `p` is prime and `p ∣ c₁`, `p ∣ c₂`, `p ∤ c₃`, then `c₁ r² + c₂ r + c₃ = 0` in `ZMod (p ^ e)`
(`e ≥ 1`) has `0` roots. -/
lemma quad_roots_prime_pow_dvd_ab {p e : ℕ} [NeZero (p ^ e)] (_hp : Nat.Prime p) (he : 1 ≤ e)
    (c₁ c₂ c₃ : ℤ) (h1 : (p : ℤ) ∣ c₁) (h2 : (p : ℤ) ∣ c₂) (h3 : ¬ (p : ℤ) ∣ c₃) :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter fun r =>
      (c₁ : ZMod (p ^ e)) * r ^ 2 + (c₂ : ZMod (p ^ e)) * r + (c₃ : ZMod (p ^ e)) = 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ heq
  have hdvd_pe : ((p ^ e : ℕ) : ℤ) ∣ c₁ * ((r.val : ℤ) ^ 2) + c₂ * (r.val : ℤ) + c₃ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact heq
  have hp_dvd_pe : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
  have hp_sum : (p : ℤ) ∣ c₁ * ((r.val : ℤ) ^ 2) + c₂ * (r.val : ℤ) + c₃ :=
    dvd_trans hp_dvd_pe hdvd_pe
  have hp_12 : (p : ℤ) ∣ c₁ * ((r.val : ℤ) ^ 2) + c₂ * (r.val : ℤ) :=
    dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have hp_3 : (p : ℤ) ∣ c₃ := by
    have := dvd_sub hp_sum hp_12
    simpa using this
  exact h3 hp_3

/-- For an odd prime `p`, `e ≥ 1`, and `c : ℤ` with `p ∤ c`, `x^2 = c` in `ZMod (p ^ e)` has
at most `2` roots. -/
lemma sq_roots_prime_pow_odd_coprime {p e : ℕ} [NeZero (p ^ e)] (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter fun x => x ^ 2 = (c : ZMod (p ^ e))).card ≤ 2 := by
  set S := (Finset.univ : Finset (ZMod (p ^ e))).filter fun x => x ^ 2 = (c : ZMod (p ^ e))
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_eq : x₀ ^ 2 = (c : ZMod (p ^ e)) := (Finset.mem_filter.mp hx₀).2
    have hsub : S ⊆ {x₀, -x₀} := by
      intro x hx
      have hx_eq : x ^ 2 = (c : ZMod (p ^ e)) := (Finset.mem_filter.mp hx).2
      have hprod : (x - x₀) * (x + x₀) = 0 := by linear_combination hx_eq - hx₀_eq
      have hdvd : ((p ^ e : ℕ) : ℤ) ∣ ((x - x₀).val : ℤ) * ((x + x₀).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact hprod
      have hdvd_nat : p ^ e ∣ (x - x₀).val * (x + x₀).val := Int.natCast_dvd_natCast.mp hdvd
      -- `p` cannot divide both `(x - x₀).val` and `(x + x₀).val`, else `p ∣ 2 x₀`, hence `p ∣ c`.
      have hnot_both : ¬ (p ∣ (x - x₀).val ∧ p ∣ (x + x₀).val) := by
        rintro ⟨h1, h2⟩
        have hsum : ((p : ℕ) : ℤ) ∣ ((x + x₀).val : ℤ) - ((x - x₀).val : ℤ) :=
          dvd_sub (Int.natCast_dvd_natCast.mpr h2) (Int.natCast_dvd_natCast.mpr h1)
        have h2x0 : (p : ℤ) ∣ 2 * (x₀.val : ℤ) := by
          have hmod : (((x + x₀).val : ℤ) - ((x - x₀).val : ℤ) : ZMod (p ^ e)) =
              ((2 * (x₀.val : ℤ) : ℤ) : ZMod (p ^ e)) := by
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            ring
          have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣
              (((x + x₀).val : ℤ) - ((x - x₀).val : ℤ)) - 2 * (x₀.val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub, hmod, sub_self]
          have hp_dvd : (p : ℤ) ∣
              (((x + x₀).val : ℤ) - ((x - x₀).val : ℤ)) - 2 * (x₀.val : ℤ) :=
            dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)) hpe_dvd
          have := dvd_sub hsum hp_dvd
          simpa using this
        have hp_x0 : (p : ℤ) ∣ (x₀.val : ℤ) := by
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hp_int.dvd_or_dvd h2x0 with h2 | hx0p
          · exfalso
            have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
            have hle := Nat.le_of_dvd (by decide) this
            have hp_ge2 := hp.two_le
            omega
          · exact hx0p
        have hp_x0sq : (p : ℤ) ∣ (x₀.val : ℤ) ^ 2 := dvd_pow hp_x0 (by decide)
        have hpe_c : ((p ^ e : ℕ) : ℤ) ∣ (x₀.val : ℤ) ^ 2 - c := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, hx₀_eq, sub_self]
        have hp_diff : (p : ℤ) ∣ (x₀.val : ℤ) ^ 2 - c :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)) hpe_c
        exact hc (by simpa using dvd_sub hp_x0sq hp_diff)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : p ∣ (x - x₀).val
      · have h2 : ¬ p ∣ (x + x₀).val := fun h => hnot_both ⟨h1, h⟩
        have hcop : Nat.Coprime (p ^ e) (x + x₀).val :=
          (hp.coprime_iff_not_dvd.mpr h2).pow_left e
        have hdvd1 : p ^ e ∣ (x - x₀).val := hcop.dvd_of_dvd_mul_right hdvd_nat
        left
        have hzero : x - x₀ = 0 := by
          rw [← ZMod.natCast_zmod_val (x - x₀), ZMod.natCast_eq_zero_iff]
          exact hdvd1
        exact sub_eq_zero.mp hzero
      · have hcop : Nat.Coprime (p ^ e) (x - x₀).val :=
          (hp.coprime_iff_not_dvd.mpr h1).pow_left e
        have hdvd2 : p ^ e ∣ (x + x₀).val := hcop.dvd_of_dvd_mul_left hdvd_nat
        right
        have hzero : x + x₀ = 0 := by
          rw [← ZMod.natCast_zmod_val (x + x₀), ZMod.natCast_eq_zero_iff]
          exact hdvd2
        exact eq_neg_of_add_eq_zero_left hzero
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- For `p = 2`, `e ≥ 1`, and odd `c : ℤ`, `x^2 = c` in `ZMod (2 ^ e)` has at most `4` roots. -/
lemma sq_roots_prime_pow_two_coprime {e : ℕ} (he : 1 ≤ e) (c : ℤ) (hc : ¬ (2 : ℤ) ∣ c) :
    ((Finset.univ : Finset (ZMod (2 ^ e))).filter fun x => x ^ 2 = (c : ZMod (2 ^ e))).card ≤ 4 := by
  have : NeZero (2 ^ e) := ⟨(pow_pos (by decide : 0 < 2) e).ne'⟩
  set S := (Finset.univ : Finset (ZMod (2 ^ e))).filter fun x => x ^ 2 = (c : ZMod (2 ^ e))
  by_cases he1 : e ≤ 2
  · calc S.card ≤ (Finset.univ : Finset (ZMod (2 ^ e))).card := Finset.card_filter_le _ _
      _ = 2 ^ e := by rw [Finset.card_univ, ZMod.card]
      _ ≤ 4 := by interval_cases e <;> decide
  · have he3 : 3 ≤ e := by omega
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_eq : x₀ ^ 2 = (c : ZMod (2 ^ e)) := (Finset.mem_filter.mp hx₀).2
      -- Every `x ∈ S` satisfies `2^(e - 1) ∣ (x - x₀).val` or `2^(e - 1) ∣ (x + x₀).val`,
      -- giving at most 4 elements `{x₀, x₀ + 2^(e-1), -x₀, -x₀ + 2^(e-1)}`.
      let half : ZMod (2 ^ e) := ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e))
      have hsub : S ⊆ {x₀, x₀ + half, -x₀, -x₀ + half} := by
        intro x hx
        have hx_eq : x ^ 2 = (c : ZMod (2 ^ e)) := (Finset.mem_filter.mp hx).2
        have hprod : (x - x₀) * (x + x₀) = 0 := by linear_combination hx_eq - hx₀_eq
        have hdvd_nat : 2 ^ e ∣ (x - x₀).val * (x + x₀).val := by
          have hd : ((2 ^ e : ℕ) : ℤ) ∣ ((x - x₀).val : ℤ) * ((x + x₀).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            exact hprod
          exact Int.natCast_dvd_natCast.mp hd
        -- `x₀` is odd, so `4` cannot divide both `(x - x₀).val` and `(x + x₀).val`.
        have hx0_odd : ¬ (2 : ℤ) ∣ (x₀.val : ℤ) := by
          intro h2
          have h2sq : (2 : ℤ) ∣ (x₀.val : ℤ) ^ 2 := dvd_pow h2 (by decide)
          have hpe : ((2 ^ e : ℕ) : ℤ) ∣ (x₀.val : ℤ) ^ 2 - c := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [ZMod.natCast_zmod_val, hx₀_eq, sub_self]
          have h2d : (2 : ℤ) ∣ (x₀.val : ℤ) ^ 2 - c :=
            dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : e ≠ 0)) hpe
          exact hc (by simpa using dvd_sub h2sq h2d)
        have hnot4 : ¬ (4 ∣ (x - x₀).val ∧ 4 ∣ (x + x₀).val) := by
          rintro ⟨h1, h2⟩
          have hsum : (4 : ℤ) ∣ ((x + x₀).val : ℤ) - ((x - x₀).val : ℤ) :=
            dvd_sub (Int.natCast_dvd_natCast.mpr h2) (Int.natCast_dvd_natCast.mpr h1)
          have hmod : (((x + x₀).val : ℤ) - ((x - x₀).val : ℤ) : ZMod (2 ^ e)) =
              ((2 * (x₀.val : ℤ) : ℤ) : ZMod (2 ^ e)) := by
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            ring
          have hpe_dvd : ((2 ^ e : ℕ) : ℤ) ∣
              (((x + x₀).val : ℤ) - ((x - x₀).val : ℤ)) - 2 * (x₀.val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub, hmod, sub_self]
          have h4_dvd_pe : (4 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
            have : 4 ∣ 2 ^ e := by
              rw [show 4 = 2 ^ 2 by decide]
              exact Nat.pow_dvd_pow 2 (by omega)
            exact_mod_cast this
          have h4_2x0 : (4 : ℤ) ∣ 2 * (x₀.val : ℤ) := by
            have := dvd_sub hsum (dvd_trans h4_dvd_pe hpe_dvd)
            simpa using this
          have h2_x0 : (2 : ℤ) ∣ (x₀.val : ℤ) := by
            obtain ⟨k, hk⟩ := h4_2x0
            exact ⟨k, by linarith⟩
          exact hx0_odd h2_x0
        -- Helper: if `2^(e-1) ∣ y.val`, then `y = 0 ∨ y = half`.
        have hzero_or_half : ∀ y : ZMod (2 ^ e), 2 ^ (e - 1) ∣ y.val → y = 0 ∨ y = half := by
          intro y ⟨k, hk⟩
          have hlt : y.val < 2 ^ e := ZMod.val_lt y
          have hpow : 2 ^ e = 2 ^ (e - 1) * 2 := by
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
          have hk_lt : k < 2 := by nlinarith
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          · left
            rw [← ZMod.natCast_zmod_val y, hk]; simp
          · right
            rw [← ZMod.natCast_zmod_val y, hk]; simp [half]
        -- Helper: if `¬ 4 ∣ a` and `2^e ∣ a * b`, then `2^(e-1) ∣ b`.
        have hdvd_half : ∀ a b : ℕ, ¬ 4 ∣ a → 2 ^ e ∣ a * b → 2 ^ (e - 1) ∣ b := by
          intro a b ha4 hd
          by_cases hb0 : b = 0
          · simp [hb0]
          · have ha0 : a ≠ 0 := by intro h; subst h; exact ha4 (dvd_zero 4)
            have hfac_a : a.factorization 2 ≤ 1 := by
              by_contra hge
              have h2 : 2 ^ 2 ∣ a :=
                (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mpr (by omega)
              exact ha4 (by simpa using h2)
            have hfac_ab := (Nat.prime_two.pow_dvd_iff_le_factorization
              (mul_ne_zero ha0 hb0)).mp hd
            rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at hfac_ab
            exact (Nat.prime_two.pow_dvd_iff_le_factorization hb0).mpr (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : 4 ∣ (x - x₀).val
        · have h2 : ¬ 4 ∣ (x + x₀).val := fun h => hnot4 ⟨h1, h⟩
          have hd := hdvd_half (x + x₀).val (x - x₀).val h2 (by rwa [mul_comm])
          rcases hzero_or_half (x - x₀) hd with h | h
          · left; exact sub_eq_zero.mp h
          · right; left; exact eq_add_of_sub_eq' h
        · have hd := hdvd_half (x - x₀).val (x + x₀).val h1 hdvd_nat
          rcases hzero_or_half (x + x₀) hd with h | h
          · right; right; left; exact eq_neg_of_add_eq_zero_left h
          · right; right; right
            calc x = (x + x₀) - x₀ := by ring
              _ = half - x₀ := by rw [h]
              _ = -x₀ + half := by ring
      calc S.card ≤ ({x₀, x₀ + half, -x₀, -x₀ + half} : Finset (ZMod (2 ^ e))).card :=
            Finset.card_le_card hsub
        _ ≤ 4 := by
            calc ({x₀, x₀ + half, -x₀, -x₀ + half} : Finset (ZMod (2 ^ e))).card
                ≤ ({x₀ + half, -x₀, -x₀ + half} : Finset (ZMod (2 ^ e))).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ ({-x₀, -x₀ + half} : Finset (ZMod (2 ^ e))).card + 1 + 1 := by
                  have := Finset.card_insert_le (x₀ + half) {-x₀, -x₀ + half}; omega
              _ ≤ 2 + 1 + 1 := by have := Finset.card_le_two (a := -x₀) (b := -x₀ + half); omega
              _ = 4 := rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega

/-- General prime-power square-root bound: for any prime `p`, `e ≥ 1`, `Δ : ℤ`,
let `s = maxSqExp p e Δ`. Then:
- if `p ≠ 2`, `#{x : ZMod (p ^ e) | x^2 = Δ} ≤ 2 * p ^ s`;
- if `p = 2`, `#{x : ZMod (2 ^ e) | x^2 = Δ} ≤ 4 * 2 ^ s`. -/
lemma sq_roots_prime_pow_le {p e : ℕ} [NeZero (p ^ e)] (hp : Nat.Prime p) (_he : 1 ≤ e) (Δ : ℤ) :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter fun x => x ^ 2 = (Δ : ZMod (p ^ e))).card ≤
      (if p = 2 then 4 else 2) * p ^ (maxSqExp p e Δ) := by
  set s := maxSqExp p e Δ
  have hs_le : s ≤ e / 2 := maxSqExp_le_half p e Δ
  have hs_dvd : ((p ^ (2 * s) : ℕ) : ℤ) ∣ Δ := maxSqExp_dvd p e Δ
  obtain ⟨Δ₀, hΔ₀⟩ := hs_dvd
  set S := (Finset.univ : Finset (ZMod (p ^ e))).filter fun x => x ^ 2 = (Δ : ZMod (p ^ e))
  -- Every `x ∈ S` has `p^s ∣ x.val`.
  have hps_dvd : ∀ x ∈ S, p ^ s ∣ x.val := by
    intro x hx
    have hx_eq : x ^ 2 = (Δ : ZMod (p ^ e)) := (Finset.mem_filter.mp hx).2
    have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 - Δ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hx_eq, sub_self]
    have h2s_le : 2 * s ≤ e := by omega
    have h2s_dvd_pe : ((p ^ (2 * s) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p h2s_le
    have h2s_diff : ((p ^ (2 * s) : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 - Δ :=
      dvd_trans h2s_dvd_pe hpe_dvd
    have h2s_x2 : ((p ^ (2 * s) : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 := by
      have := dvd_add h2s_diff ⟨Δ₀, hΔ₀⟩
      simpa using this
    exact Int.natCast_dvd_natCast.mp (prime_pow_dvd_of_sq_dvd hp h2s_x2)
  -- Case split on `e - 2 * s`: `0`, `1`, or `≥ 2`.
  by_cases hrem0 : e = 2 * s
  · -- `e = 2 * s`: `x.val` is a multiple of `p^s` below `p^(2s)`, so at most `p^s` values.
    have hinj : Function.Injective (fun x : {x : ZMod (p ^ e) // x ∈ S} =>
        (⟨x.1.val / p ^ s, by
          have hlt := ZMod.val_lt x.1
          have hpe : p ^ e = p ^ s * p ^ s := by
            rw [hrem0, show 2 * s = s + s by omega, pow_add]
          have hlt' : x.1.val < p ^ s * p ^ s := lt_of_lt_of_eq hlt hpe
          exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos s)).mpr hlt'⟩ : Fin (p ^ s))) := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
      apply Subtype.ext
      have hdiv : x₁.val / p ^ s = x₂.val / p ^ s := congrArg Fin.val h
      have hval : x₁.val = x₂.val := by
        rw [← Nat.mul_div_cancel' (hps_dvd x₁ hx₁), ← Nat.mul_div_cancel' (hps_dvd x₂ hx₂), hdiv]
      exact (ZMod.val_injective (p ^ e)) hval
    have hle : S.card ≤ p ^ s := by
      have := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_subtype] using this
    have hc : 1 ≤ if p = 2 then 4 else 2 := by split_ifs <;> omega
    exact hle.trans (Nat.le_mul_of_pos_left _ hc)
  · set m := e - 2 * s
    have hm1 : 1 ≤ m := by omega
    have he_eq : e = 2 * s + m := by omega
    -- For every `x ∈ S`, `y := (x.val / p^s : ZMod (p^m))` satisfies `y^2 = Δ₀` in `ZMod (p^m)`.
    have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
    set Y := (Finset.univ : Finset (ZMod (p ^ m))).filter fun y => y ^ 2 = (Δ₀ : ZMod (p ^ m))
    have hmap_in : ∀ x ∈ S, ((x.val / p ^ s : ℕ) : ZMod (p ^ m)) ∈ Y := by
      intro x hx
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx_eq : x ^ 2 = (Δ : ZMod (p ^ e)) := (Finset.mem_filter.mp hx).2
      have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 - Δ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hx_eq, sub_self]
      have hxval : (x.val : ℤ) = ((p ^ s : ℕ) : ℤ) * ((x.val / p ^ s : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hps_dvd x hx)).symm
      have hpe_mul : p ^ e = p ^ (2 * s) * p ^ m := by rw [he_eq, pow_add]
      have hpe_cast : ((p ^ (2 * s) : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
        exact_mod_cast hpe_mul.symm
      rw [hxval, mul_pow, hΔ₀] at hpe_dvd
      have hpe_dvd' : ((p ^ (2 * s) : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) ∣
          ((p ^ s : ℕ) : ℤ) ^ 2 * ((x.val / p ^ s : ℕ) : ℤ) ^ 2 - ((p ^ (2 * s) : ℕ) : ℤ) * Δ₀ :=
        dvd_trans (dvd_of_eq hpe_cast) hpe_dvd
      have hps2 : ((p ^ s : ℕ) : ℤ) ^ 2 = ((p ^ (2 * s) : ℕ) : ℤ) := by
        rw [← Nat.cast_pow, ← pow_mul, mul_comm]
      rw [hps2, ← mul_sub] at hpe_dvd'
      have hpm_dvd : ((p ^ m : ℕ) : ℤ) ∣ ((x.val / p ^ s : ℕ) : ℤ) ^ 2 - Δ₀ :=
        (mul_dvd_mul_iff_left (by exact_mod_cast (pow_pos hp.pos (2 * s)).ne')).mp hpe_dvd'
      have h0 : ((((x.val / p ^ s : ℕ) : ℤ) ^ 2 - Δ₀ : ℤ) : ZMod (p ^ m)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpm_dvd
      rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast] at h0
      exact sub_eq_zero.mp h0
    -- Inject `S` into `Y × Fin (p ^ s)` via `x ↦ (y mod p^m, (x.val / p^s) / p^m)`.
    have hS_le : S.card ≤ Y.card * p ^ s := by
      let f : {x : ZMod (p ^ e) // x ∈ S} → {y : ZMod (p ^ m) // y ∈ Y} × Fin (p ^ s) :=
        fun ⟨x, hx⟩ =>
          (⟨((x.val / p ^ s : ℕ) : ZMod (p ^ m)), hmap_in x hx⟩,
           ⟨(x.val / p ^ s) / p ^ m, by
             have hlt := ZMod.val_lt x
             have hpe_mul : p ^ e = p ^ s * (p ^ m * p ^ s) := by
               rw [he_eq, show 2 * s + m = s + (m + s) by omega, pow_add, pow_add]
             have hlt' : x.val < p ^ s * (p ^ m * p ^ s) := lt_of_lt_of_eq hlt hpe_mul
             have h1 : x.val / p ^ s < p ^ m * p ^ s :=
               (Nat.div_lt_iff_lt_mul (pow_pos hp.pos s)).mpr (by linarith)
             exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos m)).mpr (by linarith)⟩)
      have hfinj : Function.Injective f := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
        apply Subtype.ext
        have h1 : (((x₁.val / p ^ s : ℕ) : ZMod (p ^ m))) =
            (((x₂.val / p ^ s : ℕ) : ZMod (p ^ m))) := congrArg (fun z => z.1.1) h
        have hmod : (x₁.val / p ^ s) % p ^ m = (x₂.val / p ^ s) % p ^ m := by
          have := congrArg ZMod.val h1
          simpa [ZMod.val_natCast] using this
        have hdiv : (x₁.val / p ^ s) / p ^ m = (x₂.val / p ^ s) / p ^ m :=
          congrArg (fun z => z.2.1) h
        have hq : x₁.val / p ^ s = x₂.val / p ^ s := by
          rw [← Nat.div_add_mod (x₁.val / p ^ s) (p ^ m),
              ← Nat.div_add_mod (x₂.val / p ^ s) (p ^ m), hdiv, hmod]
        have hval : x₁.val = x₂.val := by
          rw [← Nat.mul_div_cancel' (hps_dvd x₁ hx₁), ← Nat.mul_div_cancel' (hps_dvd x₂ hx₂), hq]
        exact ZMod.val_injective (p ^ e) hval
      have := Fintype.card_le_of_injective f hfinj
      simpa [Fintype.card_prod, Fintype.card_subtype] using this
    -- Bound `Y.card ≤ if p = 2 then 4 else 2`.
    have hY_le : Y.card ≤ if p = 2 then 4 else 2 := by
      by_cases hpΔ0 : (p : ℤ) ∣ Δ₀
      · -- If `p ∣ Δ₀`: when `m = 1`, `y^2 = 0` in `ZMod p` has 1 root (`y = 0`);
        -- when `m ≥ 2`, `p^2 ∣ Δ₀` contradicts maximality of `s` (`Y` is empty!).
        by_cases hm1eq : m = 1
        · have hle1 : Y.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro y₁ hy₁ y₂ hy₂
            have hpm : p ^ m = p := by rw [hm1eq, pow_one]
            have h1 : y₁ ^ 2 = 0 := by
              have := (Finset.mem_filter.mp hy₁).2
              rw [(ZMod.intCast_zmod_eq_zero_iff_dvd Δ₀ (p ^ m)).mpr (by rw [hpm]; exact hpΔ0)] at this
              exact this
            have h2 : y₂ ^ 2 = 0 := by
              have := (Finset.mem_filter.mp hy₂).2
              rw [(ZMod.intCast_zmod_eq_zero_iff_dvd Δ₀ (p ^ m)).mpr (by rw [hpm]; exact hpΔ0)] at this
              exact this
            have h1z : p ^ m ∣ y₁.val := by
              refine dvd_trans (dvd_of_eq hpm) (hp.dvd_of_dvd_pow (n := 2) ?_)
              have hd : ((p ^ m : ℕ) : ℤ) ∣ (y₁.val : ℤ) ^ 2 := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
                rw [ZMod.natCast_zmod_val]; exact h1
              have hd' : (p : ℤ) ∣ (y₁.val : ℤ) ^ 2 :=
                dvd_trans (dvd_of_eq (by exact_mod_cast hpm.symm)) hd
              exact Int.natCast_dvd_natCast.mp hd'
            have h2z : p ^ m ∣ y₂.val := by
              refine dvd_trans (dvd_of_eq hpm) (hp.dvd_of_dvd_pow (n := 2) ?_)
              have hd : ((p ^ m : ℕ) : ℤ) ∣ (y₂.val : ℤ) ^ 2 := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
                rw [ZMod.natCast_zmod_val]; exact h2
              have hd' : (p : ℤ) ∣ (y₂.val : ℤ) ^ 2 :=
                dvd_trans (dvd_of_eq (by exact_mod_cast hpm.symm)) hd
              exact Int.natCast_dvd_natCast.mp hd'
            have hy10 : y₁ = 0 := by
              rw [← ZMod.natCast_zmod_val y₁, ZMod.natCast_eq_zero_iff]; exact h1z
            have hy20 : y₂ = 0 := by
              rw [← ZMod.natCast_zmod_val y₂, ZMod.natCast_eq_zero_iff]; exact h2z
            rw [hy10, hy20]
          split_ifs <;> omega
        · have hm2 : 2 ≤ m := by omega
          have hs_lt : s < e / 2 := by omega
          have hnot : ¬ ((p ^ (2 * (s + 1)) : ℕ) : ℤ) ∣ Δ := maxSqExp_not_dvd_succ p e Δ hs_lt
          have hY0 : Y.card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro y _ hy_eq
            have hpm_dvd : ((p ^ m : ℕ) : ℤ) ∣ (y.val : ℤ) ^ 2 - Δ₀ := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val, hy_eq, sub_self]
            have hp_dvd : (p : ℤ) ∣ (y.val : ℤ) ^ 2 := by
              have h1 : (p : ℤ) ∣ (y.val : ℤ) ^ 2 - Δ₀ :=
                dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)) hpm_dvd
              simpa using dvd_add h1 hpΔ0
            have hp_y : (p : ℤ) ∣ (y.val : ℤ) :=
              Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hp_dvd))
            have hp2_y : ((p ^ 2 : ℕ) : ℤ) ∣ (y.val : ℤ) ^ 2 := by
              simpa [Nat.cast_pow] using pow_dvd_pow_of_dvd hp_y 2
            have hp2_diff : ((p ^ 2 : ℕ) : ℤ) ∣ (y.val : ℤ) ^ 2 - Δ₀ :=
              dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p hm2) hpm_dvd
            have hp2_Δ0 : ((p ^ 2 : ℕ) : ℤ) ∣ Δ₀ := by
              have := dvd_sub hp2_y hp2_diff
              simpa using this
            apply hnot
            rw [hΔ₀, show 2 * (s + 1) = 2 * s + 2 by omega, pow_add, Nat.cast_mul]
            exact mul_dvd_mul_left _ hp2_Δ0
          omega
      · -- `¬ (p : ℤ) ∣ Δ₀`: coprime square root bound!
        by_cases hp2 : p = 2
        · subst hp2
          simpa using sq_roots_prime_pow_two_coprime hm1 Δ₀ hpΔ0
        · simp only [hp2, ↓reduceIte]
          exact sq_roots_prime_pow_odd_coprime hp hp2 hm1 Δ₀ hpΔ0
    exact hS_le.trans (Nat.mul_le_mul_right _ hY_le)

/-- General quadratic root bound modulo an odd prime power `p ^ e` (`p ∤ c₁`). -/
lemma quad_roots_prime_pow_odd {p e : ℕ} [NeZero (p ^ e)] (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (c₁ c₂ c₃ : ℤ) (h1 : ¬ (p : ℤ) ∣ c₁) :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter fun r =>
      (c₁ : ZMod (p ^ e)) * r ^ 2 + (c₂ : ZMod (p ^ e)) * r + (c₃ : ZMod (p ^ e)) = 0).card ≤
      2 * p ^ (maxSqExp p e (c₂ ^ 2 - 4 * c₁ * c₃)) := by
  set Δ := c₂ ^ 2 - 4 * c₁ * c₃
  set S := (Finset.univ : Finset (ZMod (p ^ e))).filter fun r =>
    (c₁ : ZMod (p ^ e)) * r ^ 2 + (c₂ : ZMod (p ^ e)) * r + (c₃ : ZMod (p ^ e)) = 0
  set T := (Finset.univ : Finset (ZMod (p ^ e))).filter fun x => x ^ 2 = (Δ : ZMod (p ^ e))
  -- Map `r ↦ 2 * c₁ * r + c₂` injects `S` into `T`.
  have h2c1_cop : Nat.Coprime (2 * c₁).natAbs (p ^ e) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h2c1 : (p : ℤ) ∣ 2 * c₁ := Int.natCast_dvd.mpr hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2c1 with h2 | hc1
    · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
      have hle := Nat.le_of_dvd (by decide) this
      have := hp.two_le; omega
    · exact h1 hc1
  let f : {r : ZMod (p ^ e) // r ∈ S} → {x : ZMod (p ^ e) // x ∈ T} := fun ⟨r, hr⟩ =>
    ⟨(2 * c₁ : ZMod (p ^ e)) * r + (c₂ : ZMod (p ^ e)), by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Δ]
      have hreq := (Finset.mem_filter.mp hr).2
      push_cast
      linear_combination (4 * (c₁ : ZMod (p ^ e))) * hreq⟩
  have hfinj : Function.Injective f := by
    rintro ⟨r₁, _⟩ ⟨r₂, _⟩ h
    apply Subtype.ext
    have heq : (2 * c₁ : ZMod (p ^ e)) * r₁ + (c₂ : ZMod (p ^ e)) =
        (2 * c₁ : ZMod (p ^ e)) * r₂ + (c₂ : ZMod (p ^ e)) := congrArg Subtype.val h
    have hmul : (2 : ZMod (p ^ e)) * (c₁ : ZMod (p ^ e)) * (r₁ - r₂) = 0 := by
      linear_combination heq
    have hdvd : ((p ^ e : ℕ) : ℤ) ∣ (2 * c₁) * ((r₁ - r₂).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [ZMod.natCast_zmod_val]; exact hmul
    have hdvd_nat : p ^ e ∣ (2 * c₁).natAbs * (r₁ - r₂).val := by
      have h := Int.natCast_dvd.mp hdvd
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    have hdvd_r : p ^ e ∣ (r₁ - r₂).val := h2c1_cop.symm.dvd_of_dvd_mul_left hdvd_nat
    have hzero : r₁ - r₂ = 0 := by
      rw [← ZMod.natCast_zmod_val (r₁ - r₂), ZMod.natCast_eq_zero_iff]; exact hdvd_r
    exact sub_eq_zero.mp hzero
  have hle : S.card ≤ T.card := by
    have := Fintype.card_le_of_injective f hfinj
    simpa [Fintype.card_subtype] using this
  have hT := sq_roots_prime_pow_le hp he Δ
  simp only [hp2, ↓reduceIte] at hT
  exact hle.trans hT

/-- General quadratic root bound modulo `2 ^ e` when `2 ∤ c₁`:
at most `8 * 2 ^ (min (e / 2) (maxSqExp 2 (e + 2) Δ))` roots. -/
lemma quad_roots_prime_pow_two_general {e : ℕ} (he : 1 ≤ e)
    (c₁ c₂ c₃ : ℤ) (h1 : ¬ (2 : ℤ) ∣ c₁) :
    ((Finset.univ : Finset (ZMod (2 ^ e))).filter fun r =>
      (c₁ : ZMod (2 ^ e)) * r ^ 2 + (c₂ : ZMod (2 ^ e)) * r + (c₃ : ZMod (2 ^ e)) = 0).card ≤
      8 * 2 ^ (min (e / 2) (maxSqExp 2 (e + 2) (c₂ ^ 2 - 4 * c₁ * c₃))) := by
  have : NeZero (2 ^ e) := ⟨(pow_pos (by decide : 0 < 2) e).ne'⟩
  have : NeZero (2 ^ (e + 2)) := ⟨(pow_pos (by decide : 0 < 2) (e + 2)).ne'⟩
  set Δ := c₂ ^ 2 - 4 * c₁ * c₃
  set S := (Finset.univ : Finset (ZMod (2 ^ e))).filter fun r =>
    (c₁ : ZMod (2 ^ e)) * r ^ 2 + (c₂ : ZMod (2 ^ e)) * r + (c₃ : ZMod (2 ^ e)) = 0
  set T := (Finset.univ : Finset (ZMod (2 ^ (e + 2)))).filter fun x =>
    x ^ 2 = (Δ : ZMod (2 ^ (e + 2)))
  let f : {r : ZMod (2 ^ e) // r ∈ S} → {x : ZMod (2 ^ (e + 2)) // x ∈ T} := fun ⟨r, hr⟩ =>
    ⟨((2 * c₁ * (r.val : ℤ) + c₂ : ℤ) : ZMod (2 ^ (e + 2))), by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Δ]
      have hreq := (Finset.mem_filter.mp hr).2
      have hpe : ((2 ^ e : ℕ) : ℤ) ∣ c₁ * (r.val : ℤ) ^ 2 + c₂ * (r.val : ℤ) + c₃ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [ZMod.natCast_zmod_val]; exact hreq
      have hpe2 : ((2 ^ (e + 2) : ℕ) : ℤ) ∣
          (2 * c₁ * (r.val : ℤ) + c₂) ^ 2 - (c₂ ^ 2 - 4 * c₁ * c₃) := by
        have hid : (2 * c₁ * (r.val : ℤ) + c₂) ^ 2 - (c₂ ^ 2 - 4 * c₁ * c₃) =
            4 * c₁ * (c₁ * (r.val : ℤ) ^ 2 + c₂ * (r.val : ℤ) + c₃) := by ring
        rw [hid, pow_add, Nat.cast_mul, show ((2 ^ 2 : ℕ) : ℤ) = 4 by norm_num]
        obtain ⟨k, hk⟩ := hpe
        refine ⟨c₁ * k, ?_⟩
        rw [hk]; ring
      have h0 : (((2 * c₁ * (r.val : ℤ) + c₂) ^ 2 - (c₂ ^ 2 - 4 * c₁ * c₃) : ℤ) :
          ZMod (2 ^ (e + 2))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpe2
      push_cast at h0 ⊢
      exact sub_eq_zero.mp h0⟩
  have hfinj : Function.Injective f := by
    rintro ⟨r₁, _⟩ ⟨r₂, _⟩ h
    apply Subtype.ext
    have heq : ((2 * c₁ * (r₁.val : ℤ) + c₂ : ℤ) : ZMod (2 ^ (e + 2))) =
        ((2 * c₁ * (r₂.val : ℤ) + c₂ : ℤ) : ZMod (2 ^ (e + 2))) := congrArg Subtype.val h
    have hdvd : ((2 ^ (e + 2) : ℕ) : ℤ) ∣ 2 * c₁ * ((r₁.val : ℤ) - (r₂.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hsub : (2 * c₁ * ((r₁.val : ℤ) - (r₂.val : ℤ)) : ℤ) =
          (2 * c₁ * (r₁.val : ℤ) + c₂) - (2 * c₁ * (r₂.val : ℤ) + c₂) := by ring
      rw [hsub, Int.cast_sub, heq, sub_self]
    have hpe1 : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ c₁ * ((r₁.val : ℤ) - (r₂.val : ℤ)) := by
      have : ((2 ^ (e + 2) : ℕ) : ℤ) = 2 * ((2 ^ (e + 1) : ℕ) : ℤ) := by
        rw [pow_succ, Nat.cast_mul]; ring
      rw [this, mul_assoc] at hdvd
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd
    have hcop : Nat.Coprime c₁.natAbs (2 ^ e) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      intro hd; exact h1 (Int.natCast_dvd.mpr hd)
    have hpe_r : ((2 ^ e : ℕ) : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
      have hpe_c : ((2 ^ e : ℕ) : ℤ) ∣ c₁ * ((r₁.val : ℤ) - (r₂.val : ℤ)) :=
        dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : e ≤ e + 1)) hpe1
      have hnat : 2 ^ e ∣ c₁.natAbs * ((r₁.val : ℤ) - (r₂.val : ℤ)).natAbs := by
        have h := Int.natCast_dvd.mp hpe_c
        rwa [Int.natAbs_mul] at h
      exact Int.natCast_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left hnat)
    have h0 : (((r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ZMod (2 ^ e)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpe_r
    push_cast at h0
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
    exact sub_eq_zero.mp h0
  have hS_le_T : S.card ≤ T.card := by
    have := Fintype.card_le_of_injective f hfinj
    simpa [Fintype.card_subtype] using this
  have hT := sq_roots_prime_pow_le Nat.prime_two (by omega : 1 ≤ e + 2) Δ
  simp only [↓reduceIte] at hT
  have hs_le : maxSqExp 2 (e + 2) Δ ≤ min (e / 2) (maxSqExp 2 (e + 2) Δ) + 1 := by
    have := maxSqExp_le_half 2 (e + 2) Δ
    omega
  have hpow_le : 2 ^ maxSqExp 2 (e + 2) Δ ≤
      2 * 2 ^ min (e / 2) (maxSqExp 2 (e + 2) Δ) := by
    calc 2 ^ maxSqExp 2 (e + 2) Δ
        ≤ 2 ^ (min (e / 2) (maxSqExp 2 (e + 2) Δ) + 1) := Nat.pow_le_pow_right (by decide) hs_le
      _ = 2 * 2 ^ min (e / 2) (maxSqExp 2 (e + 2) Δ) := by rw [pow_succ, mul_comm]
  calc S.card ≤ T.card := hS_le_T
    _ ≤ 4 * 2 ^ maxSqExp 2 (e + 2) Δ := hT
    _ ≤ 4 * (2 * 2 ^ min (e / 2) (maxSqExp 2 (e + 2) Δ)) := Nat.mul_le_mul_left 4 hpow_le
    _ = 8 * 2 ^ min (e / 2) (maxSqExp 2 (e + 2) Δ) := by ring

/-- Special mod-`2^e` root bound for Lemma 6.2's quadratic `a' r^2 - (a' + b') r - b' = 0`
with `gcd(a', b', 2) = 1`: at most `2` roots for EVERY `e ≥ 1`! -/
private lemma mod16_quad_roots_pow_two {e : ℕ} (he : 1 ≤ e) (a' b' : ℤ)
    (hcop : ¬ ((2 : ℤ) ∣ a' ∧ (2 : ℤ) ∣ b')) :
    ((Finset.univ : Finset (ZMod (2 ^ e))).filter fun r =>
      (a' : ZMod (2 ^ e)) * r ^ 2 + ((-(a' + b') : ℤ) : ZMod (2 ^ e)) * r +
        ((-b' : ℤ) : ZMod (2 ^ e)) = 0).card ≤ 2 := by
  have : NeZero (2 ^ e) := ⟨(pow_pos (by decide : 0 < 2) e).ne'⟩
  by_cases ha : (2 : ℤ) ∣ a'
  · -- `2 ∣ a'`, so `2 ∤ b'`, hence `2 ∤ -(a' + b')` → at most 1 root!
    have hb : ¬ (2 : ℤ) ∣ b' := fun h => hcop ⟨ha, h⟩
    have hc2 : ¬ (2 : ℤ) ∣ -(a' + b') := by
      intro hd
      have h1 : (2 : ℤ) ∣ a' + b' := dvd_neg.mp hd
      exact hb (by simpa using dvd_sub h1 ha)
    exact (quad_roots_prime_pow_dvd_a (e := e) Nat.prime_two a' (-(a' + b')) (-b') ha hc2).trans (by omega)
  · by_cases hb : (2 : ℤ) ∣ b'
    · -- `2 ∤ a'` and `2 ∣ b'`: `a' (r₁ + r₂) - (a' + b')` is odd whenever `r₁ ≡ r₂ (mod 2)`!
      set S := (Finset.univ : Finset (ZMod (2 ^ e))).filter fun r =>
        (a' : ZMod (2 ^ e)) * r ^ 2 + ((-(a' + b') : ℤ) : ZMod (2 ^ e)) * r +
          ((-b' : ℤ) : ZMod (2 ^ e)) = 0
      -- Map `r ↦ r.val % 2` into `Fin 2` is injective on `S`!
      have hinj : Function.Injective (fun r : {r : ZMod (2 ^ e) // r ∈ S} =>
          (⟨r.1.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) := by
        rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h
        apply Subtype.ext
        have hpar : r₁.val % 2 = r₂.val % 2 := congrArg Fin.val h
        have eq1 := (Finset.mem_filter.mp hr₁).2
        have eq2 := (Finset.mem_filter.mp hr₂).2
        have hsub : (r₁ - r₂) * ((a' : ZMod (2 ^ e)) * (r₁ + r₂) - ((a' + b' : ℤ) : ZMod (2 ^ e))) = 0 := by
          push_cast at eq1 eq2 ⊢
          linear_combination eq1 - eq2
        set w : ℤ := a' * ((r₁.val : ℤ) + (r₂.val : ℤ)) - (a' + b')
        have hw_odd : ¬ (2 : ℤ) ∣ w := by
          have hsum_even : (2 : ℤ) ∣ ((r₁.val : ℤ) + (r₂.val : ℤ)) := by omega
          have hterm1 : (2 : ℤ) ∣ a' * ((r₁.val : ℤ) + (r₂.val : ℤ)) :=
            dvd_mul_of_dvd_right hsum_even a'
          intro hw
          have : (2 : ℤ) ∣ a' + b' := by
            have := dvd_sub hterm1 hw
            simpa [w] using this
          exact ha (by simpa using dvd_sub this hb)
        have hcop_w : Nat.Coprime w.natAbs (2 ^ e) := by
          apply Nat.Coprime.pow_right
          rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
          intro hd; exact hw_odd (Int.natCast_dvd.mpr hd)
        have hdvd : ((2 ^ e : ℕ) : ℤ) ∣ ((r₁ - r₂).val : ℤ) * w := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [w]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          simpa using hsub
        have hdvd_nat : 2 ^ e ∣ (r₁ - r₂).val * w.natAbs := by
          have := Int.natCast_dvd.mp hdvd
          rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
        have hdvd_r : 2 ^ e ∣ (r₁ - r₂).val := hcop_w.symm.dvd_of_dvd_mul_right hdvd_nat
        have hzero : r₁ - r₂ = 0 := by
          rw [← ZMod.natCast_zmod_val (r₁ - r₂), ZMod.natCast_eq_zero_iff]; exact hdvd_r
        exact sub_eq_zero.mp hzero
      have := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_subtype] using this
    · -- `2 ∤ a'` and `2 ∤ b'`: if `e = 1`, `|ZMod 2| = 2`; if `e ≥ 2`, `0` roots mod 4!
      by_cases he1 : e = 1
      · subst he1
        calc ((Finset.univ : Finset (ZMod (2 ^ 1))).filter _).card
            ≤ (Finset.univ : Finset (ZMod (2 ^ 1))).card := Finset.card_filter_le _ _
          _ = 2 := by rw [Finset.card_univ, ZMod.card]; norm_num
      · have he2 : 2 ≤ e := by omega
        have h0 : ((Finset.univ : Finset (ZMod (2 ^ e))).filter fun r =>
            (a' : ZMod (2 ^ e)) * r ^ 2 + ((-(a' + b') : ℤ) : ZMod (2 ^ e)) * r +
              ((-b' : ℤ) : ZMod (2 ^ e)) = 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _ hreq
          have hpe : ((2 ^ e : ℕ) : ℤ) ∣
              a' * (r.val : ℤ) ^ 2 - (a' + b') * (r.val : ℤ) - b' := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast at hreq ⊢
            rw [ZMod.natCast_zmod_val]
            linear_combination hreq
          have h4 : (4 : ℤ) ∣ a' * (r.val : ℤ) ^ 2 - (a' + b') * (r.val : ℤ) - b' := by
            have h4e : 4 ∣ 2 ^ e := by
              rw [show 4 = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 he2
            exact dvd_trans (by exact_mod_cast h4e) hpe
          -- Mod-4 check: `a' % 4 ∈ {1, 3}`, `b' % 4 ∈ {1, 3}`, `r % 4 ∈ {0, 1, 2, 3}`.
          have ha_mod : a' % 4 = 1 ∨ a' % 4 = 3 := by omega
          have hb_mod : b' % 4 = 1 ∨ b' % 4 = 3 := by omega
          have hr_mod : (r.val : ℤ) % 4 = 0 ∨ (r.val : ℤ) % 4 = 1 ∨
              (r.val : ℤ) % 4 = 2 ∨ (r.val : ℤ) % 4 = 3 := by omega
          have hmod0 : (a' * (r.val : ℤ) ^ 2 - (a' + b') * (r.val : ℤ) - b') % 4 = 0 :=
            Int.emod_eq_zero_of_dvd h4
          have hmod_red :
              (a' * (r.val : ℤ) ^ 2 - (a' + b') * (r.val : ℤ) - b') % 4 =
              ((a' % 4) * ((r.val : ℤ) % 4) ^ 2 - ((a' % 4) + (b' % 4)) * ((r.val : ℤ) % 4) -
                (b' % 4)) % 4 := by
            simp only [sq, Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod]
          rw [hmod_red] at hmod0
          rcases ha_mod with ha' | ha' <;> rcases hb_mod with hb' | hb' <;>
            rcases hr_mod with hr' | hr' | hr' | hr' <;>
            rw [ha', hb', hr'] at hmod0 <;> norm_num at hmod0
        omega

/-! ### Part 2: CRT Multiplication of Root Counts -/

/-- Peel off the `p`-primary factor of `m ≥ 2` for `p = m.minFac`. -/
lemma prime_pow_split {m : ℕ} (hm : 2 ≤ m) :
    let p := m.minFac
    let e := m.factorization p
    let m₁ := p ^ e
    let m₂ := m / m₁
    Nat.Prime p ∧ 1 ≤ e ∧ m₁ * m₂ = m ∧ Nat.Coprime m₁ m₂ ∧
      m₂ < m ∧ 1 ≤ m₂ ∧ m.primeFactors.card = m₂.primeFactors.card + 1 := by
  intro p e m₁ m₂
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hp : Nat.Prime p := Nat.minFac_prime hm1
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have he1 : 1 ≤ e := by
    have hpos : 0 < m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hp_dvd
    exact hpos
  have hm₁_dvd : m₁ ∣ m := Nat.ordProj_dvd m p
  have hmul : m₁ * m₂ = m := Nat.mul_div_cancel' hm₁_dvd
  have hm₂_pos : 1 ≤ m₂ := by
    have hm₁_le : m₁ ≤ m := Nat.le_of_dvd (by omega) hm₁_dvd
    have hm₁_pos : 0 < m₁ := pow_pos hp.pos e
    exact Nat.div_pos hm₁_le hm₁_pos
  have hm₁_gt1 : 1 < m₁ := one_lt_pow₀ hp.one_lt (by omega)
  have hm₂_lt : m₂ < m := by nlinarith
  have hp_not_m₂ : ¬ p ∣ m₂ := by
    intro hpm₂
    have hpow : p ^ (e + 1) ∣ m := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left m₁ hpm₂
    have hle := (hp.pow_dvd_iff_le_factorization hm0).mp hpow
    omega
  have hcop : Nat.Coprime m₁ m₂ := (hp.coprime_iff_not_dvd.mpr hp_not_m₂).pow_left e
  have hpf_eq : m.primeFactors = insert p m₂.primeFactors := by
    rw [← hmul, Nat.primeFactors_mul (pow_pos hp.pos e).ne' (by omega),
        Nat.primeFactors_pow p (by omega), hp.primeFactors]
    ext q; simp
  have hp_not_pf : p ∉ m₂.primeFactors := by
    rw [Nat.mem_primeFactors]; intro h; exact hp_not_m₂ h.2.1
  have hcard : m.primeFactors.card = m₂.primeFactors.card + 1 := by
    rw [hpf_eq, Finset.card_insert_of_notMem hp_not_pf]
  exact ⟨hp, he1, hmul, hcop, hm₂_lt, hm₂_pos, hcard⟩

/-- Multiplicativity of quadratic root count under coprime factorization `m₁ * m₂ = m`. -/
lemma quad_roots_card_mul_of_coprime {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero (m₁ * m₂)]
    (hcop : Nat.Coprime m₁ m₂) (c₁ c₂ c₃ : ℤ) :
    ((Finset.univ : Finset (ZMod (m₁ * m₂))).filter fun r =>
      (c₁ : ZMod (m₁ * m₂)) * r ^ 2 + (c₂ : ZMod (m₁ * m₂)) * r + (c₃ : ZMod (m₁ * m₂)) = 0).card =
    ((Finset.univ : Finset (ZMod m₁)).filter fun r =>
      (c₁ : ZMod m₁) * r ^ 2 + (c₂ : ZMod m₁) * r + (c₃ : ZMod m₁) = 0).card *
    ((Finset.univ : Finset (ZMod m₂)).filter fun r =>
      (c₁ : ZMod m₂) * r ^ 2 + (c₂ : ZMod m₂) * r + (c₃ : ZMod m₂) = 0).card := by
  let e := ZMod.chineseRemainder hcop
  let S := (Finset.univ : Finset (ZMod (m₁ * m₂))).filter fun r =>
    (c₁ : ZMod (m₁ * m₂)) * r ^ 2 + (c₂ : ZMod (m₁ * m₂)) * r + (c₃ : ZMod (m₁ * m₂)) = 0
  let S₁ := (Finset.univ : Finset (ZMod m₁)).filter fun r =>
    (c₁ : ZMod m₁) * r ^ 2 + (c₂ : ZMod m₁) * r + (c₃ : ZMod m₁) = 0
  let S₂ := (Finset.univ : Finset (ZMod m₂)).filter fun r =>
    (c₁ : ZMod m₂) * r ^ 2 + (c₂ : ZMod m₂) * r + (c₃ : ZMod m₂) = 0
  have hequiv : {r : ZMod (m₁ * m₂) // r ∈ S} ≃
      {r : ZMod m₁ // r ∈ S₁} × {r : ZMod m₂ // r ∈ S₂} :=
    { toFun := fun ⟨r, hr⟩ =>
        have hreq := (Finset.mem_filter.mp hr).2
        have hpair : e ((c₁ : ZMod (m₁ * m₂)) * r ^ 2 + (c₂ : ZMod (m₁ * m₂)) * r +
            (c₃ : ZMod (m₁ * m₂))) = (0, 0) := by rw [hreq]; exact map_zero e
        (⟨(e r).1, by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := congrArg Prod.fst hpair
          simpa [map_add, map_mul, map_pow, map_intCast] using h1⟩,
         ⟨(e r).2, by
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
          have h2 := congrArg Prod.snd hpair
          simpa [map_add, map_mul, map_pow, map_intCast] using h2⟩)
      invFun := fun ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ =>
        ⟨e.symm (r₁, r₂), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          apply e.injective
          have eq1 := (Finset.mem_filter.mp hr₁).2
          have eq2 := (Finset.mem_filter.mp hr₂).2
          apply Prod.ext
          · simpa [map_add, map_mul, map_pow, map_intCast] using eq1
          · simpa [map_add, map_mul, map_pow, map_intCast] using eq2⟩
      left_inv := fun ⟨r, _⟩ => by apply Subtype.ext; exact e.symm_apply_apply r
      right_inv := fun ⟨⟨r₁, _⟩, ⟨r₂, _⟩⟩ => by
        apply Prod.ext <;> apply Subtype.ext
        · exact congrArg Prod.fst (e.apply_symm_apply (r₁, r₂))
        · exact congrArg Prod.snd (e.apply_symm_apply (r₁, r₂)) }
  have := Fintype.card_congr hequiv
  simpa [Fintype.card_prod, Fintype.card_subtype] using this

/-- Equality transport for quadratic root counts across equal moduli. -/
private lemma card_quad_zmod_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (c₁ c₂ c₃ : ℤ) :
    ((Finset.univ : Finset (ZMod a)).filter fun r =>
      (c₁ : ZMod a) * r ^ 2 + (c₂ : ZMod a) * r + (c₃ : ZMod a) = 0).card =
    ((Finset.univ : Finset (ZMod b)).filter fun r =>
      (c₁ : ZMod b) * r ^ 2 + (c₂ : ZMod b) * r + (c₃ : ZMod b) = 0).card := by
  subst h; rfl

/-- Square-root count modulo an odd modulus `m ≥ 1` with `gcd(|C|, m) = 1`: at most `2 ^ ω(m)`. -/
lemma sq_roots_zmod_odd_coprime_le (m : ℕ) [NeZero m] (hm : 1 ≤ m) (hodd : Odd m)
    (C : ℤ) (hcop : Nat.Coprime C.natAbs m) :
    ((Finset.univ : Finset (ZMod m)).filter fun x => x ^ 2 = (C : ZMod m)).card ≤
      2 ^ m.primeFactors.card := by
  suffices hstrong : ∀ (k : ℕ) [NeZero k], 1 ≤ k → Odd k → Nat.Coprime C.natAbs k →
      ((Finset.univ : Finset (ZMod k)).filter fun x => x ^ 2 = (C : ZMod k)).card ≤
        2 ^ k.primeFactors.card from hstrong m hm hodd hcop
  intro k
  induction k using Nat.strong_induction_on with
  | h m ih =>
    intro _ hm hodd hcop
    by_cases hm1 : m = 1
    · subst hm1
      calc ((Finset.univ : Finset (ZMod 1)).filter _).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
        _ = 1 := by rw [Finset.card_univ, ZMod.card]
        _ = 2 ^ (1 : ℕ).primeFactors.card := by simp
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨hp, he1, hmul, hcop12, hm₂_lt, hm₂_pos, hcard_pf⟩ := prime_pow_split hm2
      set p := m.minFac
      set e := m.factorization p
      set m₁ := p ^ e
      set m₂ := m / m₁
      have : NeZero m₁ := ⟨(pow_pos hp.pos e).ne'⟩
      have : NeZero m₂ := ⟨by omega⟩
      have : NeZero (m₁ * m₂) := ⟨by rw [hmul]; omega⟩
      have hp2 : p ≠ 2 := by
        intro h2
        have h2m : 2 ∣ m := h2 ▸ Nat.minFac_dvd m
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨l, hl⟩ := h2m
        omega
      have hodd₂ : Odd m₂ := by
        rw [← hmul] at hodd
        exact (Nat.odd_mul.mp hodd).2
      have hcop₁ : Nat.Coprime C.natAbs m₁ := hcop.coprime_dvd_right (hmul ▸ dvd_mul_right m₁ m₂)
      have hcop₂ : Nat.Coprime C.natAbs m₂ := hcop.coprime_dvd_right (hmul ▸ dvd_mul_left m₂ m₁)
      have hp_not_C : ¬ (p : ℤ) ∣ C := by
        intro hd
        have hp_nat : p ∣ C.natAbs := Int.natCast_dvd.mp hd
        have hpm₁ : p ∣ m₁ := dvd_pow_self p (by omega)
        have : p ∣ Nat.gcd C.natAbs m₁ := Nat.dvd_gcd hp_nat hpm₁
        rw [hcop₁.gcd_eq_one] at this
        have := Nat.le_of_dvd (by decide) this
        have := hp.two_le; omega
      have hsplit :
          ((Finset.univ : Finset (ZMod m)).filter fun x => x ^ 2 = (C : ZMod m)).card =
          ((Finset.univ : Finset (ZMod m₁)).filter fun x => x ^ 2 = (C : ZMod m₁)).card *
          ((Finset.univ : Finset (ZMod m₂)).filter fun x => x ^ 2 = (C : ZMod m₂)).card := by
        have hrew : ∀ (k : ℕ) [NeZero k],
            ((Finset.univ : Finset (ZMod k)).filter fun x => x ^ 2 = (C : ZMod k)) =
            ((Finset.univ : Finset (ZMod k)).filter fun x =>
              ((1 : ℤ) : ZMod k) * x ^ 2 + ((0 : ℤ) : ZMod k) * x + ((-C : ℤ) : ZMod k) = 0) := by
          intro k _; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_one, Int.cast_zero,
                     Int.cast_neg, one_mul, zero_mul, add_zero]
          exact ⟨fun h => by rw [h, add_neg_cancel], fun h => eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)⟩
        rw [hrew m, hrew m₁, hrew m₂]
        exact (card_quad_zmod_congr hmul.symm 1 0 (-C)).trans (quad_roots_card_mul_of_coprime hcop12 1 0 (-C))
      have hb1 := sq_roots_prime_pow_odd_coprime hp hp2 he1 C hp_not_C
      have hb2 := ih m₂ hm₂_lt hm₂_pos hodd₂ hcop₂
      rw [hsplit, hcard_pf, pow_succ]
      rw [mul_comm (2 ^ m₂.primeFactors.card) 2]
      exact Nat.mul_le_mul hb1 hb2

/-- CRT quadratic root bound for Lemma 6.2's quadratic `a' r^2 - (a' + b') r - b' = 0` in `ZMod q'`
with `gcd(a', b', q') = 1`: produces an odd divisor `h_sq ∣ q'` with `h_sq^2 ∣ Δ'` such that
`#roots ≤ 2 ^ ω(q') * h_sq`. -/
private lemma mod16_quad_roots_crt (q' : ℕ) [NeZero q'] (hq' : 1 ≤ q') (a' b' : ℤ)
    (hcop : Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) q' = 1) :
    ∃ h_sq : ℕ, Odd h_sq ∧ h_sq ∣ q' ∧
      ((h_sq ^ 2 : ℕ) : ℤ) ∣ ((a' + 3 * b') ^ 2 - 8 * b' ^ 2) ∧
      ((Finset.univ : Finset (ZMod q')).filter fun r =>
        (a' : ZMod q') * r ^ 2 + ((-(a' + b') : ℤ) : ZMod q') * r + ((-b' : ℤ) : ZMod q') = 0).card ≤
        2 ^ q'.primeFactors.card * h_sq := by
  suffices hstrong : ∀ (k : ℕ) [NeZero k], 1 ≤ k →
      Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) k = 1 →
      ∃ h_sq : ℕ, Odd h_sq ∧ h_sq ∣ k ∧
        ((h_sq ^ 2 : ℕ) : ℤ) ∣ ((a' + 3 * b') ^ 2 - 8 * b' ^ 2) ∧
        ((Finset.univ : Finset (ZMod k)).filter fun r =>
          (a' : ZMod k) * r ^ 2 + ((-(a' + b') : ℤ) : ZMod k) * r + ((-b' : ℤ) : ZMod k) = 0).card ≤
          2 ^ k.primeFactors.card * h_sq from hstrong q' hq' hcop
  intro k
  induction k using Nat.strong_induction_on with
  | h m ih =>
    intro _ hm hcop
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨1, odd_one, dvd_refl 1, by simp, ?_⟩
      calc ((Finset.univ : Finset (ZMod 1)).filter _).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
        _ = 1 := by rw [Finset.card_univ, ZMod.card]
        _ = 2 ^ (1 : ℕ).primeFactors.card * 1 := by simp
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨hp, he1, hmul, hcop12, hm₂_lt, hm₂_pos, hcard_pf⟩ := prime_pow_split hm2
      set p := m.minFac
      set e := m.factorization p
      set m₁ := p ^ e
      set m₂ := m / m₁
      have : NeZero m₁ := ⟨(pow_pos hp.pos e).ne'⟩
      have : NeZero m₂ := ⟨by omega⟩
      have : NeZero (m₁ * m₂) := ⟨by rw [hmul]; omega⟩
      have hcop₂ : Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) m₂ = 1 := by
        have hdvd : Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) m₂ ∣
            Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) m :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            (dvd_trans (Nat.gcd_dvd_right _ _) (hmul ▸ dvd_mul_left m₂ m₁))
        rw [hcop] at hdvd
        exact Nat.eq_one_of_dvd_one hdvd
      obtain ⟨h₂, hodd₂, hdvd₂, hsq₂, hcard₂⟩ := ih m₂ hm₂_lt hm₂_pos hcop₂
      -- `p` cannot divide both `a'` and `b'`.
      have hnot_ab : ¬ ((p : ℤ) ∣ a' ∧ (p : ℤ) ∣ b') := by
        rintro ⟨ha, hb⟩
        have hd1 : p ∣ Nat.gcd a'.natAbs b'.natAbs :=
          Nat.dvd_gcd (Int.natCast_dvd.mp ha) (Int.natCast_dvd.mp hb)
        have hd2 : p ∣ Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) m :=
          Nat.dvd_gcd hd1 (Nat.minFac_dvd m)
        rw [hcop] at hd2
        have := Nat.le_of_dvd (by decide) hd2
        have := hp.two_le; omega
      set Δ' : ℤ := (a' + 3 * b') ^ 2 - 8 * b' ^ 2
      have hΔ_eq : (-(a' + b')) ^ 2 - 4 * a' * (-b') = Δ' := by ring
      -- Local prime-power bound: produce `h₁` odd, `h₁ ∣ m₁`, `h₁^2 ∣ Δ'`, `#roots(m₁) ≤ 2 * h₁`.
      have hlocal : ∃ h₁ : ℕ, Odd h₁ ∧ h₁ ∣ m₁ ∧ ((h₁ ^ 2 : ℕ) : ℤ) ∣ Δ' ∧
          ((Finset.univ : Finset (ZMod m₁)).filter fun r =>
            (a' : ZMod m₁) * r ^ 2 + ((-(a' + b') : ℤ) : ZMod m₁) * r + ((-b' : ℤ) : ZMod m₁) = 0).card ≤
            2 * h₁ := by
        by_cases hp2 : p = 2
        · refine ⟨1, odd_one, one_dvd _, by simp, ?_⟩
          have hm1_eq : m₁ = 2 ^ e := by simp only [m₁, hp2]
          rw [card_quad_zmod_congr hm1_eq a' (-(a' + b')) (-b'), mul_one]
          exact mod16_quad_roots_pow_two he1 a' b' (by simpa [hp2] using hnot_ab)
        · by_cases ha : (p : ℤ) ∣ a'
          · have hb : ¬ (p : ℤ) ∣ b' := fun h => hnot_ab ⟨ha, h⟩
            have hc2 : ¬ (p : ℤ) ∣ -(a' + b') := by
              intro hd
              exact hb (by simpa using dvd_sub (dvd_neg.mp hd) ha)
            refine ⟨1, odd_one, one_dvd _, by simp, ?_⟩
            exact (quad_roots_prime_pow_dvd_a hp a' (-(a' + b')) (-b') ha hc2).trans (by omega)
          · set s := maxSqExp p e Δ'
            have hs_le : s ≤ e / 2 := maxSqExp_le_half p e Δ'
            have hodd_p : Odd p := hp.odd_of_ne_two hp2
            refine ⟨p ^ s, hodd_p.pow, Nat.pow_dvd_pow p (by omega), ?_, ?_⟩
            · rw [← pow_mul, mul_comm]
              exact maxSqExp_dvd p e Δ'
            · have hb := quad_roots_prime_pow_odd hp hp2 he1 a' (-(a' + b')) (-b') ha
              rwa [hΔ_eq] at hb
      obtain ⟨h₁, hodd₁, hdvd₁, hsq₁, hcard₁⟩ := hlocal
      -- Combine `h₁` and `h₂`!
      have hcop_h : Nat.Coprime (h₁ ^ 2) (h₂ ^ 2) :=
        ((hcop12.coprime_dvd_left hdvd₁).coprime_dvd_right hdvd₂).pow 2 2
      have hsq_prod : (((h₁ * h₂) ^ 2 : ℕ) : ℤ) ∣ Δ' := by
        rw [mul_pow, Nat.cast_mul]
        have h1 : h₁ ^ 2 ∣ Δ'.natAbs := Int.natCast_dvd.mp hsq₁
        have h2 : h₂ ^ 2 ∣ Δ'.natAbs := Int.natCast_dvd.mp hsq₂
        have h12 : h₁ ^ 2 * h₂ ^ 2 ∣ Δ'.natAbs := hcop_h.mul_dvd_of_dvd_of_dvd h1 h2
        exact Int.natCast_dvd.mpr h12
      refine ⟨h₁ * h₂, hodd₁.mul hodd₂, hmul ▸ mul_dvd_mul hdvd₁ hdvd₂, hsq_prod, ?_⟩
      have hcm := (card_quad_zmod_congr hmul.symm a' (-(a' + b')) (-b')).trans
        (quad_roots_card_mul_of_coprime hcop12 a' (-(a' + b')) (-b'))
      rw [hcm, hcard_pf, pow_succ]
      calc ((Finset.univ : Finset (ZMod m₁)).filter _).card *
              ((Finset.univ : Finset (ZMod m₂)).filter _).card
          ≤ (2 * h₁) * (2 ^ m₂.primeFactors.card * h₂) := Nat.mul_le_mul hcard₁ hcard₂
        _ = 2 ^ m₂.primeFactors.card * 2 * (h₁ * h₂) := by ring

/-- Reusable general CRT quadratic root bound for `BadDensity.lean`:
for any `q' ≥ 1` and `c₁, c₂, c₃ : ℤ` with `gcd(c₁, c₂, c₃, q') = 1`, there exists `h_sq ∣ q'`
with `h_sq^2 ∣ q'` and `h_sq^2 ∣ (c₂^2 - 4 c₁ c₃)` such that
`#{r : ZMod q' | c₁ r^2 + c₂ r + c₃ = 0} ≤ 4 * 2 ^ ω(q') * h_sq`. -/
theorem quad_roots_zmod_general_bound (q' : ℕ) [NeZero q'] (hq' : 1 ≤ q') (c₁ c₂ c₃ : ℤ)
    (hcop : Nat.gcd (Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs) q' = 1) :
    ∃ h_sq : ℕ, h_sq ^ 2 ∣ q' ∧
      ((h_sq ^ 2 : ℕ) : ℤ) ∣ (c₂ ^ 2 - 4 * c₁ * c₃) ∧
      ((Finset.univ : Finset (ZMod q')).filter fun r =>
        (c₁ : ZMod q') * r ^ 2 + (c₂ : ZMod q') * r + (c₃ : ZMod q') = 0).card ≤
        4 * 2 ^ q'.primeFactors.card * h_sq := by
  -- Prove a slightly sharper inductive statement tracking whether `2 ∣ m` so the factor of 4
  -- is paid at most once (at `p = 2`).
  suffices hstrong : ∀ (m : ℕ) [NeZero m], 1 ≤ m →
      Nat.gcd (Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs) m = 1 →
      ∃ h_sq : ℕ, h_sq ^ 2 ∣ m ∧
        ((h_sq ^ 2 : ℕ) : ℤ) ∣ (c₂ ^ 2 - 4 * c₁ * c₃) ∧
        ((Finset.univ : Finset (ZMod m)).filter fun r =>
          (c₁ : ZMod m) * r ^ 2 + (c₂ : ZMod m) * r + (c₃ : ZMod m) = 0).card ≤
          (if 2 ∣ m then 4 else 1) * 2 ^ m.primeFactors.card * h_sq by
    obtain ⟨h_sq, h1, h2, h3⟩ := hstrong q' hq' hcop
    refine ⟨h_sq, h1, h2, h3.trans ?_⟩
    have hc : (if 2 ∣ q' then 4 else 1) ≤ 4 := by split_ifs <;> omega
    exact Nat.mul_le_mul_right h_sq (Nat.mul_le_mul_right _ hc)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro _ hm hcopm
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨1, by simp, by simp, ?_⟩
      calc ((Finset.univ : Finset (ZMod 1)).filter _).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
        _ = 1 := by rw [Finset.card_univ, ZMod.card]
        _ ≤ (if 2 ∣ 1 then 4 else 1) * 2 ^ (1 : ℕ).primeFactors.card * 1 := by
            simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, mul_one]; decide
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨hp, he1, hmul, hcop12, hm₂_lt, hm₂_pos, hcard_pf⟩ := prime_pow_split hm2
      set p := m.minFac
      set e := m.factorization p
      set m₁ := p ^ e
      set m₂ := m / m₁
      have : NeZero m₁ := ⟨(pow_pos hp.pos e).ne'⟩
      have : NeZero m₂ := ⟨by omega⟩
      have : NeZero (m₁ * m₂) := ⟨by rw [hmul]; omega⟩
      have hcop₂ : Nat.gcd (Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs) m₂ = 1 := by
        have hdvd : Nat.gcd (Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs) m₂ ∣
            Nat.gcd (Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs) m :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            (dvd_trans (Nat.gcd_dvd_right _ _) (hmul ▸ dvd_mul_left m₂ m₁))
        rw [hcopm] at hdvd
        exact Nat.eq_one_of_dvd_one hdvd
      obtain ⟨h₂, h2sq_m₂, h2sq_Δ, hcard₂⟩ := ih m₂ hm₂_lt hm₂_pos hcop₂
      have hnot_all : ¬ ((p : ℤ) ∣ c₁ ∧ (p : ℤ) ∣ c₂ ∧ (p : ℤ) ∣ c₃) := by
        rintro ⟨h1, h2, h3⟩
        have hd1 : p ∣ Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs :=
          Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2))
            (Int.natCast_dvd.mp h3)
        have hd2 : p ∣ Nat.gcd (Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs) m :=
          Nat.dvd_gcd hd1 (Nat.minFac_dvd m)
        rw [hcopm] at hd2
        have := Nat.le_of_dvd (by decide) hd2
        have := hp.two_le; omega
      set Δ := c₂ ^ 2 - 4 * c₁ * c₃
      have hcm := (card_quad_zmod_congr hmul.symm c₁ c₂ c₃).trans
        (quad_roots_card_mul_of_coprime hcop12 c₁ c₂ c₃)
      -- Local prime-power bound
      by_cases hp2 : p = 2
      · -- `p = 2`: `2 ∣ m` and `¬ (2 ∣ m₂)`.
        have h2m : 2 ∣ m := hp2 ▸ Nat.minFac_dvd m
        have hnot2m₂ : ¬ 2 ∣ m₂ := by
          intro h2
          have h2m₁ : 2 ∣ m₁ := hp2 ▸ dvd_pow_self p (by omega)
          have : 2 ∣ Nat.gcd m₁ m₂ := Nat.dvd_gcd h2m₁ h2
          rw [hcop12.gcd_eq_one] at this; omega
        have hlocal : ∃ h₁ : ℕ, h₁ ^ 2 ∣ m₁ ∧ ((h₁ ^ 2 : ℕ) : ℤ) ∣ Δ ∧
            ((Finset.univ : Finset (ZMod m₁)).filter fun r =>
              (c₁ : ZMod m₁) * r ^ 2 + (c₂ : ZMod m₁) * r + (c₃ : ZMod m₁) = 0).card ≤
              8 * h₁ := by
          by_cases hc1 : (2 : ℤ) ∣ c₁
          · by_cases hc2 : (2 : ℤ) ∣ c₂
            · have hc3 : ¬ (2 : ℤ) ∣ c₃ := fun h => hnot_all ⟨hp2 ▸ hc1, hp2 ▸ hc2, hp2 ▸ h⟩
              refine ⟨1, one_dvd _, by simp, ?_⟩
              have hm1_eq : m₁ = 2 ^ e := by simp only [m₁, hp2]
              rw [card_quad_zmod_congr hm1_eq c₁ c₂ c₃]
              have hz := quad_roots_prime_pow_dvd_ab (e := e) Nat.prime_two he1 c₁ c₂ c₃ hc1 hc2 hc3
              omega
            · refine ⟨1, one_dvd _, by simp, ?_⟩
              have hm1_eq : m₁ = 2 ^ e := by simp only [m₁, hp2]
              rw [card_quad_zmod_congr hm1_eq c₁ c₂ c₃]
              have hle := quad_roots_prime_pow_dvd_a (e := e) Nat.prime_two c₁ c₂ c₃ hc1 hc2
              omega
          · set s := min (e / 2) (maxSqExp 2 (e + 2) Δ)
            refine ⟨2 ^ s, ?_, ?_, ?_⟩
            · rw [← pow_mul, mul_comm]; simpa [m₁, hp2] using Nat.pow_dvd_pow 2 (by omega : 2 * s ≤ e)
            · rw [← pow_mul, mul_comm]
              have hd1 : ((2 ^ (2 * s) : ℕ) : ℤ) ∣ ((2 ^ (2 * maxSqExp 2 (e + 2) Δ) : ℕ) : ℤ) := by
                exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 2 * s ≤ 2 * maxSqExp 2 (e + 2) Δ)
              exact dvd_trans hd1 (maxSqExp_dvd 2 (e + 2) Δ)
            · have hm1_eq : m₁ = 2 ^ e := by simp only [m₁, hp2]
              rw [card_quad_zmod_congr hm1_eq c₁ c₂ c₃]
              exact quad_roots_prime_pow_two_general he1 c₁ c₂ c₃ hc1
        obtain ⟨h₁, h1sq_m₁, h1sq_Δ, hcard₁⟩ := hlocal
        have hcop_h : Nat.Coprime (h₁ ^ 2) (h₂ ^ 2) :=
          (hcop12.coprime_dvd_left h1sq_m₁).coprime_dvd_right h2sq_m₂
        have hsq_Δ : (((h₁ * h₂) ^ 2 : ℕ) : ℤ) ∣ Δ := by
          rw [mul_pow, Nat.cast_mul]
          exact Int.natCast_dvd.mpr
            (hcop_h.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h1sq_Δ) (Int.natCast_dvd.mp h2sq_Δ))
        refine ⟨h₁ * h₂, by rw [mul_pow, ← hmul]; exact mul_dvd_mul h1sq_m₁ h2sq_m₂, hsq_Δ, ?_⟩
        simp only [h2m, hnot2m₂, ↓reduceIte, one_mul] at hcard₂ ⊢
        rw [hcm, hcard_pf, pow_succ]
        calc ((Finset.univ : Finset (ZMod m₁)).filter _).card *
                ((Finset.univ : Finset (ZMod m₂)).filter _).card
            ≤ (8 * h₁) * (2 ^ m₂.primeFactors.card * h₂) := Nat.mul_le_mul hcard₁ hcard₂
          _ = 4 * (2 ^ m₂.primeFactors.card * 2) * (h₁ * h₂) := by ring
      · -- `p` odd (note `p = m.minFac > 2` implies `2 ∤ m` and `2 ∤ m₂`!)
        have hnot2m : ¬ 2 ∣ m := by
          intro h2
          have hle := Nat.minFac_le_of_dvd (by decide) h2
          have := hp.two_le; omega
        have hnot2m₂ : ¬ 2 ∣ m₂ := fun h2 => hnot2m (dvd_trans h2 (hmul ▸ dvd_mul_left m₂ m₁))
        have hlocal : ∃ h₁ : ℕ, h₁ ^ 2 ∣ m₁ ∧ ((h₁ ^ 2 : ℕ) : ℤ) ∣ Δ ∧
            ((Finset.univ : Finset (ZMod m₁)).filter fun r =>
              (c₁ : ZMod m₁) * r ^ 2 + (c₂ : ZMod m₁) * r + (c₃ : ZMod m₁) = 0).card ≤
              2 * h₁ := by
          by_cases hc1 : (p : ℤ) ∣ c₁
          · by_cases hc2 : (p : ℤ) ∣ c₂
            · have hc3 : ¬ (p : ℤ) ∣ c₃ := fun h => hnot_all ⟨hc1, hc2, h⟩
              refine ⟨1, one_dvd _, by simp, ?_⟩
              have hz := quad_roots_prime_pow_dvd_ab (p := p) (e := e) hp he1 c₁ c₂ c₃ hc1 hc2 hc3
              change ((Finset.univ : Finset (ZMod (p ^ e))).filter fun r =>
                (c₁ : ZMod (p ^ e)) * r ^ 2 + (c₂ : ZMod (p ^ e)) * r + (c₃ : ZMod (p ^ e)) = 0).card ≤ 2 * 1
              omega
            · refine ⟨1, one_dvd _, by simp, ?_⟩
              exact (quad_roots_prime_pow_dvd_a hp c₁ c₂ c₃ hc1 hc2).trans (by omega)
          · set s := maxSqExp p e Δ
            have hs_le := maxSqExp_le_half p e Δ
            refine ⟨p ^ s, ?_, ?_, quad_roots_prime_pow_odd hp hp2 he1 c₁ c₂ c₃ hc1⟩
            · rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p (by omega)
            · rw [← pow_mul, mul_comm]; exact maxSqExp_dvd p e Δ
        obtain ⟨h₁, h1sq_m₁, h1sq_Δ, hcard₁⟩ := hlocal
        have hcop_h : Nat.Coprime (h₁ ^ 2) (h₂ ^ 2) :=
          (hcop12.coprime_dvd_left h1sq_m₁).coprime_dvd_right h2sq_m₂
        have hsq_Δ : (((h₁ * h₂) ^ 2 : ℕ) : ℤ) ∣ Δ := by
          rw [mul_pow, Nat.cast_mul]
          exact Int.natCast_dvd.mpr
            (hcop_h.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h1sq_Δ) (Int.natCast_dvd.mp h2sq_Δ))
        refine ⟨h₁ * h₂, by rw [mul_pow, ← hmul]; exact mul_dvd_mul h1sq_m₁ h2sq_m₂, hsq_Δ, ?_⟩
        simp only [hnot2m, hnot2m₂, ↓reduceIte, one_mul] at hcard₂ ⊢
        rw [hcm, hcard_pf, pow_succ]
        calc ((Finset.univ : Finset (ZMod m₁)).filter _).card *
                ((Finset.univ : Finset (ZMod m₂)).filter _).card
            ≤ (2 * h₁) * (2 ^ m₂.primeFactors.card * h₂) := Nat.mul_le_mul hcard₁ hcard₂
          _ = 2 ^ m₂.primeFactors.card * 2 * (h₁ * h₂) := by ring

/-- Lifting a subset of `ZMod q'` to `ZMod q` (where `q' ∣ q`) multiplies cardinality by `q / q'`. -/
lemma zmod_lift_card_le {q q' : ℕ} [NeZero q] [NeZero q'] (hq : 1 ≤ q) (hdvd : q' ∣ q)
    (P : ZMod q' → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (ZMod q)).filter fun r => P (ZMod.castHom hdvd (ZMod q') r)).card ≤
      (q / q') * ((Finset.univ : Finset (ZMod q')).filter P).card := by
  have hq'_pos : 1 ≤ q' := Nat.pos_of_dvd_of_pos hdvd (by omega)
  set S := (Finset.univ : Finset (ZMod q)).filter fun r => P (ZMod.castHom hdvd (ZMod q') r)
  set T := (Finset.univ : Finset (ZMod q')).filter P
  let f : {r : ZMod q // r ∈ S} → {x : ZMod q' // x ∈ T} × Fin (q / q') := fun ⟨r, hr⟩ =>
    (⟨ZMod.castHom hdvd (ZMod q') r, by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hr).2⟩,
     ⟨r.val / q', by
      have hlt : r.val < q := ZMod.val_lt r
      have hmul : q' * (q / q') = q := Nat.mul_div_cancel' hdvd
      exact (Nat.div_lt_iff_lt_mul hq'_pos).mpr (by linarith)⟩)
  have hfinj : Function.Injective f := by
    rintro ⟨r₁, _⟩ ⟨r₂, _⟩ h
    apply Subtype.ext
    have h1 : ZMod.castHom hdvd (ZMod q') r₁ = ZMod.castHom hdvd (ZMod q') r₂ :=
      congrArg (fun z => z.1.1) h
    have hcast_eq : ∀ r : ZMod q, (ZMod.castHom hdvd (ZMod q') r).val = r.val % q' := by
      intro r
      have h0 : ZMod.castHom hdvd (ZMod q') r = ((r.val : ℕ) : ZMod q') := by
        conv_lhs => rw [← ZMod.natCast_zmod_val r]; rw [map_natCast]
      rw [h0, ZMod.val_natCast]
    have hmod : r₁.val % q' = r₂.val % q' := by
      rw [← hcast_eq r₁, ← hcast_eq r₂, h1]
    have hdiv : r₁.val / q' = r₂.val / q' := congrArg (fun z => z.2.1) h
    have hval : r₁.val = r₂.val := by
      rw [← Nat.div_add_mod r₁.val q', ← Nat.div_add_mod r₂.val q', hdiv, hmod]
    exact ZMod.val_injective q hval
  have := Fintype.card_le_of_injective f hfinj
  simpa [Fintype.card_prod, Fintype.card_subtype, mul_comm] using this

/-! ### Part 3: Proof of Lemma 6.2 (`lem_6_2_mod16_quadratic_proved`) -/

/-- Lemma 6.2 (mod-16 quadratic root bound for the reciprocal angle in `(G2)`):
uniform bound `K_C(q; d, h, η₀) ≤ M D + 4 · 4^{ω(q)} τ(q)² (3 η₀ q + 3 M D)`. -/
theorem lem_6_2_mod16_quadratic_proved (q d h M : ℕ) (D η₀ : ℝ)
    (hq : 3 ≤ q) (hd : d ∣ q) (hdD : (d : ℝ) ≤ D)
    (hh1 : 1 ≤ h) (hhM : h ≤ M) (_hMDq : 2 * (M : ℝ) * D < (q : ℝ))
    (hη0 : 0 < η₀) (hη4 : η₀ < 1 / 4)
    (m₀ : (ZMod q)ˣ → (ZMod q)ˣ)
    (hm₀ : ∀ r : (ZMod q)ˣ, ratioGcd q r true = d →
      (m₀ r : ZMod q) * ((r : ZMod q) - 1) = (d : ZMod q)) :
    (Nat.card {r : (ZMod q)ˣ //
      ratioGcd q r true = d ∧
      distToInt ((h : ℝ) *
        ((((m₀ r : ZMod q) * (((r⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀} : ℝ) ≤
    (M : ℝ) * D +
      4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
        (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hD_pos : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hdD
  have hM_pos : 1 ≤ M := by omega
  set b : ℕ := h * d
  have hb_pos : 1 ≤ b := Nat.mul_pos hh1 hd_pos
  have hb_le : (b : ℝ) ≤ (M : ℝ) * D := by
    have hhM_r : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhM
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
    push_cast [b]
    exact mul_le_mul hhM_r hdD hd_nn (by positivity)
  set K : Finset (ZMod q)ˣ := Finset.univ.filter fun r : (ZMod q)ˣ =>
    ratioGcd q r true = d ∧
    distToInt ((h : ℝ) *
      ((((m₀ r : ZMod q) * (((r⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀
  have hK_card : Nat.card {r : (ZMod q)ˣ //
      ratioGcd q r true = d ∧
      distToInt ((h : ℝ) *
        ((((m₀ r : ZMod q) * (((r⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀} =
      K.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hK_card]
  -- Extract the small integer `w` for every `r ∈ K`.
  have hK_quad : ∀ r ∈ K, ∃ w : ℤ,
      |(w : ℝ)| < η₀ * (q : ℝ) ∧
      (w : ZMod q) * (r : ZMod q) ^ 2 - ((w + (b : ℤ) : ℤ) : ZMod q) * (r : ZMod q) -
        ((b : ℤ) : ZMod q) = 0 := by
    intro r hr
    obtain ⟨hgd, hdist⟩ := (Finset.mem_filter.mp hr).2
    set z : ZMod q := (m₀ r : ZMod q) * (((r⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)
    set x : ℝ := (h : ℝ) * ((z.val : ℕ) : ℝ) / (q : ℝ)
    set k : ℤ := round x
    set w : ℤ := (h : ℤ) * (z.val : ℤ) - k * (q : ℤ)
    refine ⟨w, ?_, ?_⟩
    · have hw_div : (w : ℝ) / (q : ℝ) = x - (k : ℝ) := by
        simp only [w, x, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        field_simp [hq_pos.ne']
      have habs : |x - (k : ℝ)| < η₀ := by
        simpa [distToInt, x, k, mul_div_assoc] using hdist
      have hmul : |(w : ℝ)| = |x - (k : ℝ)| * (q : ℝ) := by
        rw [← hw_div, abs_div, abs_of_pos hq_pos, div_mul_cancel₀ _ hq_pos.ne']
      rw [hmul]
      exact mul_lt_mul_of_pos_right habs hq_pos
    · have hw_zmod : (w : ZMod q) = (h : ZMod q) * z := by
        simp only [w, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
                   ZMod.natCast_self, mul_zero, sub_zero]
      have hmul_r : (r : ZMod q) * ((r : ZMod q) - 1) * (w : ZMod q) =
          (b : ZMod q) * ((r : ZMod q) + 1) := by
        rw [hw_zmod]
        have hm0r : (m₀ r : ZMod q) * ((r : ZMod q) - 1) = (d : ZMod q) := hm₀ r hgd
        have hrinv : (r : ZMod q) * ((r⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc (r : ZMod q) * ((r : ZMod q) - 1) * ((h : ZMod q) * z)
            = (h : ZMod q) * ((m₀ r : ZMod q) * ((r : ZMod q) - 1)) *
                ((r : ZMod q) * ((r⁻¹ : (ZMod q)ˣ) : ZMod q) + (r : ZMod q)) := by
                simp only [z]; ring
          _ = (h : ZMod q) * (d : ZMod q) * (1 + (r : ZMod q)) := by rw [hm0r, hrinv]
          _ = (b : ZMod q) * ((r : ZMod q) + 1) := by simp only [b, Nat.cast_mul]; ring
      push_cast
      linear_combination hmul_r
  -- Split `K` into `K0` (`w = 0`, i.e. `b * (r + 1) = 0`) and `K1` (`w ≠ 0`).
  set K0 : Finset (ZMod q)ˣ := K.filter fun r => (b : ZMod q) * ((r : ZMod q) + 1) = 0
  set K1 : Finset (ZMod q)ˣ := K.filter fun r => (b : ZMod q) * ((r : ZMod q) + 1) ≠ 0
  have hK_split : K.card = K0.card + K1.card := (Finset.card_filter_add_card_filter_not _).symm
  -- Bound `K0.card ≤ b ≤ M * D`.
  have hK0_le : (K0.card : ℝ) ≤ (M : ℝ) * D := by
    set g₀ := Nat.gcd b q
    have hg₀_dvd : g₀ ∣ q := Nat.gcd_dvd_right b q
    have hg₀_pos : 1 ≤ g₀ := Nat.gcd_pos_of_pos_left q hb_pos
    have hqg₀_pos : 1 ≤ q / g₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hg₀_dvd) hg₀_pos
    have hK0_nat : K0.card ≤ g₀ := by
      let f : {r : (ZMod q)ˣ // r ∈ K0} → Fin g₀ := fun ⟨r, hr⟩ =>
        ⟨(((r : ZMod q) + 1).val) / (q / g₀), by
          have hlt : ((r : ZMod q) + 1).val < q := ZMod.val_lt _
          have hmul : (q / g₀) * g₀ = q := Nat.div_mul_cancel hg₀_dvd
          exact (Nat.div_lt_iff_lt_mul hqg₀_pos).mpr (by linarith)⟩
      have hfinj : Function.Injective f := by
        rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
        apply Subtype.ext
        apply Units.ext
        have hdvd_one : ∀ r ∈ K0, q / g₀ ∣ ((r : ZMod q) + 1).val := by
          intro r hr
          have hbr := (Finset.mem_filter.mp hr).2
          have hqdvd : q ∣ b * ((r : ZMod q) + 1).val := by
            rw [← ZMod.natCast_eq_zero_iff]
            simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hbr
          have hcop : Nat.Coprime (b / g₀) (q / g₀) := Nat.coprime_div_gcd_div_gcd hg₀_pos
          have h1 : g₀ * (q / g₀) ∣ g₀ * ((b / g₀) * ((r : ZMod q) + 1).val) := by
            rw [Nat.mul_div_cancel' hg₀_dvd, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left b q)]
            exact hqdvd
          have h2 : q / g₀ ∣ (b / g₀) * ((r : ZMod q) + 1).val :=
            (mul_dvd_mul_iff_left (by omega : g₀ ≠ 0)).mp h1
          exact hcop.symm.dvd_of_dvd_mul_left h2
        have hdiv : ((r₁ : ZMod q) + 1).val / (q / g₀) = ((r₂ : ZMod q) + 1).val / (q / g₀) :=
          congrArg Fin.val heq
        have hval : ((r₁ : ZMod q) + 1).val = ((r₂ : ZMod q) + 1).val := by
          rw [← Nat.mul_div_cancel' (hdvd_one r₁ hr₁), ← Nat.mul_div_cancel' (hdvd_one r₂ hr₂), hdiv]
        have hadd : (r₁ : ZMod q) + 1 = (r₂ : ZMod q) + 1 := ZMod.val_injective q hval
        exact add_right_cancel hadd
      have := Fintype.card_le_of_injective f hfinj
      simpa [Fintype.card_subtype] using this
    have hg₀_le : g₀ ≤ b := Nat.le_of_dvd hb_pos (Nat.gcd_dvd_left b q)
    have hK0_b : (K0.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hK0_nat.trans hg₀_le)
    linarith
  -- Bound `K1.card` by unioning over `(g, h_sq) ∈ q.divisors × q.divisors`.
  -- For each `(g, h_sq)`, let `S(g, h_sq)` be the set of `r ∈ K1` witnessing `(g, h_sq)`.
  let A_set (g h_sq : ℕ) : Finset ℤ :=
    let q' := q / g
    let b' := b / g
    let B : ℕ := Nat.floor (η₀ * (q' : ℝ)) + 1
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun a' : ℤ =>
      a' ≠ 0 ∧ |(a' : ℝ)| < η₀ * (q' : ℝ) ∧
      Nat.gcd (Nat.gcd a'.natAbs b') q' = 1 ∧
      ((h_sq ^ 2 : ℕ) : ℤ) ∣ ((a' + 3 * (b' : ℤ)) ^ 2 - 8 * (b' : ℤ) ^ 2)
  let R_set (g h_sq : ℕ) : Finset (ZMod q)ˣ :=
    if hcond : g ∣ q ∧ g ∣ b ∧ Odd h_sq ∧ h_sq ∣ (q / g) then
      have : NeZero (q / g) := ⟨(Nat.div_pos (Nat.le_of_dvd (by omega) hcond.1)
        (Nat.pos_of_dvd_of_pos hcond.1 (by omega))).ne'⟩
      K1.filter fun r => ∃ a' ∈ A_set g h_sq,
        let q' := q / g
        let b' := b / g
        (a' : ZMod q') * (ZMod.castHom (Nat.div_dvd_of_dvd hcond.1) (ZMod q') (r : ZMod q)) ^ 2 +
          (-(a' + (b' : ℤ)) : ZMod q') *
            (ZMod.castHom (Nat.div_dvd_of_dvd hcond.1) (ZMod q') (r : ZMod q)) +
          (-(b' : ℤ) : ZMod q') = 0 ∧
        ((Finset.univ : Finset (ZMod q')).filter fun x =>
          (a' : ZMod q') * x ^ 2 + (-(a' + (b' : ℤ)) : ZMod q') * x + (-(b' : ℤ) : ZMod q') = 0).card ≤
          2 ^ q'.primeFactors.card * h_sq
    else ∅
  -- Every `r ∈ K1` belongs to `R_set g h_sq` for some `g ∈ q.divisors` and `h_sq ∈ q.divisors`.
  have hK1_cover : K1 ⊆ (q.divisors ×ˢ q.divisors).biUnion fun p => R_set p.1 p.2 := by
    intro r hr
    have hrK : r ∈ K := (Finset.mem_filter.mp hr).1
    have hr_ne0 : (b : ZMod q) * ((r : ZMod q) + 1) ≠ 0 := (Finset.mem_filter.mp hr).2
    obtain ⟨w, hw_lt, hw_eq⟩ := hK_quad r hrK
    have hw_ne0 : w ≠ 0 := by
      intro h0
      subst h0
      apply hr_ne0
      push_cast at hw_eq
      linear_combination -hw_eq
    set g := Nat.gcd (Nat.gcd w.natAbs b) q
    have hg_q : g ∣ q := Nat.gcd_dvd_right _ _
    have hg_b : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg_w : g ∣ w.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
    set q' := q / g
    set b' := b / g
    set a' : ℤ := w / (g : ℤ)
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_q) hg_pos
    have ha'_mul : (g : ℤ) * a' = w := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_w)
    have ha'_ne0 : a' ≠ 0 := fun h0 => hw_ne0 (by rw [← ha'_mul, h0, mul_zero])
    have ha'_abs : a'.natAbs = w.natAbs / g := by
      have h1 : g * a'.natAbs = w.natAbs := by
        have := congrArg Int.natAbs ha'_mul
        simpa [Int.natAbs_mul] using this
      rw [← h1, Nat.mul_div_cancel_left _ hg_pos]
    have hcop' : Nat.gcd (Nat.gcd a'.natAbs b') q' = 1 := by
      rw [ha'_abs]
      have h1 : Nat.gcd (w.natAbs / g) (b / g) = Nat.gcd w.natAbs b / g := by
        have hg_wb : g ∣ Nat.gcd w.natAbs b := Nat.gcd_dvd_left _ _
        have hmul_g : g * Nat.gcd (w.natAbs / g) (b / g) = Nat.gcd w.natAbs b := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hg_w, Nat.mul_div_cancel' hg_b]
        rw [← hmul_g, Nat.mul_div_cancel_left _ hg_pos]
      rw [h1]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have : NeZero q' := ⟨by omega⟩
    obtain ⟨h_sq, hodd, hdvd_h, hsq_Δ, hroot_card⟩ :=
      mod16_quad_roots_crt q' hq'_pos a' (b' : ℤ) (by simpa using hcop')
    have hcond : g ∣ q ∧ g ∣ b ∧ Odd h_sq ∧ h_sq ∣ q / g := ⟨hg_q, hg_b, hodd, hdvd_h⟩
    have hg_mem : g ∈ q.divisors := Nat.mem_divisors.mpr ⟨hg_q, by omega⟩
    have hh_mem : h_sq ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨dvd_trans hdvd_h (Nat.div_dvd_of_dvd hg_q), by omega⟩
    simp only [Finset.mem_biUnion, Finset.mem_product]
    refine ⟨(g, h_sq), ⟨hg_mem, hh_mem⟩, ?_⟩
    dsimp only [R_set]
    split_ifs
    simp only [Finset.mem_filter]
    refine ⟨hr, a', ?_, ?_, ?_⟩
    · -- `a' ∈ A_set g h_sq`
      have ha'_lt : |(a' : ℝ)| < η₀ * (q' : ℝ) := by
        have hgr : (0 : ℝ) < (g : ℝ) := by positivity
        have hmul_r : (g : ℝ) * |(a' : ℝ)| = |(w : ℝ)| := by
          rw [← abs_of_pos hgr, ← abs_mul, ← Int.cast_natCast g, ← Int.cast_mul, ha'_mul]
        have hq_mul : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hg_q
        nlinarith
      have hIcc : a' ∈ Finset.Icc (-((Nat.floor (η₀ * (q' : ℝ)) + 1 : ℕ) : ℤ))
          ((Nat.floor (η₀ * (q' : ℝ)) + 1 : ℕ) : ℤ) := by
        simp only [Finset.mem_Icc]
        have hlt_fl : η₀ * (q' : ℝ) < (Nat.floor (η₀ * (q' : ℝ)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h1 : (a' : ℝ) < ((Nat.floor (η₀ * (q' : ℝ)) + 1 : ℕ) : ℝ) := by
          push_cast; linarith [(abs_lt.mp ha'_lt).2]
        have h2 : -((Nat.floor (η₀ * (q' : ℝ)) + 1 : ℕ) : ℝ) < (a' : ℝ) := by
          push_cast; linarith [(abs_lt.mp ha'_lt).1]
        exact ⟨le_of_lt (by exact_mod_cast h2), le_of_lt (by exact_mod_cast h1)⟩
      simp only [A_set, Finset.mem_filter]
      exact ⟨hIcc, ha'_ne0, ha'_lt, hcop', hsq_Δ⟩
    · -- Reduced quadratic congruence mod `q'`
      have hqdvd : (q : ℤ) ∣ w * ((r : ZMod q).val : ℤ) ^ 2 - (w + (b : ℤ)) * ((r : ZMod q).val : ℤ) - (b : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast at hw_eq ⊢; rw [ZMod.natCast_zmod_val]; exact hw_eq
      have hq'dvd : (q' : ℤ) ∣
          a' * ((r : ZMod q).val : ℤ) ^ 2 + (-(a' + (b' : ℤ))) * ((r : ZMod q).val : ℤ) + (-(b' : ℤ)) := by
        have hmul_q : (q : ℤ) = (g : ℤ) * (q' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg_q).symm
        have hmul_b : (b : ℤ) = (g : ℤ) * (b' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg_b).symm
        have hfact : w * ((r : ZMod q).val : ℤ) ^ 2 - (w + (b : ℤ)) * ((r : ZMod q).val : ℤ) - (b : ℤ) =
            (g : ℤ) * (a' * ((r : ZMod q).val : ℤ) ^ 2 + (-(a' + (b' : ℤ))) * ((r : ZMod q).val : ℤ) + (-(b' : ℤ))) := by
          rw [← ha'_mul, hmul_b]; ring
        rw [hmul_q, hfact] at hqdvd
        exact (mul_dvd_mul_iff_left (by positivity : (g : ℤ) ≠ 0)).mp hqdvd
      have h0 : ((a' * ((r : ZMod q).val : ℤ) ^ 2 + (-(a' + (b' : ℤ))) * ((r : ZMod q).val : ℤ) +
          (-(b' : ℤ)) : ℤ) : ZMod q') = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq'dvd
      have hcast_r : ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r : ZMod q) =
          (((r : ZMod q).val : ℕ) : ZMod q') := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (r : ZMod q)]
        rw [map_natCast]
      change (a' : ZMod q') * (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r : ZMod q)) ^ 2 +
        (-(a' + ((b' : ℤ) : ZMod q'))) * (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r : ZMod q)) +
        (-((b' : ℤ) : ZMod q')) = 0
      rw [hcast_r]
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast] using h0
    · change ((Finset.univ : Finset (ZMod q')).filter fun x =>
          (a' : ZMod q') * x ^ 2 + (-(a' + ((b' : ℤ) : ZMod q'))) * x + (-((b' : ℤ) : ZMod q')) = 0).card ≤
        2 ^ q'.primeFactors.card * h_sq
      simpa only [Int.cast_neg, Int.cast_add] using hroot_card
  -- Bound each `(R_set g h_sq).card` by `4 * 4^ω(q) * (3 η₀ q + 3 M D)`.
  have hR_bound : ∀ p ∈ q.divisors ×ˢ q.divisors,
      ((R_set p.1 p.2).card : ℝ) ≤
        4 * (4 : ℝ) ^ q.primeFactors.card * (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) := by
    rintro ⟨g, h_sq⟩ hp
    by_cases hcond : g ∣ q ∧ g ∣ b ∧ Odd h_sq ∧ h_sq ∣ (q / g)
    · obtain ⟨hg_q, hg_b, hodd, hdvd_h⟩ := hcond
      set q' := q / g
      set b' := b / g
      have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_q (by omega)
      have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_q) hg_pos
      have hh_pos : 1 ≤ h_sq := Nat.pos_of_dvd_of_pos hdvd_h hq'_pos
      have hb'_pos : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb_pos hg_b) hg_pos
      have : NeZero q' := ⟨by omega⟩
      have : NeZero (h_sq ^ 2) := ⟨by positivity⟩
      -- If `A_set g h_sq` is empty, `R_set g h_sq` is empty and the bound is trivial.
      by_cases hAne : (A_set g h_sq).Nonempty
      · -- Pick a witness `a₀ ∈ A_set g h_sq` to derive `g * h_sq ≤ η₀ * q + 3 * M * D`
        -- AND `Nat.Coprime (8 * b'^2) (h_sq^2)`!
        have hcond_all : g ∣ q ∧ g ∣ b ∧ Odd h_sq ∧ h_sq ∣ (q / g) := ⟨hg_q, hg_b, hodd, hdvd_h⟩
        obtain ⟨a₀, ha₀⟩ := hAne
        obtain ⟨ha₀_ne0, ha₀_lt, ha₀_cop, ha₀_sq⟩ := (Finset.mem_filter.mp ha₀).2
        have hΔ0_ne0 : (a₀ + 3 * (b' : ℤ)) ^ 2 - 8 * (b' : ℤ) ^ 2 ≠ 0 := by
          intro h0
          exact int_sq_ne_eight_mul_sq (a₀ + 3 * (b' : ℤ)) (b' : ℤ) (by positivity)
            (sub_eq_zero.mp h0)
        -- `h_sq^2 ≤ |(a₀ + 3 b')^2 - 8 b'^2| ≤ (|a₀| + 3 b')^2`, so `h_sq ≤ |a₀| + 3 b'`.
        have hh_le_sum : (h_sq : ℝ) ≤ |(a₀ : ℝ)| + 3 * (b' : ℝ) := by
          have hdvd_nat : h_sq ^ 2 ∣ ((a₀ + 3 * (b' : ℤ)) ^ 2 - 8 * (b' : ℤ) ^ 2).natAbs :=
            Int.natCast_dvd.mp ha₀_sq
          have hdvd_abs : ((h_sq ^ 2 : ℕ) : ℤ) ≤ |(a₀ + 3 * (b' : ℤ)) ^ 2 - 8 * (b' : ℤ) ^ 2| := by
            have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ0_ne0) hdvd_nat
            have hcast : (((a₀ + 3 * (b' : ℤ)) ^ 2 - 8 * (b' : ℤ) ^ 2).natAbs : ℤ) =
                |(a₀ + 3 * (b' : ℤ)) ^ 2 - 8 * (b' : ℤ) ^ 2| := Int.natCast_natAbs _
            rw [← hcast]
            exact_mod_cast hle
          have hsq_le : ((h_sq : ℝ)) ^ 2 ≤ (|(a₀ : ℝ)| + 3 * (b' : ℝ)) ^ 2 := by
            have h1 : (h_sq : ℝ) ^ 2 ≤ |((a₀ : ℝ) + 3 * (b' : ℝ)) ^ 2 - 8 * (b' : ℝ) ^ 2| := by
              exact_mod_cast hdvd_abs
            have h2 : ((a₀ : ℝ) + 3 * (b' : ℝ)) ^ 2 ≤ (|(a₀ : ℝ)| + 3 * (b' : ℝ)) ^ 2 := by
              have habs : |(a₀ : ℝ) + 3 * (b' : ℝ)| ≤ |(a₀ : ℝ)| + 3 * (b' : ℝ) := by
                calc |(a₀ : ℝ) + 3 * (b' : ℝ)| ≤ |(a₀ : ℝ)| + |3 * (b' : ℝ)| := abs_add_le _ _
                  _ = |(a₀ : ℝ)| + 3 * (b' : ℝ) := by
                      rw [abs_of_nonneg (show (0 : ℝ) ≤ 3 * (b' : ℝ) by positivity)]
              nlinarith [sq_abs ((a₀ : ℝ) + 3 * (b' : ℝ)), abs_nonneg ((a₀ : ℝ) + 3 * (b' : ℝ))]
            have h3 : 8 * (b' : ℝ) ^ 2 ≤ (|(a₀ : ℝ)| + 3 * (b' : ℝ)) ^ 2 := by
              have hb'_nn : (0 : ℝ) ≤ (b' : ℝ) := Nat.cast_nonneg b'
              nlinarith [abs_nonneg (a₀ : ℝ), hb'_nn]
            have h4 : |((a₀ : ℝ) + 3 * (b' : ℝ)) ^ 2 - 8 * (b' : ℝ) ^ 2| ≤
                (|(a₀ : ℝ)| + 3 * (b' : ℝ)) ^ 2 := by
              rw [abs_le]
              constructor <;> nlinarith [sq_nonneg ((a₀ : ℝ) + 3 * (b' : ℝ)), sq_nonneg (b' : ℝ)]
            linarith
          nlinarith [abs_nonneg (a₀ : ℝ)]
        have hgh_le : (g : ℝ) * (h_sq : ℝ) ≤ η₀ * (q : ℝ) + 3 * (M : ℝ) * D := by
          have hq_mul : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_q
          have hb_mul : (g : ℝ) * (b' : ℝ) = (b : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_b
          have h1 : (g : ℝ) * (h_sq : ℝ) ≤ (g : ℝ) * (η₀ * (q' : ℝ) + 3 * (b' : ℝ)) := by
            have : (h_sq : ℝ) ≤ η₀ * (q' : ℝ) + 3 * (b' : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
          have h2 : (g : ℝ) * (η₀ * (q' : ℝ) + 3 * (b' : ℝ)) = η₀ * (q : ℝ) + 3 * (b : ℝ) := by
            calc (g : ℝ) * (η₀ * (q' : ℝ) + 3 * (b' : ℝ))
                = η₀ * ((g : ℝ) * (q' : ℝ)) + 3 * ((g : ℝ) * (b' : ℝ)) := by ring
              _ = η₀ * (q : ℝ) + 3 * (b : ℝ) := by rw [hq_mul, hb_mul]
          linarith
        -- Show `Nat.Coprime (8 * b'^2) (h_sq^2)`.
        have hcop_8b : Nat.Coprime (8 * (b' : ℤ) ^ 2).natAbs (h_sq ^ 2) := by
          have hcop_b : Nat.Coprime b' h_sq := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne1
            set p := (Nat.gcd b' h_sq).minFac
            have hp : Nat.Prime p := Nat.minFac_prime hne1
            have hp_b : p ∣ b' := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
            have hp_h : p ∣ h_sq := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
            have hp_q' : p ∣ q' := dvd_trans hp_h hdvd_h
            have hp2_sq : ((p ^ 2 : ℕ) : ℤ) ∣ ((h_sq ^ 2 : ℕ) : ℤ) := by
              exact_mod_cast pow_dvd_pow_of_dvd hp_h 2
            have hp2_Δ : ((p ^ 2 : ℕ) : ℤ) ∣ (a₀ + 3 * (b' : ℤ)) ^ 2 - 8 * (b' : ℤ) ^ 2 :=
              dvd_trans hp2_sq ha₀_sq
            have hp2_8b : ((p ^ 2 : ℕ) : ℤ) ∣ 8 * (b' : ℤ) ^ 2 := by
              have : ((p ^ 2 : ℕ) : ℤ) ∣ (b' : ℤ) ^ 2 := by
                exact_mod_cast pow_dvd_pow_of_dvd hp_b 2
              exact dvd_mul_of_dvd_right this 8
            have hp2_a3b : ((p ^ 2 : ℕ) : ℤ) ∣ (a₀ + 3 * (b' : ℤ)) ^ 2 := by
              have := dvd_add hp2_Δ hp2_8b
              simpa using this
            have hp_a3b : (p : ℤ) ∣ a₀ + 3 * (b' : ℤ) := by
              have := prime_pow_dvd_of_sq_dvd (s := 1) hp (by simpa using hp2_a3b)
              simpa using this
            have hp_a0 : (p : ℤ) ∣ a₀ := by
              have h3b : (p : ℤ) ∣ 3 * (b' : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_b) 3
              have := dvd_sub hp_a3b h3b
              simpa using this
            have hp_gcd : p ∣ Nat.gcd (Nat.gcd a₀.natAbs b') q' :=
              Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp hp_a0) hp_b) hp_q'
            rw [ha₀_cop] at hp_gcd
            have := Nat.le_of_dvd (by decide) hp_gcd
            have := hp.two_le; omega
          have hcop_8 : Nat.Coprime 8 h_sq := by
            have hcop2 : Nat.Coprime 2 h_sq := by
              rw [Nat.prime_two.coprime_iff_not_dvd]
              intro h2
              obtain ⟨k, hk⟩ := hodd; obtain ⟨l, hl⟩ := h2; omega
            simpa using hcop2.pow_left 3
          have hnat : (8 * (b' : ℤ) ^ 2).natAbs = 8 * b' ^ 2 := by
            rw [Int.natAbs_mul, Int.natAbs_pow]; simp
          rw [hnat]
          exact (hcop_8.mul_left (hcop_b.pow_left 2)).pow_right 2
        -- Bound `(A_set g h_sq).card ≤ 2^ω(q) * (2 η₀ q' / h_sq^2 + 1)`.
        have hA_card : ((A_set g h_sq).card : ℝ) ≤
            (2 : ℝ) ^ q.primeFactors.card * (2 * η₀ * (q' : ℝ) / (h_sq : ℝ) ^ 2 + 1) := by
          set C : ℤ := 8 * (b' : ℤ) ^ 2
          set X : Finset (ZMod (h_sq ^ 2)) :=
            Finset.univ.filter fun x => x ^ 2 = (C : ZMod (h_sq ^ 2))
          have hX_le : X.card ≤ 2 ^ (h_sq ^ 2).primeFactors.card :=
            sq_roots_zmod_odd_coprime_le (h_sq ^ 2) (Nat.one_le_pow 2 h_sq hh_pos) (hodd.pow) C hcop_8b
          have hpf_h : (h_sq ^ 2).primeFactors.card ≤ q.primeFactors.card := by
            rw [Nat.primeFactors_pow h_sq (by decide)]
            exact Finset.card_le_card
              (Nat.primeFactors_mono (dvd_trans hdvd_h (Nat.div_dvd_of_dvd hg_q)) (by omega))
          have hX_le_q : X.card ≤ 2 ^ q.primeFactors.card :=
            hX_le.trans (Nat.pow_le_pow_right (by decide) hpf_h)
          -- Partition `A_set g h_sq` by `x = (a' + 3 b' : ZMod (h_sq^2)) ∈ X`.
          set B_int : ℕ := Nat.floor (η₀ * (q' : ℝ)) + 1
          have hA_sub : A_set g h_sq ⊆ X.biUnion fun x =>
              (Finset.Icc (-(B_int : ℤ)) (B_int : ℤ)).filter fun a' : ℤ =>
                |(a' : ℝ)| < η₀ * (q' : ℝ) ∧ (a' : ZMod (h_sq ^ 2)) = x - ((3 * (b' : ℤ) : ℤ) : ZMod (h_sq ^ 2)) := by
            intro a' ha'
            simp only [A_set, Finset.mem_filter] at ha'
            obtain ⟨hIcc, _, ha'_lt, _, ha'_sq⟩ := ha'
            set x : ZMod (h_sq ^ 2) := ((a' + 3 * (b' : ℤ) : ℤ) : ZMod (h_sq ^ 2))
            have hx_mem : x ∈ X := by
              simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, C, x]
              have h0 : (((a' + 3 * (b' : ℤ)) ^ 2 - 8 * (b' : ℤ) ^ 2 : ℤ) : ZMod (h_sq ^ 2)) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha'_sq
              push_cast at h0 ⊢
              exact sub_eq_zero.mp h0
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            refine ⟨x, hx_mem, hIcc, ha'_lt, ?_⟩
            simp only [x, Int.cast_add]; ring
          have hcard_bi : ((A_set g h_sq).card : ℝ) ≤
              ∑ x ∈ X, (((Finset.Icc (-(B_int : ℤ)) (B_int : ℤ)).filter fun a' : ℤ =>
                |(a' : ℝ)| < η₀ * (q' : ℝ) ∧
                  (a' : ZMod (h_sq ^ 2)) = x - ((3 * (b' : ℤ) : ℤ) : ZMod (h_sq ^ 2))).card : ℝ) := by
            have hnat : (A_set g h_sq).card ≤
                ∑ x ∈ X, ((Finset.Icc (-(B_int : ℤ)) (B_int : ℤ)).filter fun a' : ℤ =>
                  |(a' : ℝ)| < η₀ * (q' : ℝ) ∧
                    (a' : ZMod (h_sq ^ 2)) = x - ((3 * (b' : ℤ) : ℤ) : ZMod (h_sq ^ 2))).card :=
              (Finset.card_le_card hA_sub).trans Finset.card_biUnion_le
            exact_mod_cast hnat
          calc ((A_set g h_sq).card : ℝ)
              ≤ ∑ _x ∈ X, (2 * (η₀ * (q' : ℝ)) / ((h_sq ^ 2 : ℕ) : ℝ) + 1) := by
                refine hcard_bi.trans (Finset.sum_le_sum fun x _ => ?_)
                exact int_interval_mod_card_le (h_sq ^ 2) (Nat.one_le_pow 2 h_sq hh_pos) (η₀ * (q' : ℝ))
                  (by positivity) _
            _ = (X.card : ℝ) * (2 * η₀ * (q' : ℝ) / (h_sq : ℝ) ^ 2 + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
            _ ≤ (2 : ℝ) ^ q.primeFactors.card * (2 * η₀ * (q' : ℝ) / (h_sq : ℝ) ^ 2 + 1) := by
                apply mul_le_mul_of_nonneg_right
                · exact_mod_cast hX_le_q
                · positivity
        -- Bound `(R_set g h_sq).card ≤ (A_set g h_sq).card * (g * 2^ω(q) * h_sq)`.
        have hR_le_A : (R_set g h_sq).card ≤
            (A_set g h_sq).card * (g * (2 ^ q.primeFactors.card * h_sq)) := by
          let F (a' : ℤ) : Finset (ZMod q)ˣ :=
            if ((Finset.univ : Finset (ZMod q')).filter fun x =>
                (a' : ZMod q') * x ^ 2 + (-(a' + (b' : ℤ)) : ZMod q') * x + (-(b' : ℤ) : ZMod q') = 0).card ≤
                2 ^ q'.primeFactors.card * h_sq then
              Finset.univ.filter fun r : (ZMod q)ˣ =>
                (a' : ZMod q') * (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r : ZMod q)) ^ 2 +
                  (-(a' + (b' : ℤ)) : ZMod q') *
                    (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r : ZMod q)) +
                  (-(b' : ℤ) : ZMod q') = 0
            else ∅
          have hsub : R_set g h_sq ⊆ (A_set g h_sq).biUnion F := by
            intro r hr
            dsimp only [R_set] at hr
            split_ifs at hr
            simp only [Finset.mem_filter] at hr
            obtain ⟨_, a', ha', hreq, hcard_le⟩ := hr
            simp only [Finset.mem_biUnion]
            refine ⟨a', ha', ?_⟩
            dsimp only [F]
            rw [ite_eq_left_iff.mpr (fun h => absurd hcard_le h)]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hreq
          have hpf_q' : q'.primeFactors.card ≤ q.primeFactors.card :=
            Finset.card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg_q) (by omega))
          calc (R_set g h_sq).card
              ≤ ((A_set g h_sq).biUnion F).card := Finset.card_le_card hsub
            _ ≤ ∑ a' ∈ A_set g h_sq, (F a').card := Finset.card_biUnion_le
            _ ≤ ∑ _a' ∈ A_set g h_sq, (g * (2 ^ q.primeFactors.card * h_sq)) := by
                apply Finset.sum_le_sum
                intro a' _
                by_cases hc : ((Finset.univ : Finset (ZMod q')).filter fun x =>
                    (a' : ZMod q') * x ^ 2 + (-(a' + (b' : ℤ)) : ZMod q') * x +
                      (-(b' : ℤ) : ZMod q') = 0).card ≤ 2 ^ q'.primeFactors.card * h_sq
                · simp only [F, hc, ↓reduceIte]
                  -- Inject `(ZMod q)ˣ` into `ZMod q` via `Units.val`, then apply `zmod_lift_card_le`.
                  let P : ZMod q' → Prop := fun x =>
                    (a' : ZMod q') * x ^ 2 + (-(a' + (b' : ℤ)) : ZMod q') * x + (-(b' : ℤ) : ZMod q') = 0
                  have hval_le :
                      (Finset.univ.filter fun r : (ZMod q)ˣ =>
                        P (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r : ZMod q))).card ≤
                      (Finset.univ.filter fun r : ZMod q =>
                        P (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') r)).card := by
                    let gmap : {r : (ZMod q)ˣ // P (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r : ZMod q))} →
                        {r : ZMod q // P (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') r)} :=
                      fun ⟨r, hr⟩ => ⟨(r : ZMod q), hr⟩
                    have hginj : Function.Injective gmap := fun ⟨r₁, _⟩ ⟨r₂, _⟩ h =>
                      Subtype.ext (Units.ext (congrArg Subtype.val h))
                    have := Fintype.card_le_of_injective gmap hginj
                    rwa [Fintype.card_subtype, Fintype.card_subtype] at this
                  have hlift := zmod_lift_card_le (by omega : 1 ≤ q) (Nat.div_dvd_of_dvd hg_q) P
                  have hdiv_eq : q / q' = g := by
                    have hmul := Nat.mul_div_cancel' hg_q
                    rw [← hmul, Nat.mul_div_cancel _ hq'_pos]
                  rw [hdiv_eq] at hlift
                  calc (Finset.univ.filter fun r : (ZMod q)ˣ =>
                          P (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r : ZMod q))).card
                      ≤ g * (Finset.univ.filter P).card := hval_le.trans hlift
                    _ ≤ g * (2 ^ q'.primeFactors.card * h_sq) := Nat.mul_le_mul_left g hc
                    _ ≤ g * (2 ^ q.primeFactors.card * h_sq) :=
                        Nat.mul_le_mul_left g (Nat.mul_le_mul_right h_sq (Nat.pow_le_pow_right (by decide) hpf_q'))
                · dsimp only [F]; rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]; simp
            _ = (A_set g h_sq).card * (g * (2 ^ q.primeFactors.card * h_sq)) := by simp
        -- Combine `hR_le_A`, `hA_card`, and `hgh_le`!
        have hR_r : ((R_set g h_sq).card : ℝ) ≤
            ((A_set g h_sq).card : ℝ) * ((g : ℝ) * ((2 : ℝ) ^ q.primeFactors.card * (h_sq : ℝ))) := by
          exact_mod_cast hR_le_A
        have hq_mul : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_q
        have hh_ge1 : (1 : ℝ) ≤ (h_sq : ℝ) := by exact_mod_cast hh_pos
        have h4pow : (2 : ℝ) ^ q.primeFactors.card * (2 : ℝ) ^ q.primeFactors.card =
            (4 : ℝ) ^ q.primeFactors.card := by
          rw [← mul_pow]; norm_num
        have hprod_le :
            (2 * η₀ * (q' : ℝ) / (h_sq : ℝ) ^ 2 + 1) * ((g : ℝ) * (h_sq : ℝ)) ≤
              3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D := by
          have hexp : (2 * η₀ * (q' : ℝ) / (h_sq : ℝ) ^ 2 + 1) * ((g : ℝ) * (h_sq : ℝ)) =
              2 * η₀ * (q : ℝ) / (h_sq : ℝ) + (g : ℝ) * (h_sq : ℝ) := by
            have hh0 : (h_sq : ℝ) ≠ 0 := by positivity
            calc (2 * η₀ * (q' : ℝ) / (h_sq : ℝ) ^ 2 + 1) * ((g : ℝ) * (h_sq : ℝ))
                = 2 * η₀ * ((g : ℝ) * (q' : ℝ)) / (h_sq : ℝ) + (g : ℝ) * (h_sq : ℝ) := by
                  field_simp [hh0]
              _ = 2 * η₀ * (q : ℝ) / (h_sq : ℝ) + (g : ℝ) * (h_sq : ℝ) := by rw [hq_mul]
          rw [hexp]
          have hdiv_le : 2 * η₀ * (q : ℝ) / (h_sq : ℝ) ≤ 2 * η₀ * (q : ℝ) :=
            div_le_self (by positivity) hh_ge1
          linarith
        calc ((R_set g h_sq).card : ℝ)
            ≤ ((2 : ℝ) ^ q.primeFactors.card * (2 * η₀ * (q' : ℝ) / (h_sq : ℝ) ^ 2 + 1)) *
                ((g : ℝ) * ((2 : ℝ) ^ q.primeFactors.card * (h_sq : ℝ))) :=
              hR_r.trans (mul_le_mul_of_nonneg_right hA_card (by positivity))
          _ = (4 : ℝ) ^ q.primeFactors.card *
                ((2 * η₀ * (q' : ℝ) / (h_sq : ℝ) ^ 2 + 1) * ((g : ℝ) * (h_sq : ℝ))) := by
              rw [← h4pow]; ring
          _ ≤ (4 : ℝ) ^ q.primeFactors.card * (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ ≤ 4 * (4 : ℝ) ^ q.primeFactors.card * (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) := by
              have : 0 ≤ (4 : ℝ) ^ q.primeFactors.card * (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) := by
                positivity
              linarith
      · -- `A_set g h_sq = ∅` → `R_set g h_sq = ∅`.
        have hcond_all : g ∣ q ∧ g ∣ b ∧ Odd h_sq ∧ h_sq ∣ (q / g) := ⟨hg_q, hg_b, hodd, hdvd_h⟩
        have hRemp : R_set g h_sq = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          dsimp only [R_set] at hr
          split_ifs at hr
          simp only [Finset.mem_filter] at hr
          obtain ⟨_, a', ha', _, _⟩ := hr
          exact hAne ⟨a', ha'⟩
        rw [hRemp, Finset.card_empty, Nat.cast_zero]
        positivity
    · simp only [R_set, hcond, ↓reduceDIte, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Sum `hR_bound` over `q.divisors ×ˢ q.divisors`.
  have hK1_le : (K1.card : ℝ) ≤
      4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
        (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) := by
    have hnat : K1.card ≤ ∑ p ∈ q.divisors ×ˢ q.divisors, (R_set p.1 p.2).card :=
      (Finset.card_le_card hK1_cover).trans Finset.card_biUnion_le
    have hr : (K1.card : ℝ) ≤ ∑ p ∈ q.divisors ×ˢ q.divisors, ((R_set p.1 p.2).card : ℝ) := by
      exact_mod_cast hnat
    calc (K1.card : ℝ)
        ≤ ∑ _p ∈ q.divisors ×ˢ q.divisors,
            (4 * (4 : ℝ) ^ q.primeFactors.card * (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D)) :=
          hr.trans (Finset.sum_le_sum hR_bound)
      _ = ((q.divisors ×ˢ q.divisors).card : ℝ) *
            (4 * (4 : ℝ) ^ q.primeFactors.card * (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
            (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) := by
          rw [Finset.card_product, Nat.cast_mul]; ring
  have hK_split_r : (K.card : ℝ) = (K0.card : ℝ) + (K1.card : ℝ) := by exact_mod_cast hK_split
  linarith

end LauretLinowitz.Proofs
