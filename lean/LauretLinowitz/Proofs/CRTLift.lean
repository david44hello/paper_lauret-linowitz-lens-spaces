module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.Genericity
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Units

@[expose] public section

/-!
# Lemma 4.1: Sign-Equivariant CRT Spike-Multiplier Lift

Proves `lem_4_1_crt_lift_proved`: for every `q ≥ 3`, `r ∈ (ℤ / qℤ)ˣ`, and `σ ∈ {±1}`
with `r ≠ σ`, the unit `crtMultiplier q r σ` satisfies
`m(r, σ) * (r - σ) = gcd(r - σ, q)` in `ZMod q` and `m(-r, -σ) = -m(r, σ)`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz

private lemma nat_gcd_neg_val (q : ℕ) [NeZero q] (x : ZMod q) :
    Nat.gcd (-x).val q = Nat.gcd x.val q := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    have hlt : x.val < q := ZMod.val_lt x
    have hneg : (-x).val = q - x.val := by
      have h1 : (q - x.val : ℕ) < q := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne q)) hpos
      have h2 : ((q - x.val : ℕ) : ZMod q) = -x := by
        rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [← h2, ZMod.val_natCast_of_lt h1]
    rw [hneg]
    have hadd : q - x.val + x.val = q := Nat.sub_add_cancel (le_of_lt hlt)
    have h1 : Nat.gcd (q - x.val) q ∣ x.val := by
      have hd1 : Nat.gcd (q - x.val) q ∣ q - x.val := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (q - x.val) q ∣ q - x.val + x.val := by
        simpa only [hadd] using Nat.gcd_dvd_right (q - x.val) q
      exact (Nat.dvd_add_right hd1).mp hd2
    have h2 : Nat.gcd x.val q ∣ q - x.val := by
      have hd1 : Nat.gcd x.val q ∣ x.val := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd x.val q ∣ q := Nat.gcd_dvd_right _ _
      exact Nat.dvd_sub hd2 hd1
    exact Nat.dvd_antisymm
      (Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd h2 (Nat.gcd_dvd_right _ _))

private lemma exists_unit_mul_eq_gcd (q : ℕ) (hq : 1 ≤ q) (a : ℕ) :
    ∃ m : (ZMod q)ˣ, (m : ZMod q) * (a : ZMod q) = (Nat.gcd a q : ZMod q) := by
  have : NeZero q := ⟨by omega⟩
  set d := Nat.gcd a q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a (by omega)
  have hd_a : d ∣ a := Nat.gcd_dvd_left a q
  have hd_q : d ∣ q := Nat.gcd_dvd_right a q
  set a' := a / d
  set q' := q / d
  have ha_eq : a = d * a' := (Nat.mul_div_cancel' hd_a).symm
  have hq_eq : q = d * q' := (Nat.mul_div_cancel' hd_q).symm
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (by omega) hd_q) hd_pos
  have hcop : Nat.Coprime a' q' := Nat.coprime_div_gcd_div_gcd hd_pos
  -- Bezout inverse u of a' modulo q'
  have : NeZero q' := ⟨by omega⟩
  let uUnit : (ZMod q')ˣ := ZMod.unitOfCoprime a' hcop
  set u : ℕ := ((uUnit⁻¹ : (ZMod q')ˣ) : ZMod q').val
  have hu_mul : (u : ZMod q') * (a' : ZMod q') = 1 := by
    change (((uUnit⁻¹ : (ZMod q')ˣ) : ZMod q').val : ZMod q') * (a' : ZMod q') = 1
    rw [ZMod.natCast_zmod_val]
    have ha' : (a' : ZMod q') = (uUnit : ZMod q') := rfl
    rw [ha']
    exact_mod_cast Units.inv_mul uUnit
  have hu_cop : Nat.Coprime u q' := by
    have h1 : IsUnit (u : ZMod q') := by
      rw [ZMod.natCast_zmod_val]
      exact Units.isUnit uUnit⁻¹
    exact (ZMod.isUnit_iff_coprime u q').mp h1
  -- Lift u mod q' to m mod q coprime to q using CRT against P = prod_{p | q, p ∤ q'} p
  set P : ℕ := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ q'), p
  have hcop_q'P : Nat.Coprime q' P := by
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact (hp.1.1.coprime_iff_not_dvd.mpr hp.2).symm
  let crt := Nat.chineseRemainder hcop_q'P u 1
  set m : ℕ := crt.val
  have hm_mod_q' : m ≡ u [MOD q'] := crt.property.1
  have hm_mod_P : m ≡ 1 [MOD P] := crt.property.2
  have hm_cop_q : Nat.Coprime m q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_m : p ∣ m := dvd_trans hp_dvd (Nat.gcd_dvd_left m q)
    have hp_q : p ∣ q := dvd_trans hp_dvd (Nat.gcd_dvd_right m q)
    by_cases hp_q' : p ∣ q'
    · have hmod : m ≡ u [MOD p] := hm_mod_q'.of_dvd hp_q'
      have hp_u : p ∣ u := (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hp_m
      have hp_gcd : p ∣ Nat.gcd u q' := Nat.dvd_gcd hp_u hp_q'
      rw [hu_cop.gcd_eq_one] at hp_gcd
      exact hp_prime.not_dvd_one hp_gcd
    · have hp_mem : p ∈ q.primeFactors.filter (fun p => ¬ p ∣ q') := by
        simp only [Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hp_prime, hp_q, by omega⟩, hp_q'⟩
      have hp_P : p ∣ P := Finset.dvd_prod_of_mem _ hp_mem
      have hmod : m ≡ 1 [MOD p] := hm_mod_P.of_dvd hp_P
      have hp_one : p ∣ 1 := (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hp_m
      exact hp_prime.not_dvd_one hp_one
  refine ⟨ZMod.unitOfCoprime m hm_cop_q, ?_⟩
  change (m : ZMod q) * (a : ZMod q) = (d : ZMod q)
  have hm_eq_u : (m : ZMod q') = (u : ZMod q') := (ZMod.natCast_eq_natCast_iff m u q').mpr hm_mod_q'
  have hma'_mod : ((m * a' : ℕ) : ZMod q') = ((1 : ℕ) : ZMod q') := by
    push_cast
    rw [hm_eq_u, hu_mul]
  have hma'_modeq : m * a' ≡ 1 [MOD q'] := (ZMod.natCast_eq_natCast_iff (m * a') 1 q').mp hma'_mod
  have hdma_modeq : d * (m * a') ≡ d * 1 [MOD d * q'] := Nat.ModEq.mul_left' d hma'_modeq
  have hma_modeq : m * a ≡ d [MOD q] := by
    rw [ha_eq, hq_eq]
    simpa [mul_left_comm, mul_comm, mul_assoc] using hdma_modeq
  exact_mod_cast (ZMod.natCast_eq_natCast_iff (m * a) d q).mpr hma_modeq

theorem lem_4_1_crt_lift_proved (q : ℕ) (hq : 3 ≤ q) (r : (ZMod q)ˣ) (σ : Bool)
    (_hr : (r : ZMod q) ≠ signZMod σ) :
    (crtMultiplier q r σ : ZMod q) * ((r : ZMod q) - signZMod σ) = (ratioGcd q r σ : ZMod q) ∧
    crtMultiplier q (-r) (!σ) = -(crtMultiplier q r σ) := by
  have : NeZero q := ⟨by omega⟩
  have hpos : ∀ r' : (ZMod q)ˣ,
      (crtMultiplierPos q r' : ZMod q) * ((r' : ZMod q) - 1) = (ratioGcd q r' true : ZMod q) := by
    intro r'
    have hex : ∃ m : (ZMod q)ˣ,
        (m : ZMod q) * ((r' : ZMod q) - 1) = (ratioGcd q r' true : ZMod q) := by
      obtain ⟨m, hm⟩ := exists_unit_mul_eq_gcd q (by omega) (((r' : ZMod q) - 1).val)
      refine ⟨m, ?_⟩
      simpa [ratioGcd, signZMod, ZMod.natCast_zmod_val] using hm
    unfold crtMultiplierPos
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  constructor
  · cases σ
    · simp only [crtMultiplier, Bool.false_eq_true, ↓reduceIte, Units.val_neg, signZMod]
      have h1 := hpos (-r)
      have h2 : (-((crtMultiplierPos q (-r) : ZMod q))) * ((r : ZMod q) - (-1)) =
          (crtMultiplierPos q (-r) : ZMod q) * (((-r : (ZMod q)ˣ) : ZMod q) - 1) := by
        simp only [Units.val_neg]
        ring
      rw [h2, h1]
      congr 1
      simp only [ratioGcd, signZMod, ↓reduceIte, Bool.false_eq_true, Units.val_neg]
      have hneg : -(r : ZMod q) - 1 = -((r : ZMod q) - (-1)) := by ring
      rw [hneg]
      exact nat_gcd_neg_val q ((r : ZMod q) - (-1))
    · simp only [crtMultiplier, ↓reduceIte, signZMod]
      exact hpos r
  · cases σ <;> simp [crtMultiplier]

end LauretLinowitz.Proofs
