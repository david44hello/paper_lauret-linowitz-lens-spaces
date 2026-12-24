module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.Genericity
public import LauretLinowitz.Proofs.CRTLift
public import LauretLinowitz.Proofs.FejerAndPrimes
public import LauretLinowitz.Proofs.BandLadder
public import LauretLinowitz.Proofs.Mod16Quadratic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic

@[expose] public section

/-!
# Uniform Composite-Modulus Bad-Set Density Bounds (Theorem 6.3 and Remark 6.4)

Proves:
- `thm_6_3_bad_density_proved`: uniform bad-set density estimate across all `α > 0`
  (`α + 2κ < 1/5`) and `η > 0` for `q ≥ q₂(n, κ)`.
- `rem_6_4_lmr_family_proved`: compatibility remark `gcd(r t, r² t) = r t ≥ √(r² t)`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz

/-! ### Part 1: Reusable Counting Helpers -/

/-- If for every assignment to coordinates `≠ k` there are at most `K` choices of `s k` satisfying
`P s`, then `#{s : Omega n q | P s} ≤ K * φ(q)^{n - 1}`. -/
private lemma card_omega_filter_of_coord_bound {n q : ℕ} [NeZero q] (k : Fin n)
    (P : Omega n q → Prop) [DecidablePred P] (K : ℕ)
    (hK : ∀ rest : {j : Fin n // j ≠ k} → (ZMod q)ˣ,
      ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
        P (fun j => if h : j = k then x else rest ⟨j, h⟩)).card ≤ K) :
    ((Finset.univ : Finset (Omega n q)).filter P).card ≤ K * (Nat.totient q) ^ (n - 1) := by
  classical
  -- Split `Omega n q ≃ ({j // j ≠ k} → (ZMod q)ˣ) × (ZMod q)ˣ`.
  let e : Omega n q ≃ ({j : Fin n // j ≠ k} → (ZMod q)ˣ) × (ZMod q)ˣ :=
    { toFun := fun s => (fun j => s j.1, s k)
      invFun := fun p j => if h : j = k then p.2 else p.1 ⟨j, h⟩
      left_inv := fun s => by
        funext j; by_cases h : j = k <;> simp [h]
      right_inv := fun ⟨rest, x⟩ => by
        apply Prod.ext
        · funext ⟨j, hj⟩; simp [hj]
        · simp }
  let S := (Finset.univ : Finset (Omega n q)).filter P
  have hcard_eq : S.card =
      ∑ rest : ({j : Fin n // j ≠ k} → (ZMod q)ˣ),
        ((Finset.univ : Finset (ZMod q)ˣ).filter fun x => P (e.symm (rest, x))).card := by
    let T : Finset (({j : Fin n // j ≠ k} → (ZMod q)ˣ) × (ZMod q)ˣ) :=
      Finset.univ.filter fun p => P (e.symm p)
    have hST : S.card = T.card := by
      refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
      · intro s hs
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        simpa using hs
      · intro s₁ _ s₂ _ h; exact e.injective h
      · intro p hp
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨e.symm p, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp,
               e.apply_symm_apply p⟩
    rw [hST]
    have hT_bi : T = (Finset.univ : Finset ({j : Fin n // j ≠ k} → (ZMod q)ˣ)).biUnion
        fun rest => ((Finset.univ : Finset (ZMod q)ˣ).filter fun x => P (e.symm (rest, x))).map
          ⟨fun x => (rest, x), fun x₁ x₂ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨rest, x⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h; exact ⟨rest, x, h, rfl⟩
      · rintro ⟨r', x', h, heq⟩
        have h1 : r' = rest := congrArg Prod.fst heq
        have h2 : x' = x := congrArg Prod.snd heq
        subst h1; subst h2; exact h
    rw [hT_bi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro rest _
      rw [Finset.card_map]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h⟩ := hp₂
      exact hne (Prod.mk.inj h).1.symm
  rw [hcard_eq]
  have hcard_rest : Fintype.card ({j : Fin n // j ≠ k} → (ZMod q)ˣ) = (Nat.totient q) ^ (n - 1) := by
    rw [Fintype.card_fun, ZMod.card_units_eq_totient, Fintype.card_subtype_compl,
        Fintype.card_fin]
    simp [Fintype.card_unique]
  calc ∑ rest : ({j : Fin n // j ≠ k} → (ZMod q)ˣ),
          ((Finset.univ : Finset (ZMod q)ˣ).filter fun x => P (e.symm (rest, x))).card
      ≤ ∑ _rest : ({j : Fin n // j ≠ k} → (ZMod q)ˣ), K :=
        Finset.sum_le_sum fun rest _ => hK rest
    _ = Fintype.card ({j : Fin n // j ≠ k} → (ZMod q)ˣ) * K := by simp
    _ = K * (Nat.totient q) ^ (n - 1) := by rw [hcard_rest, mul_comm]

/-- Ratio specialization: if `#{r : (ZMod q)ˣ | Q r} ≤ K`, then for any `i ≠ j`,
`#{s : Omega n q | Q (s i * (s j)⁻¹)} ≤ K * φ(q)^{n - 1}`. -/
private lemma card_omega_filter_ratio {n q : ℕ} [NeZero q] {i j : Fin n} (hij : i ≠ j)
    (Q : (ZMod q)ˣ → Prop) [DecidablePred Q] (K : ℕ)
    (hK : ((Finset.univ : Finset (ZMod q)ˣ).filter Q).card ≤ K) :
    ((Finset.univ : Finset (Omega n q)).filter fun s => Q (s i * (s j)⁻¹)).card ≤
      K * (Nat.totient q) ^ (n - 1) := by
  apply card_omega_filter_of_coord_bound i (fun s => Q (s i * (s j)⁻¹)) K
  intro rest
  set sj : (ZMod q)ˣ := rest ⟨j, hij.symm⟩
  have hbij :
      ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
        Q ((if h : i = i then x else rest ⟨i, h⟩) *
           (if h : j = i then x else rest ⟨j, h⟩)⁻¹)).card =
      ((Finset.univ : Finset (ZMod q)ˣ).filter Q).card := by
    refine Finset.card_bij (fun x _ => x * sj⁻¹) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, hij.symm] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h; exact mul_right_cancel h
    · intro r hr
      refine ⟨r * sj, ?_, by simp [mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, hij.symm] at hr ⊢
      simpa [sj, mul_assoc] using hr
  rw [hbij]
  exact hK

/-- Linear congruence bound in `(ZMod q)ˣ`: for `c : ℤ` and `C : ZMod q`,
`#{r : (ZMod q)ˣ | (c : ZMod q) * r = C} ≤ Nat.gcd c.natAbs q`. -/
private lemma card_linear_zmod_units_le {q : ℕ} [NeZero q] (hq : 1 ≤ q) (c : ℤ) (C : ZMod q) :
    ((Finset.univ : Finset (ZMod q)ˣ).filter fun r : (ZMod q)ˣ =>
      (c : ZMod q) * (r : ZMod q) = C).card ≤ Nat.gcd c.natAbs q := by
  set g := Nat.gcd c.natAbs q
  have hg_dvd : g ∣ q := Nat.gcd_dvd_right _ _
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hqg_pos : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg_pos
  set S := (Finset.univ : Finset (ZMod q)ˣ).filter fun r : (ZMod q)ˣ =>
    (c : ZMod q) * (r : ZMod q) = C
  by_cases hne : S.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne
    have hr₀_eq : (c : ZMod q) * (r₀ : ZMod q) = C := (Finset.mem_filter.mp hr₀).2
    have hdiff_dvd : ∀ r ∈ S, q / g ∣ ((r : ZMod q) - (r₀ : ZMod q)).val := by
      intro r hr
      have hr_eq : (c : ZMod q) * (r : ZMod q) = C := (Finset.mem_filter.mp hr).2
      have hmul0 : (c : ZMod q) * ((r : ZMod q) - (r₀ : ZMod q)) = 0 := by
        linear_combination hr_eq - hr₀_eq
      have hqdvd : (q : ℤ) ∣ c * (((r : ZMod q) - (r₀ : ZMod q)).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [ZMod.natCast_zmod_val]; exact hmul0
      have hnat : q ∣ c.natAbs * ((r : ZMod q) - (r₀ : ZMod q)).val := by
        have h := Int.natCast_dvd.mp hqdvd
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hcop : Nat.Coprime (c.natAbs / g) (q / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have h1 : g * (q / g) ∣ g * ((c.natAbs / g) * ((r : ZMod q) - (r₀ : ZMod q)).val) := by
        rw [Nat.mul_div_cancel' hg_dvd, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        exact hnat
      exact hcop.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by omega : g ≠ 0)).mp h1)
    let f : {r : (ZMod q)ˣ // r ∈ S} → Fin g := fun ⟨r, hr⟩ =>
      ⟨((r : ZMod q) - (r₀ : ZMod q)).val / (q / g), by
        have hlt := ZMod.val_lt ((r : ZMod q) - (r₀ : ZMod q))
        have hmul : (q / g) * g = q := Nat.div_mul_cancel hg_dvd
        exact (Nat.div_lt_iff_lt_mul hqg_pos).mpr (by linarith)⟩
    have hfinj : Function.Injective f := by
      rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h
      apply Subtype.ext; apply Units.ext
      have hdiv : ((r₁ : ZMod q) - (r₀ : ZMod q)).val / (q / g) =
          ((r₂ : ZMod q) - (r₀ : ZMod q)).val / (q / g) := congrArg Fin.val h
      have hval : ((r₁ : ZMod q) - (r₀ : ZMod q)).val = ((r₂ : ZMod q) - (r₀ : ZMod q)).val := by
        rw [← Nat.mul_div_cancel' (hdiff_dvd r₁ hr₁), ← Nat.mul_div_cancel' (hdiff_dvd r₂ hr₂), hdiv]
      have hsub := ZMod.val_injective q hval
      exact sub_left_inj.mp hsub
    have := Fintype.card_le_of_injective f hfinj
    simpa [Fintype.card_subtype] using this
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Cube root bound in `(ZMod (p ^ e))ˣ`: `#{y : ZMod (p ^ e) | y^3 = 1} ≤ 3`. -/
private lemma cube_roots_prime_pow_le {p e : ℕ} [NeZero (p ^ e)] (hp : Nat.Prime p) (he : 1 ≤ e) :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter fun y => y ^ 3 = 1).card ≤ 3 := by
  set S := (Finset.univ : Finset (ZMod (p ^ e))).filter fun y => y ^ 3 = 1
  by_cases hp3 : p = 3
  · subst hp3
    -- For `p = 3`: every `y` with `y^3 = 1` satisfies `3^(e - 1) ∣ (y - 1).val`, so `≤ 3` roots!
    by_cases he1 : e = 1
    · subst he1
      calc S.card ≤ (Finset.univ : Finset (ZMod (3 ^ 1))).card := Finset.card_filter_le _ _
        _ = 3 := by rw [Finset.card_univ, ZMod.card]; norm_num
    · have he2 : 2 ≤ e := by omega
      have hdvd_prev : ∀ y ∈ S, 3 ^ (e - 1) ∣ (y - 1).val := by
        intro y hy
        have hy3 : y ^ 3 = 1 := (Finset.mem_filter.mp hy).2
        have hfac : (y - 1) * (y ^ 2 + y + 1) = 0 := by linear_combination hy3
        have hdvd_prod : 3 ^ e ∣ (y - 1).val * (y ^ 2 + y + 1).val := by
          have hd : ((3 ^ e : ℕ) : ℤ) ∣ ((y - 1).val : ℤ) * ((y ^ 2 + y + 1).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hfac
          exact Int.natCast_dvd_natCast.mp hd
        -- Show `3 ∣ (y - 1).val`, hence `¬ (9 ∣ (y^2 + y + 1).val)`!
        have h3_y1 : 3 ∣ (y - 1).val := by
          have hd : ((3 ^ e : ℕ) : ℤ) ∣ (y.val : ℤ) ^ 3 - 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [ZMod.natCast_zmod_val, hy3, sub_self]
          have h3z : (3 : ℤ) ∣ (y.val : ℤ) ^ 3 - 1 :=
            dvd_trans (by exact_mod_cast dvd_pow_self 3 (by omega : e ≠ 0)) hd
          have hmod0 : ((y.val : ℤ) ^ 3 - 1) % 3 = 0 := Int.emod_eq_zero_of_dvd h3z
          have hmod_red : ((y.val : ℤ) ^ 3 - 1) % 3 = (((y.val : ℤ) % 3) ^ 3 - 1) % 3 := by
            simp only [pow_succ, pow_zero, one_mul, Int.sub_emod, Int.mul_emod, Int.emod_emod]
          rw [hmod_red] at hmod0
          have hm : (y.val : ℤ) % 3 = 0 ∨ (y.val : ℤ) % 3 = 1 ∨ (y.val : ℤ) % 3 = 2 := by omega
          have h3y : (3 : ℤ) ∣ (y.val : ℤ) - 1 := by
            rcases hm with h0 | h1 | h2
            · rw [h0] at hmod0; norm_num at hmod0
            · omega
            · rw [h2] at hmod0; norm_num at hmod0
          have h3_z : (3 : ℤ) ∣ ((y - 1).val : ℤ) := by
            have hmod : (((y - 1).val : ℤ) : ZMod (3 ^ e)) = ((y.val : ℤ) : ZMod (3 ^ e)) - 1 := by
              push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            have hd' : ((3 ^ e : ℕ) : ℤ) ∣ ((y - 1).val : ℤ) - ((y.val : ℤ) - 1) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub, hmod]
              simp
            have h3d : (3 : ℤ) ∣ ((y - 1).val : ℤ) - ((y.val : ℤ) - 1) :=
              dvd_trans (by exact_mod_cast dvd_pow_self 3 (by omega : e ≠ 0)) hd'
            simpa using dvd_add h3d h3y
          exact Int.natCast_dvd_natCast.mp h3_z
        have hnot9 : ¬ 9 ∣ (y ^ 2 + y + 1).val := by
          intro h9
          have h9_z : (9 : ℤ) ∣ ((y ^ 2 + y + 1).val : ℤ) := Int.natCast_dvd_natCast.mpr h9
          have h9_pe : (9 : ℤ) ∣ ((3 ^ e : ℕ) : ℤ) := by
            have : 9 ∣ 3 ^ e := by rw [show 9 = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 he2
            exact_mod_cast this
          have hpe_diff : ((3 ^ e : ℕ) : ℤ) ∣
              ((y ^ 2 + y + 1).val : ℤ) - (((y - 1).val : ℤ) ^ 2 + 3 * ((y - 1).val : ℤ) + 3) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          have h9_expr : (9 : ℤ) ∣ ((y - 1).val : ℤ) ^ 2 + 3 * ((y - 1).val : ℤ) + 3 := by
            have := dvd_sub h9_z (dvd_trans h9_pe hpe_diff)
            simpa using this
          obtain ⟨k, hk⟩ := h3_y1
          have h9_3 : (9 : ℤ) ∣ 3 := by
            have h9_k : (9 : ℤ) ∣ ((y - 1).val : ℤ) ^ 2 + 3 * ((y - 1).val : ℤ) := by
              rw [hk]; push_cast; exact ⟨k ^ 2 + k, by ring⟩
            have := dvd_sub h9_expr h9_k
            simp at this
          omega
        by_cases hy10 : (y - 1).val = 0
        · simp [hy10]
        · have hb0 : (y ^ 2 + y + 1).val ≠ 0 := by
            intro h0; exact hnot9 (h0 ▸ dvd_zero 9)
          have hfac_b : (y ^ 2 + y + 1).val.factorization 3 ≤ 1 := by
            by_contra hge
            have h32 : 3 ^ 2 ∣ (y ^ 2 + y + 1).val :=
              ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hb0).mpr (by omega)
            exact hnot9 (by simpa using h32)
          have hfac_ab := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization
            (mul_ne_zero hy10 hb0)).mp hdvd_prod
          rw [Nat.factorization_mul hy10 hb0, Finsupp.add_apply] at hfac_ab
          exact ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hy10).mpr (by omega)
      let f : {y : ZMod (3 ^ e) // y ∈ S} → Fin 3 := fun ⟨y, hy⟩ =>
        ⟨(y - 1).val / 3 ^ (e - 1), by
          have hlt := ZMod.val_lt (y - 1)
          have hpow : 3 ^ e = 3 ^ (e - 1) * 3 := by
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
          exact (Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 3) (e - 1))).mpr (by linarith)⟩
      have hfinj : Function.Injective f := by
        rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h
        apply Subtype.ext
        have hdiv : (y₁ - 1).val / 3 ^ (e - 1) = (y₂ - 1).val / 3 ^ (e - 1) := congrArg Fin.val h
        have hval : (y₁ - 1).val = (y₂ - 1).val := by
          rw [← Nat.mul_div_cancel' (hdvd_prev y₁ hy₁), ← Nat.mul_div_cancel' (hdvd_prev y₂ hy₂), hdiv]
        exact sub_left_inj.mp (ZMod.val_injective (3 ^ e) hval)
      have := Fintype.card_le_of_injective f hfinj
      simpa [Fintype.card_subtype] using this
  · -- `p ≠ 3`: every `y ∈ S` has either `y = 1` or `y^2 + y + 1 = 0`!
    set S₂ := (Finset.univ : Finset (ZMod (p ^ e))).filter fun y =>
      ((1 : ℤ) : ZMod (p ^ e)) * y ^ 2 + ((1 : ℤ) : ZMod (p ^ e)) * y + ((1 : ℤ) : ZMod (p ^ e)) = 0
    have hsub : S ⊆ insert 1 S₂ := by
      intro y hy
      have hy3 : y ^ 3 = 1 := (Finset.mem_filter.mp hy).2
      have hfac : (y - 1) * (y ^ 2 + y + 1) = 0 := by linear_combination hy3
      have hdvd_nat : p ^ e ∣ (y - 1).val * (y ^ 2 + y + 1).val := by
        have hd : ((p ^ e : ℕ) : ℤ) ∣ ((y - 1).val : ℤ) * ((y ^ 2 + y + 1).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hfac
        exact Int.natCast_dvd_natCast.mp hd
      -- `p` cannot divide both `(y - 1).val` and `(y^2 + y + 1).val` since `(y^2 + y + 1) - (y - 1)(y + 2) = 3`.
      have hnot_both : ¬ (p ∣ (y - 1).val ∧ p ∣ (y ^ 2 + y + 1).val) := by
        rintro ⟨h1, h2⟩
        have hmod : (((y ^ 2 + y + 1).val : ℤ) - ((y - 1).val : ℤ) * ((y + 2).val : ℤ) : ZMod (p ^ e)) =
            ((3 : ℤ) : ZMod (p ^ e)) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣
            (((y ^ 2 + y + 1).val : ℤ) - ((y - 1).val : ℤ) * ((y + 2).val : ℤ)) - 3 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub, Int.cast_mul, hmod, sub_self]
        have hp_diff : (p : ℤ) ∣
            (((y ^ 2 + y + 1).val : ℤ) - ((y - 1).val : ℤ) * ((y + 2).val : ℤ)) - 3 :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)) hpe_dvd
        have hp_lhs : (p : ℤ) ∣ ((y ^ 2 + y + 1).val : ℤ) - ((y - 1).val : ℤ) * ((y + 2).val : ℤ) :=
          dvd_sub (Int.natCast_dvd_natCast.mpr h2) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h1) _)
        have hp_3 : p ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hp_lhs hp_diff)
        have hle := Nat.le_of_dvd (by decide) hp_3
        have := hp.two_le
        have hne2 : p ≠ 2 := by intro h; subst h; norm_num at hp_3
        omega
      simp only [Finset.mem_insert, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
                 Int.cast_one, one_mul]
      by_cases h1 : p ∣ (y - 1).val
      · have h2 : ¬ p ∣ (y ^ 2 + y + 1).val := fun h => hnot_both ⟨h1, h⟩
        have hcop : Nat.Coprime (p ^ e) (y ^ 2 + y + 1).val :=
          (hp.coprime_iff_not_dvd.mpr h2).pow_left e
        have hd := hcop.dvd_of_dvd_mul_right hdvd_nat
        left
        have h0 : y - 1 = 0 := by
          rw [← ZMod.natCast_zmod_val (y - 1), ZMod.natCast_eq_zero_iff]; exact hd
        exact sub_eq_zero.mp h0
      · have hcop : Nat.Coprime (p ^ e) (y - 1).val :=
          (hp.coprime_iff_not_dvd.mpr h1).pow_left e
        have hd := hcop.dvd_of_dvd_mul_left hdvd_nat
        right
        rw [← ZMod.natCast_zmod_val (y ^ 2 + y + 1), ZMod.natCast_eq_zero_iff]; exact hd
    -- Bound `S₂.card ≤ 2`!
    have hS₂_le : S₂.card ≤ 2 := by
      by_cases hp2 : p = 2
      · subst hp2
        have h0 : S₂.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hy_eq
          have hpe : ((2 ^ e : ℕ) : ℤ) ∣ (y.val : ℤ) ^ 2 + (y.val : ℤ) + 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [ZMod.natCast_zmod_val]; simpa using hy_eq
          have h2 : (2 : ℤ) ∣ (y.val : ℤ) ^ 2 + (y.val : ℤ) + 1 :=
            dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : e ≠ 0)) hpe
          have heven : (2 : ℤ) ∣ (y.val : ℤ) ^ 2 + (y.val : ℤ) := by
            have : (y.val : ℤ) ^ 2 + (y.val : ℤ) = (y.val : ℤ) * ((y.val : ℤ) + 1) := by ring
            rw [this]
            rcases Int.even_or_odd (y.val : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨k * (2 * k + 1), by rw [hk]; ring⟩
            · exact ⟨(2 * k + 1) * (k + 1), by rw [hk]; ring⟩
          have h21 : (2 : ℤ) ∣ 1 := by simpa using dvd_sub h2 heven
          omega
        omega
      · have h1not : ¬ (p : ℤ) ∣ (1 : ℤ) := by
          intro h
          have hp1 : p ∣ 1 := by exact_mod_cast h
          have := Nat.le_of_dvd (by decide) hp1
          have := hp.two_le; omega
        have hb := quad_roots_prime_pow_odd hp hp2 he 1 1 1 h1not
        have hs0 : maxSqExp p e (1 ^ 2 - 4 * 1 * 1) = 0 := by
          have hdvd := maxSqExp_dvd p e (1 ^ 2 - 4 * 1 * 1)
          by_contra hne0
          have h1 : 1 ≤ maxSqExp p e (1 ^ 2 - 4 * 1 * 1) := Nat.pos_of_ne_zero hne0
          have hp_dvd : (p : ℤ) ∣ (-3 : ℤ) := by
            have hpow : p ∣ p ^ (2 * maxSqExp p e (1 ^ 2 - 4 * 1 * 1)) :=
              dvd_pow_self p (by omega)
            exact dvd_trans (Int.natCast_dvd_natCast.mpr hpow) (by simpa using hdvd)
          have hp3' : p ∣ 3 := Int.natCast_dvd.mp hp_dvd
          have hle := Nat.le_of_dvd (by decide) hp3'
          have h2le := hp.two_le
          omega
        rw [hs0, pow_zero, mul_one] at hb
        exact hb
    calc S.card ≤ (insert 1 S₂).card := Finset.card_le_card hsub
      _ ≤ S₂.card + 1 := Finset.card_insert_le 1 S₂
      _ ≤ 3 := by omega

private lemma card_cube_zmod_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    ((Finset.univ : Finset (ZMod a)).filter fun y => y ^ 3 = 1).card =
    ((Finset.univ : Finset (ZMod b)).filter fun y => y ^ 3 = 1).card := by
  subst h; rfl

/-- CRT bound for `y^3 = 1` in `ZMod q`: at most `3 ^ ω(q)` solutions. -/
private lemma cube_roots_zmod_le (q : ℕ) [NeZero q] (hq : 1 ≤ q) :
    ((Finset.univ : Finset (ZMod q)).filter fun y => y ^ 3 = 1).card ≤ 3 ^ q.primeFactors.card := by
  suffices hstrong : ∀ (k : ℕ) [NeZero k], 1 ≤ k →
      ((Finset.univ : Finset (ZMod k)).filter fun y => y ^ 3 = 1).card ≤ 3 ^ k.primeFactors.card from
    hstrong q hq
  intro k
  induction k using Nat.strong_induction_on with
  | h m ih =>
    intro _ hm
    by_cases hm1 : m = 1
    · subst hm1
      calc ((Finset.univ : Finset (ZMod 1)).filter _).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
        _ = 1 := by rw [Finset.card_univ, ZMod.card]
        _ = 3 ^ (1 : ℕ).primeFactors.card := by simp
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨hp, he1, hmul, hcop12, hm₂_lt, hm₂_pos, hcard_pf⟩ := prime_pow_split hm2
      set p := m.minFac
      set e := m.factorization p
      set m₁ := p ^ e
      set m₂ := m / m₁
      have : NeZero m₁ := ⟨(pow_pos hp.pos e).ne'⟩
      have : NeZero m₂ := ⟨by omega⟩
      have : NeZero (m₁ * m₂) := ⟨by rw [hmul]; omega⟩
      let eqv := ZMod.chineseRemainder hcop12
      -- Cardinality splits multiplicatively under `eqv`.
      have hsplit :
          ((Finset.univ : Finset (ZMod m)).filter fun y => y ^ 3 = 1).card =
          ((Finset.univ : Finset (ZMod m₁)).filter fun y => y ^ 3 = 1).card *
          ((Finset.univ : Finset (ZMod m₂)).filter fun y => y ^ 3 = 1).card := by
        rw [card_cube_zmod_congr hmul.symm]
        let S := (Finset.univ : Finset (ZMod (m₁ * m₂))).filter fun y => y ^ 3 = 1
        let S₁ := (Finset.univ : Finset (ZMod m₁)).filter fun y => y ^ 3 = 1
        let S₂ := (Finset.univ : Finset (ZMod m₂)).filter fun y => y ^ 3 = 1
        have heq : {y : ZMod (m₁ * m₂) // y ∈ S} ≃
            {y : ZMod m₁ // y ∈ S₁} × {y : ZMod m₂ // y ∈ S₂} :=
          { toFun := fun ⟨y, hy⟩ =>
              have hy3 : y ^ 3 = 1 := (Finset.mem_filter.mp hy).2
              have hp3 : eqv (y ^ 3) = (1, 1) := by rw [hy3]; exact map_one eqv
              (⟨(eqv y).1, by
                simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
                simpa [map_pow] using congrArg Prod.fst hp3⟩,
               ⟨(eqv y).2, by
                simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
                simpa [map_pow] using congrArg Prod.snd hp3⟩)
            invFun := fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ =>
              ⟨eqv.symm (y₁, y₂), by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                apply eqv.injective
                apply Prod.ext
                · simpa [map_pow] using (Finset.mem_filter.mp hy₁).2
                · simpa [map_pow] using (Finset.mem_filter.mp hy₂).2⟩
            left_inv := fun ⟨y, _⟩ => Subtype.ext (eqv.symm_apply_apply y)
            right_inv := fun ⟨⟨y₁, _⟩, ⟨y₂, _⟩⟩ => by
              apply Prod.ext <;> apply Subtype.ext
              · exact congrArg Prod.fst (eqv.apply_symm_apply (y₁, y₂))
              · exact congrArg Prod.snd (eqv.apply_symm_apply (y₁, y₂)) }
        have := Fintype.card_congr heq
        simpa [Fintype.card_prod, Fintype.card_subtype] using this
      rw [hsplit, hcard_pf, pow_succ]
      rw [mul_comm (3 ^ m₂.primeFactors.card) 3]
      exact Nat.mul_le_mul (cube_roots_prime_pow_le hp he1) (ih m₂ hm₂_lt hm₂_pos)

/-- For `e ∈ {1, 2, 3}` and `C : (ZMod q)ˣ`, `#{x : (ZMod q)ˣ | x^e = C} ≤ 8 * 3 ^ ω(q)`. -/
private lemma card_pow_roots_units_le {q e : ℕ} [NeZero q] (hq : 1 ≤ q) (he1 : 1 ≤ e) (he3 : e ≤ 3)
    (C : (ZMod q)ˣ) :
    ((Finset.univ : Finset (ZMod q)ˣ).filter fun x : (ZMod q)ˣ => x ^ e = C).card ≤
      8 * 3 ^ q.primeFactors.card := by
  set S := (Finset.univ : Finset (ZMod q)ˣ).filter fun x : (ZMod q)ˣ => x ^ e = C
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_eq : x₀ ^ e = C := (Finset.mem_filter.mp hx₀).2
    -- Biject `S` into `{y : (ZMod q)ˣ | y ^ e = 1}` via `x ↦ x * x₀⁻¹`.
    have hbij : S.card ≤ ((Finset.univ : Finset (ZMod q)).filter fun y : ZMod q => y ^ e = 1).card := by
      let f : {x : (ZMod q)ˣ // x ∈ S} → {y : ZMod q // y ^ e = 1} := fun ⟨x, hx⟩ =>
        ⟨((x * x₀⁻¹ : (ZMod q)ˣ) : ZMod q), by
          have hx_eq : x ^ e = C := (Finset.mem_filter.mp hx).2
          have h1 : (x * x₀⁻¹) ^ e = 1 := by
            rw [mul_pow, inv_pow, hx_eq, hx₀_eq, mul_inv_cancel]
          rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]⟩
      have hfinj : Function.Injective f := by
        rintro ⟨x₁, _⟩ ⟨x₂, _⟩ h
        apply Subtype.ext
        exact mul_right_cancel (Units.ext (congrArg Subtype.val h))
      have := Fintype.card_le_of_injective f hfinj
      simpa [Fintype.card_subtype] using this
    apply hbij.trans
    interval_cases e
    · -- `e = 1`: unique solution `y = 1`
      have h1 : ((Finset.univ : Finset (ZMod q)).filter fun y : ZMod q => y ^ 1 = 1).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have ha' : a = 1 := by simpa using (Finset.mem_filter.mp ha).2
        have hb' : b = 1 := by simpa using (Finset.mem_filter.mp hb).2
        rw [ha', hb']
      have hpow : 1 ≤ 3 ^ q.primeFactors.card := Nat.one_le_pow _ _ (by decide)
      omega
    · -- `e = 2`: use `quad_roots_zmod_general_bound` on `y^2 - 1 = 0` (`Δ = 4`, so `h_sq ≤ 2`).
      obtain ⟨h_sq, _, hsq4, hcard⟩ :=
        quad_roots_zmod_general_bound q hq 1 0 (-1) (by simp)
      have hh_le2 : h_sq ≤ 2 := by
        have h4 : h_sq ^ 2 ∣ 4 := by
          have h4z : ((h_sq ^ 2 : ℕ) : ℤ) ∣ (4 : ℤ) := by simpa using hsq4
          exact Int.natCast_dvd_natCast.mp h4z
        have hle4 : h_sq ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) h4
        nlinarith
      have hfilt_eq :
          ((Finset.univ : Finset (ZMod q)).filter fun y : ZMod q => y ^ 2 = 1) =
          ((Finset.univ : Finset (ZMod q)).filter fun y : ZMod q =>
            ((1 : ℤ) : ZMod q) * y ^ 2 + ((0 : ℤ) : ZMod q) * y + ((-1 : ℤ) : ZMod q) = 0) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_one, Int.cast_zero,
                   Int.cast_neg, one_mul, zero_mul, add_zero]
        exact ⟨fun h => by rw [h, add_neg_cancel], fun h => by linear_combination h⟩
      rw [hfilt_eq]
      calc ((Finset.univ : Finset (ZMod q)).filter _).card
          ≤ 4 * 2 ^ q.primeFactors.card * h_sq := hcard
        _ ≤ 4 * 2 ^ q.primeFactors.card * 2 := Nat.mul_le_mul_left _ hh_le2
        _ = 8 * 2 ^ q.primeFactors.card := by ring
        _ ≤ 8 * 3 ^ q.primeFactors.card :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by decide) _)
    · -- `e = 3`: use `cube_roots_zmod_le`!
      have h3 := cube_roots_zmod_le q hq
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_sq_zmod_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (C : ℤ) :
    ((Finset.univ : Finset (ZMod a)).filter fun x => x ^ 2 = (C : ZMod a)).card =
    ((Finset.univ : Finset (ZMod b)).filter fun x => x ^ 2 = (C : ZMod b)).card := by
  subst h; rfl

/-- Square-root bound modulo `h_sq^2` for `x^2 = 4 * C` with `gcd(|C|, h_sq) = 1`:
at most `8 * 2 ^ ω(h_sq)` solutions. -/
private lemma card_sq_mod_hsq_le (h_sq : ℕ) [NeZero (h_sq ^ 2)] (hh : 1 ≤ h_sq) (C : ℤ)
    (hcop : Nat.Coprime C.natAbs h_sq) :
    ((Finset.univ : Finset (ZMod (h_sq ^ 2))).filter fun x =>
      x ^ 2 = ((4 * C : ℤ) : ZMod (h_sq ^ 2))).card ≤ 8 * 2 ^ h_sq.primeFactors.card := by
  -- Split `h_sq = 2^a * h_odd` where `Odd h_odd`.
  set a := h_sq.factorization 2
  set h_odd := h_sq / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ h_sq := Nat.ordProj_dvd h_sq 2
  have hmul : 2 ^ a * h_odd = h_sq := Nat.mul_div_cancel' h2a_dvd
  have hodd_pos : 1 ≤ h_odd := Nat.div_pos (Nat.le_of_dvd (by omega) h2a_dvd) (by positivity)
  have hnot2_odd : ¬ 2 ∣ h_odd := by
    intro h2
    have hpow : 2 ^ (a + 1) ∣ h_sq := by rw [← hmul, pow_succ]; exact mul_dvd_mul_left _ h2
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
    omega
  have hodd : Odd h_odd := Nat.odd_iff.mpr (by omega)
  have hcop_2odd : Nat.Coprime ((2 ^ a) ^ 2) (h_odd ^ 2) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2_odd).pow_left a).pow 2 2
  have hsq_mul : (2 ^ a) ^ 2 * h_odd ^ 2 = h_sq ^ 2 := by rw [← mul_pow, hmul]
  have : NeZero ((2 ^ a) ^ 2) := ⟨by positivity⟩
  have : NeZero (h_odd ^ 2) := ⟨by positivity⟩
  have : NeZero ((2 ^ a) ^ 2 * h_odd ^ 2) := ⟨by positivity⟩
  -- Split root count by CRT (`quad_roots_card_mul_of_coprime` with `1, 0, -(4*C)`).
  have hsplit :
      ((Finset.univ : Finset (ZMod (h_sq ^ 2))).filter fun x =>
        x ^ 2 = ((4 * C : ℤ) : ZMod (h_sq ^ 2))).card =
      ((Finset.univ : Finset (ZMod ((2 ^ a) ^ 2))).filter fun x =>
        x ^ 2 = ((4 * C : ℤ) : ZMod ((2 ^ a) ^ 2))).card *
      ((Finset.univ : Finset (ZMod (h_odd ^ 2))).filter fun x =>
        x ^ 2 = ((4 * C : ℤ) : ZMod (h_odd ^ 2))).card := by
    have hrew : ∀ (k : ℕ) [NeZero k],
        ((Finset.univ : Finset (ZMod k)).filter fun x => x ^ 2 = ((4 * C : ℤ) : ZMod k)) =
        ((Finset.univ : Finset (ZMod k)).filter fun x =>
          ((1 : ℤ) : ZMod k) * x ^ 2 + ((0 : ℤ) : ZMod k) * x + ((-(4 * C) : ℤ) : ZMod k) = 0) := by
      intro k _; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_one, Int.cast_zero,
                 Int.cast_neg, one_mul, zero_mul, add_zero]
      exact ⟨fun h => by rw [h, add_neg_cancel], fun h => by linear_combination h⟩
    rw [card_sq_zmod_congr hsq_mul.symm (4 * C), hrew ((2 ^ a) ^ 2 * h_odd ^ 2),
        hrew ((2 ^ a) ^ 2), hrew (h_odd ^ 2)]
    exact quad_roots_card_mul_of_coprime hcop_2odd 1 0 (-(4 * C))
  -- Factor 1: mod `(2^a)^2 = 2^(2a)` has `≤ 8` roots!
  have hfac1 :
      ((Finset.univ : Finset (ZMod ((2 ^ a) ^ 2))).filter fun x =>
        x ^ 2 = ((4 * C : ℤ) : ZMod ((2 ^ a) ^ 2))).card ≤ 8 := by
    by_cases ha1 : a ≤ 1
    · calc ((Finset.univ : Finset (ZMod ((2 ^ a) ^ 2))).filter _).card
          ≤ (Finset.univ : Finset (ZMod ((2 ^ a) ^ 2))).card := Finset.card_filter_le _ _
        _ = (2 ^ a) ^ 2 := by rw [Finset.card_univ, ZMod.card]
        _ ≤ 4 := by interval_cases a <;> decide
        _ ≤ 8 := by decide
    · have ha2 : 2 ≤ a := by omega
      have hpow_eq : (2 ^ a) ^ 2 = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm]
      have : NeZero (2 ^ (2 * a)) := ⟨by positivity⟩
      have hC_odd : ¬ (2 : ℤ) ∣ C := by
        intro h2
        have h2C : 2 ∣ C.natAbs := Int.natCast_dvd.mp h2
        have h2h : 2 ∣ h_sq := dvd_trans (dvd_pow_self 2 (by omega)) h2a_dvd
        have := Nat.dvd_gcd h2C h2h
        rw [hcop.gcd_eq_one] at this; omega
      have hs_le1 : maxSqExp 2 (2 * a) (4 * C) ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ maxSqExp 2 (2 * a) (4 * C) := by omega
        have hdvd := maxSqExp_dvd 2 (2 * a) (4 * C)
        have h16 : (16 : ℤ) ∣ 4 * C :=
          dvd_trans (by exact_mod_cast (show 16 ∣ 2 ^ (2 * maxSqExp 2 (2 * a) (4 * C)) from by
            rw [show 16 = 2 ^ 4 by decide]; exact Nat.pow_dvd_pow 2 (by omega))) hdvd
        have h4C : (4 : ℤ) ∣ C := by
          obtain ⟨k, hk⟩ := h16; exact ⟨k, by linarith⟩
        exact hC_odd (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4C)
      have hb := sq_roots_prime_pow_le Nat.prime_two (by omega : 1 ≤ 2 * a) (4 * C)
      simp only [↓reduceIte] at hb
      have h8 : 4 * 2 ^ maxSqExp 2 (2 * a) (4 * C) ≤ 8 := by
        have hpow : 2 ^ maxSqExp 2 (2 * a) (4 * C) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hs_le1
        omega
      rw [card_sq_zmod_congr hpow_eq (4 * C)]
      exact hb.trans h8
  -- Factor 2: mod `h_odd^2` has `≤ 2 ^ ω(h_odd) ≤ 2 ^ ω(h_sq)` roots!
  have hfac2 :
      ((Finset.univ : Finset (ZMod (h_odd ^ 2))).filter fun x =>
        x ^ 2 = ((4 * C : ℤ) : ZMod (h_odd ^ 2))).card ≤ 2 ^ h_sq.primeFactors.card := by
    have hcop_4C : Nat.Coprime (4 * C).natAbs (h_odd ^ 2) := by
      have hcop_C_odd : Nat.Coprime C.natAbs h_odd :=
        hcop.coprime_dvd_right (hmul ▸ dvd_mul_left h_odd (2 ^ a))
      have hcop_4_odd : Nat.Coprime 4 h_odd := by
        have := Nat.prime_two.coprime_iff_not_dvd.mpr hnot2_odd
        simpa using this.pow_left 2
      rw [Int.natAbs_mul]
      exact (hcop_4_odd.mul_left hcop_C_odd).pow_right 2
    have hb := sq_roots_zmod_odd_coprime_le (h_odd ^ 2) (Nat.one_le_pow 2 h_odd hodd_pos) hodd.pow (4 * C) hcop_4C
    have hpf : (h_odd ^ 2).primeFactors.card ≤ h_sq.primeFactors.card := by
      rw [Nat.primeFactors_pow h_odd (by decide)]
      exact Finset.card_le_card (Nat.primeFactors_mono (hmul ▸ dvd_mul_left h_odd _) (by omega))
    exact hb.trans (Nat.pow_le_pow_right (by decide) hpf)
  rw [hsplit]
  exact Nat.mul_le_mul hfac1 hfac2

/-! ### Part 2: Bad-Set Bounds for `OffDiagonal`, `(G1)`, and `(G3b)` -/

/-- Density numerator bound for `¬ OffDiagonal s`: at most `2 * n^2 * φ(q)^{n - 1}`. -/
private lemma bad_diag_card_le (n q : ℕ) (hq : 1 ≤ q) :
    Nat.card {s : Omega n q // ¬ OffDiagonal s} ≤
      2 * n ^ 2 * (Nat.totient q) ^ (n - 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let P (p : Fin n × Fin n) : Finset (Omega n q) :=
    if p.1 = p.2 then ∅
    else Finset.univ.filter fun s : Omega n q => s p.1 = s p.2 ∨ s p.1 = -(s p.2)
  have hsub : ((Finset.univ : Finset (Omega n q)).filter fun s => ¬ OffDiagonal s) ⊆
      (Finset.univ : Finset (Fin n × Fin n)).biUnion P := by
    intro s hs
    have hs' : ¬ OffDiagonal s := (Finset.mem_filter.mp hs).2
    simp only [OffDiagonal] at hs'
    push Not at hs'
    obtain ⟨i, j, hij, hbad⟩ := hs'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P]
    refine ⟨(i, j), ?_⟩
    simp only [hij, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : s i = s j
    · left; exact h1
    · right; exact hbad h1
  calc ((Finset.univ : Finset (Omega n q)).filter fun s => ¬ OffDiagonal s).card
      ≤ ((Finset.univ : Finset (Fin n × Fin n)).biUnion P).card := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin n × Fin n, (P p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin n × Fin n, 2 * (Nat.totient q) ^ (n - 1) := by
        apply Finset.sum_le_sum
        rintro ⟨i, j⟩ _
        by_cases hij : i = j
        · simp [P, hij]
        · simp only [P, hij, ↓reduceIte]
          apply card_omega_filter_of_coord_bound i _ 2
          intro rest
          have hji : j ≠ i := Ne.symm hij
          set sj : (ZMod q)ˣ := rest ⟨j, hji⟩
          have hsub2 : ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
              (if h : i = i then x else rest ⟨i, h⟩) =
                (if h : j = i then x else rest ⟨j, h⟩) ∨
              (if h : i = i then x else rest ⟨i, h⟩) =
                -(if h : j = i then x else rest ⟨j, h⟩)) ⊆ {sj, -sj} := by
            intro x hx
            have hx' := (Finset.mem_filter.mp hx).2
            simp only [↓reduceDIte, hji] at hx'
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hx'
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    _ = Fintype.card (Fin n × Fin n) * (2 * (Nat.totient q) ^ (n - 1)) := by simp
    _ = 2 * n ^ 2 * (Nat.totient q) ^ (n - 1) := by
        rw [Fintype.card_prod, Fintype.card_fin]; ring

/-- Density numerator bound for `¬ CondG1 q α s`:
at most `2 * n^2 * τ(q) * (q / D) * φ(q)^{n - 1}`. -/
private lemma bad_G1_card_le (n q : ℕ) (α : ℝ) (hq : 1 ≤ q) :
    (Nat.card {s : Omega n q // ¬ CondG1 q α s} : ℝ) ≤
      2 * (n : ℝ) ^ 2 * (q.divisors.card : ℝ) * ((q : ℝ) / gcdBound q α) *
        (Nat.totient q : ℝ) ^ (n - 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hD_pos : 0 < gcdBound q α := Real.rpow_pos_of_pos (by positivity) α
  have : Finite (IndexTriple n) := indexTriple_finite_bl n
  let _ : Fintype (IndexTriple n) := Fintype.ofFinite (IndexTriple n)
  let B_trip (t : IndexTriple n) (d : ℕ) : Finset (Omega n q) :=
    if (d : ℝ) ≤ gcdBound q α then ∅
    else Finset.univ.filter fun s : Omega n q => pairGcd q s t = d
  have hsub : ((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG1 q α s) ⊆
      (Finset.univ ×ˢ q.divisors).biUnion fun p : IndexTriple n × ℕ => B_trip p.1 p.2 := by
    intro s hs
    have hs' : ¬ CondG1 q α s := (Finset.mem_filter.mp hs).2
    simp only [CondG1] at hs'
    push Not at hs'
    obtain ⟨t, hgt⟩ := hs'
    have hd_dvd : pairGcd q s t ∣ q := Nat.gcd_dvd_right _ _
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
               Nat.mem_divisors, B_trip]
    refine ⟨(t, pairGcd q s t), ⟨hd_dvd, by omega⟩, ?_⟩
    have hnotle : ¬ ((pairGcd q s t : ℝ) ≤ gcdBound q α) := not_le.mpr hgt
    simp only [hnotle, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard_trip : (Finset.univ : Finset (IndexTriple n)).card ≤ 2 * n ^ 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, indexTriple_card_eq n]
    have hle : n - 1 ≤ n := Nat.sub_le n 1
    calc 2 * n * (n - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ hle
      _ = 2 * n ^ 2 := by ring
  have hterm : ∀ p ∈ (Finset.univ : Finset (IndexTriple n)) ×ˢ q.divisors,
      ((B_trip p.1 p.2).card : ℝ) ≤ ((q : ℝ) / gcdBound q α) * (Nat.totient q : ℝ) ^ (n - 1) := by
    rintro ⟨t, d⟩ hp
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hp).2
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    by_cases hle : (d : ℝ) ≤ gcdBound q α
    · simp only [B_trip, hle, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    · simp only [B_trip, hle, ↓reduceIte]
      have hD_lt_d : gcdBound q α < (d : ℝ) := lt_of_not_ge hle
      -- Every `r : (ZMod q)ˣ` with `ratioGcd q r t.σ = d` satisfies `ZMod.castHom hd_dvd r = signZMod t.σ`.
      have hr_bound :
          ((Finset.univ : Finset (ZMod q)ˣ).filter fun r : (ZMod q)ˣ =>
            ratioGcd q r t.σ = d).card ≤ q / d := by
        have : NeZero d := ⟨by omega⟩
        have hlift := zmod_lift_card_le hq hd_dvd (fun x : ZMod d => x = signZMod t.σ)
        have h1 : ((Finset.univ : Finset (ZMod d)).filter fun x : ZMod d => x = signZMod t.σ).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          exact ((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm
        have hval_le :
            ((Finset.univ : Finset (ZMod q)ˣ).filter fun r : (ZMod q)ˣ => ratioGcd q r t.σ = d).card ≤
            ((Finset.univ : Finset (ZMod q)).filter fun r : ZMod q =>
              ZMod.castHom hd_dvd (ZMod d) r = signZMod t.σ).card := by
          let f : {r : (ZMod q)ˣ // ratioGcd q r t.σ = d} →
              {r : ZMod q // ZMod.castHom hd_dvd (ZMod d) r = signZMod t.σ} := fun ⟨r, hr⟩ =>
            ⟨(r : ZMod q), by
              have hd_val : d ∣ ((r : ZMod q) - signZMod t.σ).val := hr ▸ Nat.gcd_dvd_left _ _
              have h0 : (ZMod.castHom hd_dvd (ZMod d) ((r : ZMod q) - signZMod t.σ)) = 0 := by
                conv_lhs => rw [← ZMod.natCast_zmod_val ((r : ZMod q) - signZMod t.σ)]
                rw [map_natCast, ZMod.natCast_eq_zero_iff]
                exact hd_val
              rw [map_sub] at h0
              have hsg : ZMod.castHom hd_dvd (ZMod d) (signZMod t.σ) = signZMod t.σ := by
                cases t.σ <;> simp only [signZMod, ↓reduceIte, Bool.false_eq_true, map_one, map_neg]
              rw [hsg] at h0
              exact sub_eq_zero.mp h0⟩
          have hfinj : Function.Injective f := fun ⟨r₁, _⟩ ⟨r₂, _⟩ h =>
            Subtype.ext (Units.ext (congrArg Subtype.val h))
          have := Fintype.card_le_of_injective f hfinj
          rwa [Fintype.card_subtype, Fintype.card_subtype] at this
        calc _ ≤ (q / d) * _ := hval_le.trans hlift
          _ ≤ (q / d) * 1 := Nat.mul_le_mul_left _ h1
          _ = q / d := mul_one _
      have hnat := card_omega_filter_ratio t.hij (fun r => ratioGcd q r t.σ = d) (q / d) hr_bound
      have hr_cast : (((Finset.univ : Finset (Omega n q)).filter fun s => pairGcd q s t = d).card : ℝ) ≤
          ((q / d : ℕ) : ℝ) * (Nat.totient q : ℝ) ^ (n - 1) := by exact_mod_cast hnat
      have hdiv_le : ((q / d : ℕ) : ℝ) ≤ (q : ℝ) / gcdBound q α := by
        have h1 : ((q / d : ℕ) : ℝ) = (q : ℝ) / (d : ℝ) := Nat.cast_div hd_dvd (by positivity)
        rw [h1]
        exact div_le_div_of_nonneg_left (by positivity) hD_pos (le_of_lt hD_lt_d)
      exact hr_cast.trans (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
  have hbi : (((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG1 q α s).card : ℝ) ≤
      ∑ p ∈ (Finset.univ : Finset (IndexTriple n)) ×ˢ q.divisors, ((B_trip p.1 p.2).card : ℝ) := by
    have hnat : ((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG1 q α s).card ≤
        ∑ p ∈ (Finset.univ : Finset (IndexTriple n)) ×ˢ q.divisors, (B_trip p.1 p.2).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  calc _ ≤ ∑ _p ∈ (Finset.univ : Finset (IndexTriple n)) ×ˢ q.divisors,
            ((q : ℝ) / gcdBound q α) * (Nat.totient q : ℝ) ^ (n - 1) :=
          hbi.trans (Finset.sum_le_sum hterm)
    _ = (((Finset.univ : Finset (IndexTriple n)).card : ℝ) * (q.divisors.card : ℝ)) *
          (((q : ℝ) / gcdBound q α) * (Nat.totient q : ℝ) ^ (n - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
    _ ≤ (2 * (n : ℝ) ^ 2 * (q.divisors.card : ℝ)) *
          (((q : ℝ) / gcdBound q α) * (Nat.totient q : ℝ) ^ (n - 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast hcard_trip
    _ = 2 * (n : ℝ) ^ 2 * (q.divisors.card : ℝ) * ((q : ℝ) / gcdBound q α) *
          (Nat.totient q : ℝ) ^ (n - 1) := by ring

private abbrev SixIdx (n : ℕ) := (Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n) × Bool

/-- Density numerator bound for `¬ CondG3b q s`:
at most `16 * n^6 * 3^{ω(q)} * φ(q)^{n - 1}`. -/
private lemma bad_G3b_card_le (n q : ℕ) (hq : 1 ≤ q) :
    Nat.card {s : Omega n q // ¬ CondG3b q s} ≤
      16 * n ^ 6 * 3 ^ q.primeFactors.card * (Nat.totient q) ^ (n - 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let B6 (p : SixIdx n) : Finset (Omega n q) :=
    if ({p.1.1, p.1.2.1, p.1.2.2} : Multiset (Fin n)) = {p.2.1.1, p.2.1.2.1, p.2.1.2.2} then ∅
    else Finset.univ.filter fun s : Omega n q =>
      s p.1.1 * s p.1.2.1 * s p.1.2.2 =
        signUnit p.2.2 * (s p.2.1.1 * s p.2.1.2.1 * s p.2.1.2.2)
  have hsub : ((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3b q s) ⊆
      (Finset.univ : Finset (SixIdx n)).biUnion B6 := by
    intro s hs
    have hs' : ¬ CondG3b q s := (Finset.mem_filter.mp hs).2
    simp only [CondG3b] at hs'
    push Not at hs'
    obtain ⟨i₁, i₂, i₃, j₁, j₂, j₃, hne, hbad⟩ := hs'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B6]
    by_cases hpos : s i₁ * s i₂ * s i₃ = s j₁ * s j₂ * s j₃
    · refine ⟨((i₁, i₂, i₃), (j₁, j₂, j₃), true), ?_⟩
      simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, signUnit, one_mul]
      exact hpos
    · refine ⟨((i₁, i₂, i₃), (j₁, j₂, j₃), false), ?_⟩
      simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, signUnit,
                 Bool.false_eq_true, neg_mul, one_mul]
      exact hbad hpos
  have hterm : ∀ p : SixIdx n, (B6 p).card ≤ 8 * 3 ^ q.primeFactors.card * (Nat.totient q) ^ (n - 1) := by
    rintro ⟨⟨i₁, i₂, i₃⟩, ⟨j₁, j₂, j₃⟩, b⟩
    by_cases heq : ({i₁, i₂, i₃} : Multiset (Fin n)) = {j₁, j₂, j₃}
    · dsimp only [B6]
      rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]
      simp
    · simp only [B6, heq, ↓reduceIte]
      -- Find an index `k : Fin n` with distinct counts in `{i₁, i₂, i₃}` and `{j₁, j₂, j₃}`.
      have hex_k : ∃ k : Fin n,
          Multiset.count k ({i₁, i₂, i₃} : Multiset (Fin n)) ≠
          Multiset.count k ({j₁, j₂, j₃} : Multiset (Fin n)) := by
        by_contra hall
        push Not at hall
        exact heq (Multiset.ext.mpr hall)
      obtain ⟨k, hk⟩ := hex_k
      set mL := Multiset.count k ({i₁, i₂, i₃} : Multiset (Fin n))
      set mR := Multiset.count k ({j₁, j₂, j₃} : Multiset (Fin n))
      have hmL_le : mL ≤ 3 := by
        calc mL ≤ ({i₁, i₂, i₃} : Multiset (Fin n)).card := Multiset.count_le_card k _
          _ = 3 := by simp
      have hmR_le : mR ≤ 3 := by
        calc mR ≤ ({j₁, j₂, j₃} : Multiset (Fin n)).card := Multiset.count_le_card k _
          _ = 3 := by simp
      apply card_omega_filter_of_coord_bound k _ (8 * 3 ^ q.primeFactors.card)
      intro rest
      -- Factor out `x ^ mL` on LHS and `x ^ mR` on RHS!
      let evalRest (idx : Fin n) : (ZMod q)ˣ :=
        if h : idx = k then 1 else rest ⟨idx, h⟩
      have hsplit_idx : ∀ (x : (ZMod q)ˣ) (idx : Fin n),
          (if h : idx = k then x else rest ⟨idx, h⟩) =
          (if idx = k then x else 1) * evalRest idx := by
        intro x idx
        by_cases h : idx = k <;> simp [h, evalRest]
      have hpow_triple : ∀ (x : (ZMod q)ˣ) (a₁ a₂ a₃ : Fin n),
          (if h : a₁ = k then x else rest ⟨a₁, h⟩) *
          (if h : a₂ = k then x else rest ⟨a₂, h⟩) *
          (if h : a₃ = k then x else rest ⟨a₃, h⟩) =
          x ^ (Multiset.count k ({a₁, a₂, a₃} : Multiset (Fin n))) *
            (evalRest a₁ * evalRest a₂ * evalRest a₃) := by
        intro x a₁ a₂ a₃
        rw [hsplit_idx x a₁, hsplit_idx x a₂, hsplit_idx x a₃]
        have hcnt : Multiset.count k ({a₁, a₂, a₃} : Multiset (Fin n)) =
            (if a₁ = k then 1 else 0) + (if a₂ = k then 1 else 0) + (if a₃ = k then 1 else 0) := by
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          by_cases h1 : k = a₁ <;> by_cases h2 : k = a₂ <;> by_cases h3 : k = a₃ <;>
            simp [h1, h2, h3, eq_comm] <;> omega
        rw [hcnt, pow_add, pow_add]
        by_cases h1 : a₁ = k <;> by_cases h2 : a₂ = k <;> by_cases h3 : a₃ = k <;>
          simp [h1, h2, h3] <;> ac_rfl
      set CL : (ZMod q)ˣ := evalRest i₁ * evalRest i₂ * evalRest i₃
      set CR : (ZMod q)ˣ := signUnit b * (evalRest j₁ * evalRest j₂ * evalRest j₃)
      by_cases hgt : mR < mL
      · set e := mL - mR
        have he1 : 1 ≤ e := by omega
        have he3 : e ≤ 3 := by omega
        have hfilt :
            ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
              (if h : i₁ = k then x else rest ⟨i₁, h⟩) *
              (if h : i₂ = k then x else rest ⟨i₂, h⟩) *
              (if h : i₃ = k then x else rest ⟨i₃, h⟩) =
              signUnit b *
                ((if h : j₁ = k then x else rest ⟨j₁, h⟩) *
                 (if h : j₂ = k then x else rest ⟨j₂, h⟩) *
                 (if h : j₃ = k then x else rest ⟨j₃, h⟩))) ⊆
            (Finset.univ : Finset (ZMod q)ˣ).filter fun x => x ^ e = CR * CL⁻¹ := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [hpow_triple x i₁ i₂ i₃, hpow_triple x j₁ j₂ j₃] at hx
          change x ^ mL * CL = signUnit b * (x ^ mR * (evalRest j₁ * evalRest j₂ * evalRest j₃)) at hx
          have hmL_eq : mL = e + mR := by omega
          rw [hmL_eq, pow_add] at hx
          have h1 : x ^ e * CL * x ^ mR = CR * x ^ mR := by
            calc x ^ e * CL * x ^ mR = x ^ e * x ^ mR * CL := by ac_rfl
              _ = CR * x ^ mR := by rw [hx]; simp only [CR]; ac_rfl
          have h2 : x ^ e * CL = CR := mul_right_cancel h1
          calc x ^ e = (x ^ e * CL) * CL⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
            _ = CR * CL⁻¹ := by rw [h2]
        exact (Finset.card_le_card hfilt).trans (card_pow_roots_units_le hq he1 he3 (CR * CL⁻¹))
      · set e := mR - mL
        have he1 : 1 ≤ e := by omega
        have he3 : e ≤ 3 := by omega
        have hfilt :
            ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
              (if h : i₁ = k then x else rest ⟨i₁, h⟩) *
              (if h : i₂ = k then x else rest ⟨i₂, h⟩) *
              (if h : i₃ = k then x else rest ⟨i₃, h⟩) =
              signUnit b *
                ((if h : j₁ = k then x else rest ⟨j₁, h⟩) *
                 (if h : j₂ = k then x else rest ⟨j₂, h⟩) *
                 (if h : j₃ = k then x else rest ⟨j₃, h⟩))) ⊆
            (Finset.univ : Finset (ZMod q)ˣ).filter fun x => x ^ e = CL * CR⁻¹ := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [hpow_triple x i₁ i₂ i₃, hpow_triple x j₁ j₂ j₃] at hx
          change x ^ mL * CL = signUnit b * (x ^ mR * (evalRest j₁ * evalRest j₂ * evalRest j₃)) at hx
          have hmR_eq : mR = e + mL := by omega
          rw [hmR_eq, pow_add] at hx
          have h1 : x ^ e * CR * x ^ mL = CL * x ^ mL := by
            calc x ^ e * CR * x ^ mL
                = signUnit b * (x ^ e * x ^ mL * (evalRest j₁ * evalRest j₂ * evalRest j₃)) := by
                  simp only [CR]; ac_rfl
              _ = CL * x ^ mL := by rw [← hx]; ac_rfl
          have h2 : x ^ e * CR = CL := mul_right_cancel h1
          calc x ^ e = (x ^ e * CR) * CR⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
            _ = CL * CR⁻¹ := by rw [h2]
        exact (Finset.card_le_card hfilt).trans (card_pow_roots_units_le hq he1 he3 (CL * CR⁻¹))
  calc ((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3b q s).card
      ≤ ((Finset.univ : Finset (SixIdx n)).biUnion B6).card := Finset.card_le_card hsub
    _ ≤ ∑ p : SixIdx n, (B6 p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : SixIdx n, 8 * 3 ^ q.primeFactors.card * (Nat.totient q) ^ (n - 1) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = Fintype.card (SixIdx n) * (8 * 3 ^ q.primeFactors.card * (Nat.totient q) ^ (n - 1)) := by simp
    _ = 16 * n ^ 6 * 3 ^ q.primeFactors.card * (Nat.totient q) ^ (n - 1) := by
        simp only [SixIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring

/-! ### Part 3: Bad-Set Bound for `(G2)` (Cases 2A, 2B, 2C via Lemma 6.2) -/

/-- Helper: extract a small integer `w` with `|w| < η₀ * q` from `distToInt (h * z.val / q) < η₀`. -/
private lemma exists_small_int_of_distToInt {q h : ℕ} [NeZero q] (hq : 1 ≤ q) {η₀ : ℝ}
    (z : ZMod q) (hdist : distToInt ((h : ℝ) * ((z.val : ℕ) : ℝ) / (q : ℝ)) < η₀) :
    ∃ w : ℤ, |(w : ℝ)| < η₀ * (q : ℝ) ∧ (w : ZMod q) = (h : ZMod q) * z := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set x : ℝ := (h : ℝ) * ((z.val : ℕ) : ℝ) / (q : ℝ)
  set k : ℤ := round x
  set w : ℤ := (h : ℤ) * (z.val : ℤ) - k * (q : ℤ)
  refine ⟨w, ?_, ?_⟩
  · have hw_div : (w : ℝ) / (q : ℝ) = x - (k : ℝ) := by
      simp only [w, x, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp [hq_pos.ne']
    have habs : |x - (k : ℝ)| < η₀ := by simpa [distToInt, x, k] using hdist
    have hmul : |(w : ℝ)| = |x - (k : ℝ)| * (q : ℝ) := by
      rw [← hw_div, abs_div, abs_of_pos hq_pos, div_mul_cancel₀ _ hq_pos.ne']
    rw [hmul]
    exact mul_lt_mul_of_pos_right habs hq_pos
  · simp only [w, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero]
    rw [ZMod.natCast_zmod_val]

/-- Helper: `∑_{g ∣ q} g * #{|w| < L | w ≡ c (mod g)} ≤ τ(q) * (2 L + B)` whenever `g ≤ B`
on all contributing `g`. -/
private lemma card_linear_int_shift_le {q : ℕ} (hq : 1 ≤ q) (L : ℝ) (hL : 0 < L)
    (c₀ : ℤ) (_hbound : L + |(c₀ : ℝ)| < (q : ℝ)) :
    let B : ℕ := Nat.floor L + 1
    ((∑ w ∈ (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun w : ℤ =>
        |(w : ℝ)| < L ∧ w - c₀ ≠ 0,
      Nat.gcd (w - c₀).natAbs q : ℕ) : ℝ) ≤
      (q.divisors.card : ℝ) * (3 * L + |(c₀ : ℝ)|) := by
  intro B
  set W := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun w : ℤ => |(w : ℝ)| < L ∧ w - c₀ ≠ 0
  -- Group `w ∈ W` by `g = Nat.gcd (w - c₀).natAbs q ∈ q.divisors`.
  have hpart :
      ∑ w ∈ W, Nat.gcd (w - c₀).natAbs q ≤
      ∑ g ∈ q.divisors, g * (W.filter fun w => (g : ℤ) ∣ (w - c₀)).card := by
    have h1 : ∑ w ∈ W, Nat.gcd (w - c₀).natAbs q =
        ∑ g ∈ q.divisors, ∑ w ∈ W.filter (fun w => Nat.gcd (w - c₀).natAbs q = g), g := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => Nat.gcd (w - c₀).natAbs q)]
      · apply Finset.sum_congr rfl
        intro g _
        exact Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
      · intro w _
        exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩
    rw [h1]
    apply Finset.sum_le_sum
    intro g _
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    apply Nat.mul_le_mul_left g
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, Int.natCast_dvd.mpr (hw.2 ▸ Nat.gcd_dvd_left _ _)⟩
  have hr : ((∑ w ∈ W, Nat.gcd (w - c₀).natAbs q : ℕ) : ℝ) ≤
      ∑ g ∈ q.divisors, (g : ℝ) * ((W.filter fun w => (g : ℤ) ∣ (w - c₀)).card : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hpart
    simpa [Nat.cast_sum, Nat.cast_mul] using this
  apply hr.trans
  calc ∑ g ∈ q.divisors, (g : ℝ) * ((W.filter fun w => (g : ℤ) ∣ (w - c₀)).card : ℝ)
      ≤ ∑ _g ∈ q.divisors, (3 * L + |(c₀ : ℝ)|) := by
        apply Finset.sum_le_sum
        intro g hg
        have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors hg
        by_cases hne : (W.filter fun w => (g : ℤ) ∣ (w - c₀)).Nonempty
        · obtain ⟨w₀, hw₀⟩ := hne
          obtain ⟨hw₀W, hg_dvd⟩ := Finset.mem_filter.mp hw₀
          obtain ⟨_, hw₀_lt, hw₀_ne⟩ := Finset.mem_filter.mp hw₀W
          have hg_le : (g : ℝ) ≤ L + |(c₀ : ℝ)| := by
            have hgnat : g ∣ (w₀ - c₀).natAbs := Int.natCast_dvd.mp hg_dvd
            have hle_nat : g ≤ (w₀ - c₀).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hw₀_ne) hgnat
            have hle_z : (g : ℤ) ≤ |w₀ - c₀| := by
              rw [← Int.natCast_natAbs]; exact_mod_cast hle_nat
            have hle_r : (g : ℝ) ≤ |(w₀ : ℝ) - (c₀ : ℝ)| := by exact_mod_cast hle_z
            have htri : |(w₀ : ℝ) - (c₀ : ℝ)| ≤ |(w₀ : ℝ)| + |(c₀ : ℝ)| := abs_sub _ _
            linarith
          have hsub : (W.filter fun w => (g : ℤ) ∣ (w - c₀)) ⊆
              (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun w : ℤ =>
                |(w : ℝ)| < L ∧ (w : ZMod g) = (c₀ : ZMod g) := by
            intro w hw
            obtain ⟨hwW, hgd⟩ := Finset.mem_filter.mp hw
            obtain ⟨hIcc, hw_lt, _⟩ := Finset.mem_filter.mp hwW
            simp only [Finset.mem_filter]
            refine ⟨hIcc, hw_lt, ?_⟩
            have h0 : ((w - c₀ : ℤ) : ZMod g) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hgd
            rw [Int.cast_sub] at h0
            exact sub_eq_zero.mp h0
          have hcard := int_interval_mod_card_le g hg_pos L (le_of_lt hL) (c₀ : ZMod g)
          have hcard_le : ((W.filter fun w => (g : ℤ) ∣ (w - c₀)).card : ℝ) ≤
              2 * L / (g : ℝ) + 1 :=
            (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcard
          have hmul := mul_le_mul_of_nonneg_left hcard_le (by positivity : (0 : ℝ) ≤ (g : ℝ))
          have hident : (g : ℝ) * (2 * L / (g : ℝ) + 1) = 2 * L + (g : ℝ) := by
            have hg0 : (g : ℝ) ≠ 0 := by positivity
            field_simp [hg0]
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, mul_zero]
          have := abs_nonneg (c₀ : ℝ)
          linarith
    _ = (q.divisors.card : ℝ) * (3 * L + |(c₀ : ℝ)|) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Helper for `(G2)` Case 2C-ii: sums Lemma 6.2 over `d₀ ∣ q` (`d₀ ≤ D`). -/
private lemma bad_G2_Q2Cii_card {q h M : ℕ} [NeZero q] (hq : 3 ≤ q) (hh1 : 1 ≤ h) (hhM : h ≤ M)
    (D η₀ : ℝ) (hD_pos : 0 < D) (hMDq : 2 * (M : ℝ) * D < (q : ℝ)) (hη₀_pos : 0 < η₀) (hη4 : η₀ < 1 / 4)
    (σ₀ : Bool) :
    (((Finset.univ : Finset (ZMod q)ˣ).filter fun r₀ : (ZMod q)ˣ =>
      let r' := if σ₀ then r₀ else -r₀
      ∃ d₀ ∈ q.divisors, (d₀ : ℝ) ≤ D ∧ ratioGcd q r' true = d₀ ∧
        distToInt ((h : ℝ) *
          ((((crtMultiplier q r' true : ZMod q) *
            (((r'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀).card : ℝ) ≤
    4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
      (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) + (M : ℝ) * (2 * η₀ * (q : ℝ) + 1) := by
  classical
  have htau1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
    have : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  have h4pow1 : (1 : ℝ) ≤ (4 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  let m₀_fn : (ZMod q)ˣ → (ZMod q)ˣ := fun r => crtMultiplier q r true
  let S_d (d₀ : ℕ) : Finset (ZMod q)ˣ :=
    if (d₀ : ℝ) ≤ D then
      Finset.univ.filter fun r' : (ZMod q)ˣ =>
        ratioGcd q r' true = d₀ ∧
        distToInt ((h : ℝ) *
          ((((m₀_fn r' : ZMod q) * (((r'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) /
            (q : ℝ)) < η₀
    else ∅
  have hcard_norm :
      ((Finset.univ : Finset (ZMod q)ˣ).filter fun r₀ : (ZMod q)ˣ =>
        let r' := if σ₀ then r₀ else -r₀
        ∃ d₀ ∈ q.divisors, (d₀ : ℝ) ≤ D ∧ ratioGcd q r' true = d₀ ∧
          distToInt ((h : ℝ) *
            ((((crtMultiplier q r' true : ZMod q) *
              (((r'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀).card ≤
      (q.divisors.biUnion S_d).card := by
    let f : (ZMod q)ˣ → (ZMod q)ˣ := fun r₀ => if σ₀ then r₀ else -r₀
    have hfinj : Function.Injective f := by
      intro x y hxy; cases σ₀ <;> simp [f] at hxy <;> exact hxy
    have hmaps : ∀ r₀ ∈ (Finset.univ : Finset (ZMod q)ˣ).filter fun r₀ : (ZMod q)ˣ =>
        let r' := if σ₀ then r₀ else -r₀
        ∃ d₀ ∈ q.divisors, (d₀ : ℝ) ≤ D ∧ ratioGcd q r' true = d₀ ∧
          distToInt ((h : ℝ) *
            ((((crtMultiplier q r' true : ZMod q) *
              (((r'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀,
        f r₀ ∈ q.divisors.biUnion S_d := by
      intro r₀ hr₀
      obtain ⟨d₀, hd₀, hd₀D, hgd, hlt⟩ := (Finset.mem_filter.mp hr₀).2
      simp only [Finset.mem_biUnion, S_d]
      refine ⟨d₀, hd₀, ?_⟩
      simp only [hd₀D, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hgd, hlt⟩
    exact Finset.card_le_card_of_injOn f hmaps (fun _ _ _ _ h => hfinj h)
  have hbi_r :
      (((Finset.univ : Finset (ZMod q)ˣ).filter fun r₀ : (ZMod q)ˣ =>
        let r' := if σ₀ then r₀ else -r₀
        ∃ d₀ ∈ q.divisors, (d₀ : ℝ) ≤ D ∧ ratioGcd q r' true = d₀ ∧
          distToInt ((h : ℝ) *
            ((((crtMultiplier q r' true : ZMod q) *
              (((r'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀).card : ℝ) ≤
      ∑ d₀ ∈ q.divisors, ((S_d d₀).card : ℝ) := by
    exact_mod_cast hcard_norm.trans Finset.card_biUnion_le
  apply hbi_r.trans
  calc ∑ d₀ ∈ q.divisors, ((S_d d₀).card : ℝ)
      ≤ ∑ _d₀ ∈ q.divisors,
          ((M : ℝ) * D + 4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
            (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D)) := by
        apply Finset.sum_le_sum
        intro d₀ hd₀
        have hd₀_dvd : d₀ ∣ q := Nat.dvd_of_mem_divisors hd₀
        by_cases hd₀D : (d₀ : ℝ) ≤ D
        · simp only [S_d, hd₀D, ↓reduceIte]
          have hcard_nat :
              ((Finset.univ : Finset (ZMod q)ˣ).filter fun r' : (ZMod q)ˣ =>
                ratioGcd q r' true = d₀ ∧
                distToInt ((h : ℝ) *
                  ((((m₀_fn r' : ZMod q) * (((r'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) /
                    (q : ℝ)) < η₀).card =
              Nat.card {r' : (ZMod q)ˣ //
                ratioGcd q r' true = d₀ ∧
                distToInt ((h : ℝ) *
                  ((((m₀_fn r' : ZMod q) * (((r'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) /
                    (q : ℝ)) < η₀} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hcard_nat]
          apply lem_6_2_mod16_quadratic_proved q d₀ h M D η₀ hq hd₀_dvd hd₀D hh1 hhM
            hMDq hη₀_pos hη4 m₀_fn
          intro r hr
          have hr_ne1 : (r : ZMod q) ≠ signZMod true := by
            intro h1
            have hr1 : ratioGcd q r true = q := by simp [ratioGcd, h1]
            rw [hr1] at hr
            have hqD : (q : ℝ) ≤ D := hr ▸ hd₀D
            nlinarith [hqD, hM1, hMDq, hD_pos]
          simpa [m₀_fn, signZMod, hr] using (lem_4_1_crt_lift_proved q hq r true hr_ne1).1
        · simp only [S_d, hd₀D, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    _ = (q.divisors.card : ℝ) * ((M : ℝ) * D +
          4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
            (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
          (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) + (M : ℝ) * (2 * η₀ * (q : ℝ) + 1) := by
        have htau3 : (q.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) ^ 3 := by
          nlinarith [sq_nonneg (q.divisors.card : ℝ), htau1]
        have h1 : (q.divisors.card : ℝ) * ((M : ℝ) * D) ≤
            4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 * ((M : ℝ) * D) := by
          have hcoef : (q.divisors.card : ℝ) ≤
              4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 := by
            nlinarith [htau3, h4pow1, htau1]
          exact mul_le_mul_of_nonneg_right hcoef (by positivity)
        have h2 : 0 ≤ (M : ℝ) * (2 * η₀ * (q : ℝ) + 1) := by positivity
        have hexp :
            (q.divisors.card : ℝ) * ((M : ℝ) * D +
              4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
                (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D)) =
            (q.divisors.card : ℝ) * ((M : ℝ) * D) +
            4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
              (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) := by ring
        have hsum_eq :
            4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 * ((M : ℝ) * D) +
            4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
              (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) =
            4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
              (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) := by ring
        linarith [h1, h2, hexp, hsum_eq]

/-- Explicit bad-set bound for `(G2)` given `OffDiagonal` and `CondG1` at `q ≥ q₀`. -/
private lemma bad_G2_card_le (n q : ℕ) (α κ : ℝ) (_hn : 3 ≤ n) (hq : 3 ≤ q)
    (hM2 : 2 ≤ fejerParam n q)
    (hLpos : 1 ≤ bandLen n q α κ (bandCount n - 1))
    (hMDq : 2 * (fejerParam n q : ℝ) * gcdBound q α < (q : ℝ))
    (hη4 : (fejerParam n q : ℝ) / (bandLen n q α κ (bandCount n - 1) : ℝ) < 1 / 4) :
    let M := fejerParam n q
    let D := gcdBound q α
    let η₀ := (M : ℝ) / (bandLen n q α κ (bandCount n - 1) : ℝ)
    (Nat.card {s : Omega n q // OffDiagonal s ∧ CondG1 q α s ∧ ¬ CondG2 q α κ s} : ℝ) ≤
      4 * (n : ℝ) ^ 4 * (M : ℝ) *
        (4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
          (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) +
         (M : ℝ) * (2 * η₀ * (q : ℝ) + 1)) *
        (Nat.totient q : ℝ) ^ (n - 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set M := fejerParam n q
  set D := gcdBound q α
  set L := bandLen n q α κ (bandCount n - 1)
  set η₀ : ℝ := (M : ℝ) / (L : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hη₀_pos : 0 < η₀ := div_pos hM_pos hL_pos
  have hD_pos : 0 < D := Real.rpow_pos_of_pos (by positivity) α
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have htau1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
    have : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  have h4pow1 : (1 : ℝ) ≤ (4 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
  have : Finite (IndexTriple n) := indexTriple_finite_bl n
  let _ : Fintype (IndexTriple n) := Fintype.ofFinite (IndexTriple n)
  let K_big : ℝ :=
    4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
      (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) +
    (M : ℝ) * (2 * η₀ * (q : ℝ) + 1)
  -- Per `(t₀, t, h)` bad set
  let BadTri (p : (IndexTriple n × IndexTriple n) × ℕ) : Finset (Omega n q) :=
    if p.1.2 = p.1.1 then ∅
    else Finset.univ.filter fun s : Omega n q =>
      OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((p.2 : ℝ) * angleOf q s p.1.1 p.1.2) < η₀
  have hsub : ((Finset.univ : Finset (Omega n q)).filter fun s =>
        OffDiagonal s ∧ CondG1 q α s ∧ ¬ CondG2 q α κ s) ⊆
      ((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.Ico 1 M).biUnion BadTri := by
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    obtain ⟨hoff, hG1, hnotG2⟩ := hs'
    simp only [CondG2] at hnotG2
    push Not at hnotG2
    obtain ⟨t₀, t, hne, h, hh1, hhM, hlt⟩ := hnotG2
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico,
               BadTri]
    refine ⟨((t₀, t), h), ⟨hh1, hhM⟩, ?_⟩
    simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hoff, hG1, hlt⟩
  -- Bound each `BadTri ((t₀, t), h)` by `K_big * φ(q)^{n - 1}`!
  have hper : ∀ p ∈ ((Finset.univ : Finset (IndexTriple n)) ×ˢ Finset.univ) ×ˢ Finset.Ico 1 M,
      ((BadTri p).card : ℝ) ≤ K_big * (Nat.totient q : ℝ) ^ (n - 1) := by
    rintro ⟨⟨t₀, t⟩, h⟩ hp
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp (Finset.mem_product.mp hp).2).1
    have hhM : h < M := (Finset.mem_Ico.mp (Finset.mem_product.mp hp).2).2
    have hhM_le : h ≤ M := le_of_lt hhM
    by_cases hne : t = t₀
    · simp only [BadTri, hne, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    · simp only [BadTri, hne, ↓reduceIte]
      -- Case split on whether `{t.i, t.j} ⊆ {t₀.i, t₀.j}`!
      by_cases hex : t.i ≠ t₀.i ∧ t.i ≠ t₀.j
      · -- Case 2A (i): `t.i ∉ {t₀.i, t₀.j}`, fix all coords `≠ t.i`!
        set Bw : ℕ := Nat.floor (η₀ * (q : ℝ)) + 1
        have hnat : ((Finset.univ : Finset (Omega n q)).filter fun s =>
              OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀).card ≤
            ((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)).card *
              h * (Nat.totient q) ^ (n - 1) := by
          apply card_omega_filter_of_coord_bound t.i _ _
          intro rest
          -- `s t₀.i`, `s t₀.j`, `s t.j` depend only on `rest`, NOT on `x = s t.i`!
          set si0 : (ZMod q)ˣ := rest ⟨t₀.i, hex.1.symm⟩
          set sj0 : (ZMod q)ˣ := rest ⟨t₀.j, hex.2.symm⟩
          set sj : (ZMod q)ˣ := rest ⟨t.j, t.hij.symm⟩
          set m₀ : (ZMod q)ˣ := crtMultiplier q (si0 * sj0⁻¹) t₀.σ
          set W := (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)
          let Fx (w : ℤ) : Finset (ZMod q)ˣ :=
            Finset.univ.filter fun x : (ZMod q)ˣ =>
              ((h : ℤ) : ZMod q) * (x : ZMod q) =
                ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (w : ZMod q) * (sj : ZMod q) +
                  (h : ZMod q) * signZMod t.σ * (sj : ZMod q)
          have hsub_x :
              ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
                let s : Omega n q := fun j => if hj : j = t.i then x else rest ⟨j, hj⟩
                OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀) ⊆
              W.biUnion Fx := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            obtain ⟨_, _, hdist⟩ := hx
            set s : Omega n q := fun j => if hj : j = t.i then x else rest ⟨j, hj⟩
            have hs0i : s t₀.i = si0 := by simp [s, hex.1.symm, si0]
            have hs0j : s t₀.j = sj0 := by simp [s, hex.2.symm, sj0]
            have hsti : s t.i = x := by simp [s]
            have hstj : s t.j = sj := by simp [s, t.hij.symm, sj]
            have hdist' : distToInt ((h : ℝ) *
                ((((m₀ : ZMod q) * (((x * sj⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t.σ)).val : ℕ) : ℝ) /
                  (q : ℝ)) < η₀ := by
              simpa [angleOf, hs0i, hs0j, hsti, hstj, m₀, mul_div_assoc] using hdist
            obtain ⟨w, hw_lt, hw_eq⟩ := exists_small_int_of_distToInt (by omega) _ hdist'
            have hw_mem : w ∈ W := by
              simp only [W, Finset.mem_filter, Finset.mem_Icc]
              have hfl := Nat.lt_floor_add_one (η₀ * (q : ℝ))
              have h1 : (w : ℝ) < (Bw : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).2]
              have h2 : -(Bw : ℝ) < (w : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).1]
              exact ⟨⟨le_of_lt (by exact_mod_cast h2), le_of_lt (by exact_mod_cast h1)⟩, hw_lt⟩
            simp only [Finset.mem_biUnion, Fx, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨w, hw_mem, ?_⟩
            have hm_inv : ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (m₀ : ZMod q) = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            have hsj_inv : ((sj⁻¹ : (ZMod q)ˣ) : ZMod q) * (sj : ZMod q) = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            have hstep : ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (w : ZMod q) * (sj : ZMod q) =
                (h : ZMod q) * (x : ZMod q) - (h : ZMod q) * signZMod t.σ * (sj : ZMod q) := by
              rw [hw_eq]
              calc ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) *
                    ((h : ZMod q) * ((m₀ : ZMod q) * (((x * sj⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t.σ))) *
                    (sj : ZMod q)
                  = (h : ZMod q) * (((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (m₀ : ZMod q)) *
                      ((x : ZMod q) * (((sj⁻¹ : (ZMod q)ˣ) : ZMod q) * (sj : ZMod q)) -
                        signZMod t.σ * (sj : ZMod q)) := by simp only [Units.val_mul]; ring
                _ = (h : ZMod q) * (x : ZMod q) - (h : ZMod q) * signZMod t.σ * (sj : ZMod q) := by
                    rw [hm_inv, hsj_inv]; ring
            push_cast
            linear_combination -hstep
          calc _ ≤ (W.biUnion Fx).card := Finset.card_le_card hsub_x
            _ ≤ ∑ w ∈ W, (Fx w).card := Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ W, h := by
                apply Finset.sum_le_sum; intro w _
                exact (card_linear_zmod_units_le (by omega) (h : ℤ) _).trans
                  (Nat.le_of_dvd hh1 (Nat.gcd_dvd_left h q))
            _ = W.card * h := by simp
        have hW_card : (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
            |(w : ℝ)| < η₀ * (q : ℝ)).card : ℝ) ≤ 2 * η₀ * (q : ℝ) + 1 := by
          have hc := int_interval_mod_card_le 1 (le_refl 1) (η₀ * (q : ℝ)) (by positivity) (0 : ZMod 1)
          have heq : ((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)) =
              ((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                |(w : ℝ)| < η₀ * (q : ℝ) ∧ (w : ZMod 1) = 0) := by
            ext w; simp [Subsingleton.elim (w : ZMod 1) 0]
          rw [heq]
          have h1 : (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
              |(w : ℝ)| < η₀ * (q : ℝ) ∧ (w : ZMod 1) = 0).card : ℝ) ≤ 2 * (η₀ * (q : ℝ)) + 1 := by
            simpa [Bw] using hc
          linarith [h1]
        have hr : (((Finset.univ : Finset (Omega n q)).filter fun s =>
              OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀).card : ℝ) ≤
            (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)).card : ℝ) *
              (h : ℝ) * (Nat.totient q : ℝ) ^ (n - 1) := by exact_mod_cast hnat
        have hhM_r : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhM_le
        have hK : (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)).card : ℝ) *
            (h : ℝ) ≤ K_big := by
          have h1 : (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)).card : ℝ) *
              (h : ℝ) ≤ (2 * η₀ * (q : ℝ) + 1) * (M : ℝ) :=
            mul_le_mul hW_card hhM_r (by positivity) (by positivity)
          have h2 : 0 ≤ 4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
              (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) := by positivity
          linarith
        exact hr.trans (mul_le_mul_of_nonneg_right hK (by positivity))
      · by_cases hexj : t.j ≠ t₀.i ∧ t.j ≠ t₀.j
        · -- Case 2A (j): `t.j ∉ {t₀.i, t₀.j}`, fix all coords `≠ t.j`!
          set Bw : ℕ := Nat.floor (η₀ * (q : ℝ)) + 1
          have hnat : ((Finset.univ : Finset (Omega n q)).filter fun s =>
                OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀).card ≤
              ((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)).card *
                h * (Nat.totient q) ^ (n - 1) := by
            apply card_omega_filter_of_coord_bound t.j _ _
            intro rest
            set si0 : (ZMod q)ˣ := rest ⟨t₀.i, hexj.1.symm⟩
            set sj0 : (ZMod q)ˣ := rest ⟨t₀.j, hexj.2.symm⟩
            set si : (ZMod q)ˣ := rest ⟨t.i, t.hij⟩
            set m₀ : (ZMod q)ˣ := crtMultiplier q (si0 * sj0⁻¹) t₀.σ
            set W := (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)
            -- Rewrite in terms of `y = x⁻¹` (bijection on `(ZMod q)ˣ`).
            let Fx (w : ℤ) : Finset (ZMod q)ˣ :=
              Finset.univ.filter fun x : (ZMod q)ˣ =>
                ((h : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) =
                  (((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (w : ZMod q) + (h : ZMod q) * signZMod t.σ) *
                    ((si⁻¹ : (ZMod q)ˣ) : ZMod q)
            have hsub_x :
                ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
                  let s : Omega n q := fun j => if hj : j = t.j then x else rest ⟨j, hj⟩
                  OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀) ⊆
                W.biUnion Fx := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              obtain ⟨_, _, hdist⟩ := hx
              set s : Omega n q := fun j => if hj : j = t.j then x else rest ⟨j, hj⟩
              have hs0i : s t₀.i = si0 := by simp [s, hexj.1.symm, si0]
              have hs0j : s t₀.j = sj0 := by simp [s, hexj.2.symm, sj0]
              have hsti : s t.i = si := by simp [s, t.hij, si]
              have hstj : s t.j = x := by simp [s]
              have hdist' : distToInt ((h : ℝ) *
                  ((((m₀ : ZMod q) * (((si * x⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t.σ)).val : ℕ) : ℝ) /
                    (q : ℝ)) < η₀ := by
                simpa [angleOf, hs0i, hs0j, hsti, hstj, m₀, mul_div_assoc] using hdist
              obtain ⟨w, hw_lt, hw_eq⟩ := exists_small_int_of_distToInt (by omega) _ hdist'
              have hw_mem : w ∈ W := by
                simp only [W, Finset.mem_filter, Finset.mem_Icc]
                have hfl := Nat.lt_floor_add_one (η₀ * (q : ℝ))
                have h1 : (w : ℝ) < (Bw : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).2]
                have h2 : -(Bw : ℝ) < (w : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).1]
                exact ⟨⟨le_of_lt (by exact_mod_cast h2), le_of_lt (by exact_mod_cast h1)⟩, hw_lt⟩
              simp only [Finset.mem_biUnion, Fx, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨w, hw_mem, ?_⟩
              have hm_inv : ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (m₀ : ZMod q) = 1 := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
              have hsi_inv : (si : ZMod q) * ((si⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              have hstep :
                  (((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (w : ZMod q) + (h : ZMod q) * signZMod t.σ) *
                    ((si⁻¹ : (ZMod q)ˣ) : ZMod q) =
                  (h : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
                rw [hw_eq]
                calc (((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) *
                        ((h : ZMod q) * ((m₀ : ZMod q) * (((si * x⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t.σ))) +
                      (h : ZMod q) * signZMod t.σ) * ((si⁻¹ : (ZMod q)ˣ) : ZMod q)
                    = (h : ZMod q) * (((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (m₀ : ZMod q)) *
                        (((si : ZMod q) * ((si⁻¹ : (ZMod q)ˣ) : ZMod q)) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) -
                          signZMod t.σ * ((si⁻¹ : (ZMod q)ˣ) : ZMod q)) +
                      (h : ZMod q) * signZMod t.σ * ((si⁻¹ : (ZMod q)ˣ) : ZMod q) := by
                        simp only [Units.val_mul]; ring
                  _ = (h : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hm_inv, hsi_inv]; ring
              push_cast
              exact hstep.symm
            calc _ ≤ (W.biUnion Fx).card := Finset.card_le_card hsub_x
              _ ≤ ∑ w ∈ W, (Fx w).card := Finset.card_biUnion_le
              _ ≤ ∑ _w ∈ W, h := by
                  apply Finset.sum_le_sum; intro w _
                  -- Biject `x ↦ x⁻¹` to apply `card_linear_zmod_units_le`.
                  have hinv_card : (Fx w).card =
                      ((Finset.univ : Finset (ZMod q)ˣ).filter fun y : (ZMod q)ˣ =>
                        ((h : ℤ) : ZMod q) * (y : ZMod q) =
                          (((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (w : ZMod q) + (h : ZMod q) * signZMod t.σ) *
                            ((si⁻¹ : (ZMod q)ˣ) : ZMod q)).card := by
                    refine Finset.card_bij (fun x _ => x⁻¹) ?_ ?_ ?_
                    · intro x hx; simpa [Fx] using hx
                    · intro x₁ _ x₂ _ h; exact inv_injective h
                    · intro y hy; exact ⟨y⁻¹, by simpa [Fx] using hy, inv_inv y⟩
                  rw [hinv_card]
                  exact (card_linear_zmod_units_le (by omega) (h : ℤ) _).trans
                    (Nat.le_of_dvd hh1 (Nat.gcd_dvd_left h q))
              _ = W.card * h := by simp
          have hW_card : (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
              |(w : ℝ)| < η₀ * (q : ℝ)).card : ℝ) ≤ 2 * η₀ * (q : ℝ) + 1 := by
            have hc := int_interval_mod_card_le 1 (le_refl 1) (η₀ * (q : ℝ)) (by positivity) (0 : ZMod 1)
            have heq : ((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)) =
                ((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                  |(w : ℝ)| < η₀ * (q : ℝ) ∧ (w : ZMod 1) = 0) := by
              ext w; simp [Subsingleton.elim (w : ZMod 1) 0]
            rw [heq]
            have h1 : (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                |(w : ℝ)| < η₀ * (q : ℝ) ∧ (w : ZMod 1) = 0).card : ℝ) ≤ 2 * (η₀ * (q : ℝ)) + 1 := by
              simpa [Bw] using hc
            linarith [h1]
          have hr : (((Finset.univ : Finset (Omega n q)).filter fun s =>
                OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀).card : ℝ) ≤
              (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)).card : ℝ) *
                (h : ℝ) * (Nat.totient q : ℝ) ^ (n - 1) := by exact_mod_cast hnat
          have hhM_r : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhM_le
          have hK : (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)).card : ℝ) *
              (h : ℝ) ≤ K_big := by
            have h1 : (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ => |(w : ℝ)| < η₀ * (q : ℝ)).card : ℝ) *
                (h : ℝ) ≤ (2 * η₀ * (q : ℝ) + 1) * (M : ℝ) :=
              mul_le_mul hW_card hhM_r (by positivity) (by positivity)
            have h2 : 0 ≤ 4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
                (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) := by positivity
            linarith
          exact hr.trans (mul_le_mul_of_nonneg_right hK (by positivity))
        · -- `{t.i, t.j} = {t₀.i, t₀.j}`! Split on `t.i = t₀.i ∧ t.j = t₀.j` (2B) vs swapped (2C)!
          have hpair_cases :
              (t.i = t₀.i ∧ t.j = t₀.j ∧ t.σ = !t₀.σ) ∨
              (t.i = t₀.j ∧ t.j = t₀.i ∧ t.σ = t₀.σ) ∨
              (t.i = t₀.j ∧ t.j = t₀.i ∧ t.σ = !t₀.σ) := by
            push Not at hex hexj
            have h1 : t.i = t₀.i ∨ t.i = t₀.j := by
              by_cases h' : t.i = t₀.i
              · exact Or.inl h'
              · exact Or.inr (hex h')
            have h2 : t.j = t₀.i ∨ t.j = t₀.j := by
              by_cases h' : t.j = t₀.i
              · exact Or.inl h'
              · exact Or.inr (hexj h')
            rcases h1 with hi | hi <;> rcases h2 with hj | hj
            · exact absurd (hi.trans hj.symm) t.hij
            · left
              refine ⟨hi, hj, ?_⟩
              cases hσ1 : t.σ <;> cases hσ0 : t₀.σ <;> try rfl
              · exfalso; apply hne; cases t; cases t₀; simp_all
              · exfalso; apply hne; cases t; cases t₀; simp_all
            · cases hσ1 : t.σ <;> cases hσ0 : t₀.σ
              · right; left; exact ⟨hi, hj, rfl⟩
              · right; right; exact ⟨hi, hj, rfl⟩
              · right; right; exact ⟨hi, hj, rfl⟩
              · right; left; exact ⟨hi, hj, rfl⟩
            · exact absurd (hi.trans hj.symm) t.hij
          -- Reduce all 3 cases to a ratio predicate on `r₀ = s t₀.i * (s t₀.j)⁻¹`!
          have hratio_bound : ∀ Q : (ZMod q)ˣ → Prop, [DecidablePred Q] →
              (∀ s : Omega n q, OffDiagonal s → CondG1 q α s →
                distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀ → Q (s t₀.i * (s t₀.j)⁻¹)) →
              (((Finset.univ : Finset (ZMod q)ˣ).filter Q).card : ℝ) ≤ K_big →
              (((Finset.univ : Finset (Omega n q)).filter fun s =>
                OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀).card : ℝ) ≤
                K_big * (Nat.totient q : ℝ) ^ (n - 1) := by
            intro Q _ hQ hQcard
            have hle1 : ((Finset.univ : Finset (Omega n q)).filter fun s =>
                  OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀).card ≤
                ((Finset.univ : Finset (Omega n q)).filter fun s => Q (s t₀.i * (s t₀.j)⁻¹)).card := by
              apply Finset.card_le_card
              intro s hs
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
              exact hQ s hs.1 hs.2.1 hs.2.2
            have hle2 := card_omega_filter_ratio t₀.hij Q _ (le_refl _)
            have hr : (((Finset.univ : Finset (Omega n q)).filter fun s =>
                  OffDiagonal s ∧ CondG1 q α s ∧ distToInt ((h : ℝ) * angleOf q s t₀ t) < η₀).card : ℝ) ≤
                (((Finset.univ : Finset (ZMod q)ˣ).filter Q).card : ℝ) * (Nat.totient q : ℝ) ^ (n - 1) := by
              exact_mod_cast hle1.trans hle2
            exact hr.trans (mul_le_mul_of_nonneg_right hQcard (by positivity))
          -- Helper: `r ≠ ±1` for `OffDiagonal s`!
          have hr_ne_pm1 : ∀ (s : Omega n q), OffDiagonal s →
              ((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ signZMod t₀.σ := by
            intro s hoff heq
            have hunit : s t₀.i * (s t₀.j)⁻¹ = signUnit t₀.σ := by
              apply Units.ext
              cases hσ : t₀.σ <;>
                simp only [hσ, signUnit, signZMod, ↓reduceIte, Bool.false_eq_true,
                           Units.val_one, Units.val_neg] at heq ⊢ <;> exact heq
            have hmul : s t₀.i = signUnit t₀.σ * s t₀.j := by
              rw [← hunit, mul_assoc, inv_mul_cancel, mul_one]
            cases hσ : t₀.σ
            · rw [hσ] at hmul; simp only [signUnit, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hmul
              exact (hoff t₀.i t₀.j t₀.hij).2 hmul
            · rw [hσ] at hmul; simp only [signUnit, ↓reduceIte, one_mul] at hmul
              exact (hoff t₀.i t₀.j t₀.hij).1 hmul
          rcases hpair_cases with ⟨hi, hj, hσ⟩ | ⟨hi, hj, hσ⟩ | ⟨hi, hj, hσ⟩
          · -- **Case 2B**: `t = (t₀.i, t₀.j, !t₀.σ)` → linear congruence `(w - h d₀) * r₀ = (w + h d₀) * σ₀`!
            let Q2B (r₀ : (ZMod q)ˣ) : Prop :=
              ∃ d₀ ∈ q.divisors, (d₀ : ℝ) ≤ D ∧
                ∃ w : ℤ, |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - (h * d₀ : ℕ) ≠ 0 ∧
                  ((w - ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * (r₀ : ZMod q) =
                    ((w + ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * signZMod t₀.σ
            apply hratio_bound Q2B
            · intro s hoff hG1 hdist
              set r₀ := s t₀.i * (s t₀.j)⁻¹
              set d₀ := ratioGcd q r₀ t₀.σ
              have hd₀_dvd : d₀ ∣ q := Nat.gcd_dvd_right _ _
              have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_dvd_of_pos hd₀_dvd (by omega)
              have hd₀_le : (d₀ : ℝ) ≤ D := hG1 t₀
              have hcrt := (lem_4_1_crt_lift_proved q hq r₀ t₀.σ (hr_ne_pm1 s hoff)).1
              have hdist' : distToInt ((h : ℝ) *
                  ((((crtMultiplier q r₀ t₀.σ : ZMod q) * ((r₀ : ZMod q) + signZMod t₀.σ)).val : ℕ) : ℝ) /
                    (q : ℝ)) < η₀ := by
                have hsg : (signZMod (!t₀.σ) : ZMod q) = -(signZMod t₀.σ : ZMod q) := by
                  cases t₀.σ <;> simp [signZMod]
                simpa [angleOf, hi, hj, hσ, hsg, sub_neg_eq_add, r₀, mul_div_assoc] using hdist
              obtain ⟨w, hw_lt, hw_eq⟩ := exists_small_int_of_distToInt (by omega) _ hdist'
              have hlin : ((w - ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * (r₀ : ZMod q) =
                  ((w + ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * signZMod t₀.σ := by
                have hmul : ((r₀ : ZMod q) - signZMod t₀.σ) * (w : ZMod q) =
                    ((h * d₀ : ℕ) : ZMod q) * ((r₀ : ZMod q) + signZMod t₀.σ) := by
                  rw [hw_eq]
                  calc ((r₀ : ZMod q) - signZMod t₀.σ) *
                        ((h : ZMod q) * ((crtMultiplier q r₀ t₀.σ : ZMod q) * ((r₀ : ZMod q) + signZMod t₀.σ)))
                      = (h : ZMod q) * ((crtMultiplier q r₀ t₀.σ : ZMod q) * ((r₀ : ZMod q) - signZMod t₀.σ)) *
                          ((r₀ : ZMod q) + signZMod t₀.σ) := by ring
                    _ = ((h * d₀ : ℕ) : ZMod q) * ((r₀ : ZMod q) + signZMod t₀.σ) := by
                        rw [hcrt, Nat.cast_mul]
                rw [Nat.cast_mul] at hmul
                push_cast
                linear_combination hmul
              have hw_ne : w - ((h * d₀ : ℕ) : ℤ) ≠ 0 := by
                intro h0
                have hweq : w = ((h * d₀ : ℕ) : ℤ) := sub_eq_zero.mp h0
                rw [hweq, sub_self, Int.cast_zero, zero_mul] at hlin
                have h2hd0 : ((2 * (h * d₀) : ℕ) : ZMod q) = 0 := by
                  have hsg2 : (signZMod t₀.σ : ZMod q) * (signZMod t₀.σ : ZMod q) = 1 := by
                    cases t₀.σ <;> simp [signZMod]
                  have hmul_sg := congrArg (· * (signZMod t₀.σ : ZMod q)) hlin
                  simp only [zero_mul, mul_assoc, hsg2, mul_one] at hmul_sg
                  push_cast at hmul_sg ⊢
                  linear_combination -hmul_sg
                have hqdvd : q ∣ 2 * (h * d₀) := (ZMod.natCast_eq_zero_iff _ q).mp h2hd0
                have hle_q : q ≤ 2 * (h * d₀) := Nat.le_of_dvd (by positivity) hqdvd
                have hle_r : (q : ℝ) ≤ 2 * (h : ℝ) * (d₀ : ℝ) := by
                  have : (q : ℝ) ≤ ((2 * (h * d₀) : ℕ) : ℝ) := by exact_mod_cast hle_q
                  push_cast at this; linarith
                have hhh : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhM_le
                have hmd : 2 * (h : ℝ) * (d₀ : ℝ) ≤ 2 * (M : ℝ) * D := by
                  nlinarith
                linarith
              exact ⟨d₀, Nat.mem_divisors.mpr ⟨hd₀_dvd, by omega⟩, hd₀_le, w, hw_lt, hw_ne, hlin⟩
            · -- Count `Q2B`: sum over `d₀ ∣ q` and `w` using `card_linear_int_shift_le`!
              set Bw : ℕ := Nat.floor (η₀ * (q : ℝ)) + 1
              let S_d (d₀ : ℕ) : Finset (ZMod q)ˣ :=
                if (d₀ : ℝ) ≤ D then
                  ((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                    |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - ((h * d₀ : ℕ) : ℤ) ≠ 0).biUnion fun w =>
                    Finset.univ.filter fun r₀ : (ZMod q)ˣ =>
                      ((w - ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * (r₀ : ZMod q) =
                        ((w + ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * signZMod t₀.σ
                else ∅
              have hsub_d : ((Finset.univ : Finset (ZMod q)ˣ).filter Q2B) ⊆ q.divisors.biUnion S_d := by
                intro r₀ hr₀
                obtain ⟨d₀, hd₀, hd₀D, w, hw_lt, hw_ne, hlin⟩ := (Finset.mem_filter.mp hr₀).2
                simp only [Finset.mem_biUnion, S_d]
                refine ⟨d₀, hd₀, ?_⟩
                simp only [hd₀D, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
                           Finset.mem_univ, true_and]
                have hfl := Nat.lt_floor_add_one (η₀ * (q : ℝ))
                have h1 : (w : ℝ) < (Bw : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).2]
                have h2 : -(Bw : ℝ) < (w : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).1]
                exact ⟨w, ⟨⟨le_of_lt (by exact_mod_cast h2), le_of_lt (by exact_mod_cast h1)⟩,
                           hw_lt, hw_ne⟩, hlin⟩
              have hbi_r : (((Finset.univ : Finset (ZMod q)ˣ).filter Q2B).card : ℝ) ≤
                  ∑ d₀ ∈ q.divisors, ((S_d d₀).card : ℝ) := by
                have hnat : ((Finset.univ : Finset (ZMod q)ˣ).filter Q2B).card ≤
                    ∑ d₀ ∈ q.divisors, (S_d d₀).card :=
                  (Finset.card_le_card hsub_d).trans Finset.card_biUnion_le
                exact_mod_cast hnat
              apply hbi_r.trans
              calc ∑ d₀ ∈ q.divisors, ((S_d d₀).card : ℝ)
                  ≤ ∑ _d₀ ∈ q.divisors, (q.divisors.card : ℝ) * (3 * η₀ * (q : ℝ) + (M : ℝ) * D) := by
                    apply Finset.sum_le_sum
                    intro d₀ _
                    by_cases hd₀D : (d₀ : ℝ) ≤ D
                    · simp only [S_d, hd₀D, ↓reduceIte]
                      have hsum_nat :
                          (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                              |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - ((h * d₀ : ℕ) : ℤ) ≠ 0).biUnion fun w =>
                            Finset.univ.filter fun r₀ : (ZMod q)ˣ =>
                              ((w - ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * (r₀ : ZMod q) =
                                ((w + ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * signZMod t₀.σ).card ≤
                          ∑ w ∈ (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                              |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - ((h * d₀ : ℕ) : ℤ) ≠ 0,
                            Nat.gcd (w - ((h * d₀ : ℕ) : ℤ)).natAbs q := by
                        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
                        exact card_linear_zmod_units_le (by omega) _ _
                      have hhd_le : ((h * d₀ : ℕ) : ℝ) ≤ (M : ℝ) * D := by
                        push_cast
                        have hhM_r : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhM_le
                        exact mul_le_mul hhM_r hd₀D (by positivity) (by positivity)
                      have hshift := card_linear_int_shift_le (q := q) (by omega) (η₀ * (q : ℝ))
                        (by positivity) ((h * d₀ : ℕ) : ℤ) (by
                          rw [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ ((h * d₀ : ℕ) : ℝ) by positivity)]
                          nlinarith)
                      have hsr :
                          ((((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                              |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - ((h * d₀ : ℕ) : ℤ) ≠ 0).biUnion fun w =>
                            Finset.univ.filter fun r₀ : (ZMod q)ˣ =>
                              ((w - ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * (r₀ : ZMod q) =
                                ((w + ((h * d₀ : ℕ) : ℤ) : ℤ) : ZMod q) * signZMod t₀.σ).card : ℝ) ≤
                          (q.divisors.card : ℝ) * (3 * (η₀ * (q : ℝ)) + ((h * d₀ : ℕ) : ℝ)) := by
                        have h1 : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hsum_nat
                        have h2 := h1.trans hshift
                        simpa [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ ((h * d₀ : ℕ) : ℝ) by positivity)] using h2
                      have hmono : (q.divisors.card : ℝ) * (3 * (η₀ * (q : ℝ)) + ((h * d₀ : ℕ) : ℝ)) ≤
                          (q.divisors.card : ℝ) * (3 * η₀ * (q : ℝ) + (M : ℝ) * D) := by
                        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith [hhd_le]
                      exact hsr.trans hmono
                    · simp only [S_d, hd₀D, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
                _ = (q.divisors.card : ℝ) ^ 2 * (3 * η₀ * (q : ℝ) + (M : ℝ) * D) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ K_big := by
                    have htau_pow : (q.divisors.card : ℝ) ^ 2 ≤ (q.divisors.card : ℝ) ^ 3 := by
                      nlinarith [sq_nonneg (q.divisors.card : ℝ)]
                    have hpos1 : 0 ≤ 3 * η₀ * (q : ℝ) + (M : ℝ) * D := by positivity
                    have hpos2 : 0 ≤ (M : ℝ) * (2 * η₀ * (q : ℝ) + 1) := by positivity
                    have hstep : (q.divisors.card : ℝ) ^ 2 * (3 * η₀ * (q : ℝ) + (M : ℝ) * D) ≤
                        4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
                          (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) := by
                      have h1 : (q.divisors.card : ℝ) ^ 2 ≤
                          4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 := by
                        nlinarith
                      have hMD_nn : 0 ≤ (M : ℝ) * D := by positivity
                      exact mul_le_mul h1 (by linarith [hMD_nn]) hpos1 (by positivity)
                    linarith [hstep, hpos2]
          · -- **Case 2C-i**: `t = (t₀.j, t₀.i, t₀.σ)` → `w * r₀ = -signZMod t₀.σ * h * d₀`!
            let Q2Ci (r₀ : (ZMod q)ˣ) : Prop :=
              ∃ d₀ ∈ q.divisors, (d₀ : ℝ) ≤ D ∧
                ∃ w : ℤ, |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - 0 ≠ 0 ∧
                  (w : ZMod q) * (r₀ : ZMod q) = -signZMod t₀.σ * ((h * d₀ : ℕ) : ZMod q)
            apply hratio_bound Q2Ci
            · intro s hoff hG1 hdist
              set r₀ := s t₀.i * (s t₀.j)⁻¹
              set d₀ := ratioGcd q r₀ t₀.σ
              have hd₀_dvd : d₀ ∣ q := Nat.gcd_dvd_right _ _
              have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_dvd_of_pos hd₀_dvd (by omega)
              have hd₀_le : (d₀ : ℝ) ≤ D := hG1 t₀
              have hcrt := (lem_4_1_crt_lift_proved q hq r₀ t₀.σ (hr_ne_pm1 s hoff)).1
              have hrinv_eq : s t.i * (s t.j)⁻¹ = r₀⁻¹ := by
                simp only [hi, hj, r₀, mul_inv_rev, inv_inv]
              have hdist' : distToInt ((h : ℝ) *
                  ((((crtMultiplier q r₀ t₀.σ : ZMod q) *
                    (((r₀⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ)).val : ℕ) : ℝ) / (q : ℝ)) < η₀ := by
                simpa [angleOf, hrinv_eq, hσ, r₀, mul_div_assoc] using hdist
              obtain ⟨w, hw_lt, hw_eq⟩ := exists_small_int_of_distToInt (by omega) _ hdist'
              have hlin : (w : ZMod q) * (r₀ : ZMod q) = -signZMod t₀.σ * ((h * d₀ : ℕ) : ZMod q) := by
                have hr_inv : ((r₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (r₀ : ZMod q) = 1 := by
                  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
                have hsg2 : (signZMod t₀.σ : ZMod q) * (signZMod t₀.σ : ZMod q) = 1 := by
                  cases t₀.σ <;> simp [signZMod]
                rw [hw_eq]
                calc (h : ZMod q) * ((crtMultiplier q r₀ t₀.σ : ZMod q) *
                        (((r₀⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ)) * (r₀ : ZMod q)
                    = (h : ZMod q) * (crtMultiplier q r₀ t₀.σ : ZMod q) *
                        ((((r₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (r₀ : ZMod q)) - signZMod t₀.σ * (r₀ : ZMod q)) := by ring
                  _ = (h : ZMod q) * (crtMultiplier q r₀ t₀.σ : ZMod q) *
                        (1 - signZMod t₀.σ * (r₀ : ZMod q)) := by rw [hr_inv]
                  _ = -signZMod t₀.σ * ((h : ZMod q) *
                        ((crtMultiplier q r₀ t₀.σ : ZMod q) * ((r₀ : ZMod q) - signZMod t₀.σ))) := by
                        calc (h : ZMod q) * (crtMultiplier q r₀ t₀.σ : ZMod q) *
                              (1 - signZMod t₀.σ * (r₀ : ZMod q))
                            = (h : ZMod q) * (crtMultiplier q r₀ t₀.σ : ZMod q) *
                                (signZMod t₀.σ * signZMod t₀.σ - signZMod t₀.σ * (r₀ : ZMod q)) := by rw [hsg2]
                          _ = _ := by ring
                  _ = -signZMod t₀.σ * ((h * d₀ : ℕ) : ZMod q) := by rw [hcrt, Nat.cast_mul]
              have hw_ne0 : w - 0 ≠ 0 := by
                intro h0
                have hw0 : w = 0 := by omega
                rw [hw0, Int.cast_zero, zero_mul] at hlin
                have hsg2 : (signZMod t₀.σ : ZMod q) * (signZMod t₀.σ : ZMod q) = 1 := by
                  cases t₀.σ <;> simp [signZMod]
                have hhd0 : ((h * d₀ : ℕ) : ZMod q) = 0 := by
                  have hmul := congrArg (-signZMod t₀.σ * ·) hlin
                  simp only [mul_zero, neg_mul, mul_neg, neg_neg, ← mul_assoc, hsg2, one_mul] at hmul
                  exact hmul.symm
                have hqdvd : q ∣ h * d₀ := (ZMod.natCast_eq_zero_iff _ q).mp hhd0
                have hle_q : q ≤ h * d₀ := Nat.le_of_dvd (by positivity) hqdvd
                have hle_r : (q : ℝ) ≤ (h : ℝ) * (d₀ : ℝ) := by exact_mod_cast hle_q
                have hhM_r : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhM_le
                nlinarith
              exact ⟨d₀, Nat.mem_divisors.mpr ⟨hd₀_dvd, by omega⟩, hd₀_le, w, hw_lt, hw_ne0, hlin⟩
            · set Bw : ℕ := Nat.floor (η₀ * (q : ℝ)) + 1
              let S_d (d₀ : ℕ) : Finset (ZMod q)ˣ :=
                if (d₀ : ℝ) ≤ D then
                  ((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                    |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - 0 ≠ 0).biUnion fun w =>
                    Finset.univ.filter fun r₀ : (ZMod q)ˣ =>
                      (w : ZMod q) * (r₀ : ZMod q) = -signZMod t₀.σ * ((h * d₀ : ℕ) : ZMod q)
                else ∅
              have hsub_d : ((Finset.univ : Finset (ZMod q)ˣ).filter Q2Ci) ⊆ q.divisors.biUnion S_d := by
                intro r₀ hr₀
                obtain ⟨d₀, hd₀, hd₀D, w, hw_lt, hw_ne, hlin⟩ := (Finset.mem_filter.mp hr₀).2
                simp only [Finset.mem_biUnion, S_d]
                refine ⟨d₀, hd₀, ?_⟩
                simp only [hd₀D, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
                           Finset.mem_univ, true_and]
                have hfl := Nat.lt_floor_add_one (η₀ * (q : ℝ))
                have h1 : (w : ℝ) < (Bw : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).2]
                have h2 : -(Bw : ℝ) < (w : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).1]
                exact ⟨w, ⟨⟨le_of_lt (by exact_mod_cast h2), le_of_lt (by exact_mod_cast h1)⟩,
                           hw_lt, hw_ne⟩, hlin⟩
              have hbi_r : (((Finset.univ : Finset (ZMod q)ˣ).filter Q2Ci).card : ℝ) ≤
                  ∑ d₀ ∈ q.divisors, ((S_d d₀).card : ℝ) := by
                have hnat : ((Finset.univ : Finset (ZMod q)ˣ).filter Q2Ci).card ≤
                    ∑ d₀ ∈ q.divisors, (S_d d₀).card :=
                  (Finset.card_le_card hsub_d).trans Finset.card_biUnion_le
                exact_mod_cast hnat
              apply hbi_r.trans
              calc ∑ d₀ ∈ q.divisors, ((S_d d₀).card : ℝ)
                  ≤ ∑ _d₀ ∈ q.divisors, (q.divisors.card : ℝ) * (3 * η₀ * (q : ℝ)) := by
                    apply Finset.sum_le_sum
                    intro d₀ _
                    by_cases hd₀D : (d₀ : ℝ) ≤ D
                    · simp only [S_d, hd₀D, ↓reduceIte]
                      have hsum_nat :
                          (((Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                              |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - 0 ≠ 0).biUnion fun w =>
                            Finset.univ.filter fun r₀ : (ZMod q)ˣ =>
                              (w : ZMod q) * (r₀ : ZMod q) =
                                -signZMod t₀.σ * ((h * d₀ : ℕ) : ZMod q)).card ≤
                          ∑ w ∈ (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                              |(w : ℝ)| < η₀ * (q : ℝ) ∧ w - 0 ≠ 0,
                            Nat.gcd (w - 0).natAbs q := by
                        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
                        simpa using card_linear_zmod_units_le (by omega) w _
                      have hshift := card_linear_int_shift_le (q := q) (by omega) (η₀ * (q : ℝ))
                        (by positivity) 0 (by simp; nlinarith)
                      have h1 := (Nat.cast_le (α := ℝ)).mpr hsum_nat
                      have h2 := h1.trans hshift
                      simp only [Int.cast_zero, abs_zero, add_zero] at h2
                      linarith [h2]
                    · simp only [S_d, hd₀D, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
                _ = (q.divisors.card : ℝ) ^ 2 * (3 * η₀ * (q : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ K_big := by
                    have htau_pow : (q.divisors.card : ℝ) ^ 2 ≤ (q.divisors.card : ℝ) ^ 3 := by
                      nlinarith [sq_nonneg (q.divisors.card : ℝ)]
                    have h1 : (q.divisors.card : ℝ) ^ 2 ≤
                        4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 := by
                      nlinarith
                    have hMD_nn : 0 ≤ 4 * (M : ℝ) * D := by positivity
                    have h2 := mul_le_mul h1 (by linarith [hMD_nn] : 3 * η₀ * (q : ℝ) ≤ 3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D)
                      (by positivity) (by positivity)
                    have h3 : 0 ≤ (M : ℝ) * (2 * η₀ * (q : ℝ) + 1) := by positivity
                    linarith [h2, h3]
          · -- **Case 2C-ii**: `t = (t₀.j, t₀.i, !t₀.σ)` → **Lemma 6.2 (`lem_6_2_mod16_quadratic_proved`)**!
            -- Define sign-normalized `r' = if t₀.σ then r₀ else -r₀`.
            let Q2Cii (r₀ : (ZMod q)ˣ) : Prop :=
              let r' := if t₀.σ then r₀ else -r₀
              ∃ d₀ ∈ q.divisors, (d₀ : ℝ) ≤ D ∧ ratioGcd q r' true = d₀ ∧
                distToInt ((h : ℝ) *
                  ((((crtMultiplier q r' true : ZMod q) *
                    (((r'⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀
            apply hratio_bound Q2Cii
            · intro s hoff hG1 hdist
              set r₀ := s t₀.i * (s t₀.j)⁻¹
              set r' := if t₀.σ then r₀ else -r₀
              set d₀ := ratioGcd q r' true
              have hd₀_eq : d₀ = pairGcd q s t₀ := by
                simp only [d₀, pairGcd, r', r₀]
                cases hσ0 : t₀.σ
                · simp only [Bool.false_eq_true, ↓reduceIte, ratioGcd, signZMod]
                  have hneg : ((-r₀ : (ZMod q)ˣ) : ZMod q) - 1 = -((r₀ : ZMod q) - (-1)) := by
                    simp only [Units.val_neg]; ring
                  rw [hneg]
                  set z := (r₀ : ZMod q) - (-1)
                  by_cases hz0 : z = 0
                  · simp [hz0]
                  · have hval : (-z).val = q - z.val := by
                      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h => absurd h hz0)]
                    rw [hval]
                    have hlt : z.val < q := ZMod.val_lt z
                    have hq_eq : q = z.val + (q - z.val) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
                    calc Nat.gcd (q - z.val) q = Nat.gcd (q - z.val) (z.val + (q - z.val)) := by rw [← hq_eq]
                      _ = Nat.gcd (q - z.val) z.val := Nat.gcd_add_self_right _ _
                      _ = Nat.gcd z.val (q - z.val) := Nat.gcd_comm _ _
                      _ = Nat.gcd z.val ((q - z.val) + z.val) := (Nat.gcd_add_self_right _ _).symm
                      _ = Nat.gcd z.val q := by rw [add_comm, ← hq_eq]
                · simp
              have hd₀_dvd : d₀ ∣ q := Nat.gcd_dvd_right _ _
              have hd₀_le : (d₀ : ℝ) ≤ D := hd₀_eq ▸ hG1 t₀
              refine ⟨d₀, Nat.mem_divisors.mpr ⟨hd₀_dvd, by omega⟩, hd₀_le, rfl, ?_⟩
              have hrinv_eq : s t.i * (s t.j)⁻¹ = r₀⁻¹ := by
                simp only [hi, hj, r₀, mul_inv_rev, inv_inv]
              cases hσ0 : t₀.σ
              · -- `t₀.σ = false`, `t.σ = true`: `r' = -r₀`, `m(r₀, false) = -m(-r₀, true)`!
                have hcrt_sym := (lem_4_1_crt_lift_proved q hq (-r₀) true (by
                  have hne1 := hr_ne_pm1 s hoff
                  rw [hσ0] at hne1
                  simp only [signZMod, Bool.false_eq_true, ↓reduceIte, Units.val_neg] at hne1 ⊢
                  intro h; apply hne1; linear_combination -h)).2
                have hm_eq : crtMultiplier q r₀ false = -crtMultiplier q (-r₀) true := by
                  simp only [crtMultiplier, Bool.false_eq_true, ↓reduceIte]
                have hprod_eq :
                    (crtMultiplier q r₀ false : ZMod q) * (((r₀⁻¹ : (ZMod q)ˣ) : ZMod q) - 1) =
                    (crtMultiplier q (-r₀) true : ZMod q) * ((((-r₀)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1) := by
                  rw [hm_eq]
                  simp only [Units.val_neg, inv_neg]
                  ring
                have hdist' : distToInt ((h : ℝ) *
                    ((((crtMultiplier q r₀ false : ZMod q) *
                      (((r₀⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℕ) : ℝ) / (q : ℝ)) < η₀ := by
                  simpa [angleOf, hrinv_eq, hσ, hσ0, signZMod, r₀, mul_div_assoc] using hdist
                rw [hprod_eq] at hdist'
                simpa [r', hσ0] using hdist'
              · -- `t₀.σ = true`, `t.σ = false`: `r' = r₀`!
                simpa [angleOf, hrinv_eq, hσ, hσ0, signZMod, sub_neg_eq_add, r', r₀, mul_div_assoc]
                  using hdist
            · exact bad_G2_Q2Cii_card hq hh1 hhM_le D η₀ hD_pos hMDq hη₀_pos hη4 t₀.σ
  -- Sum over all `(t₀, t, h)` (`≤ (2 n^2)^2 * M = 4 n^4 M` triples)!
  have hcard_trip : (Finset.univ : Finset (IndexTriple n)).card ≤ 2 * n ^ 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, indexTriple_card_eq n]
    have hle : n - 1 ≤ n := Nat.sub_le n 1
    calc 2 * n * (n - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ hle
      _ = 2 * n ^ 2 := by ring
  have hbi : (((Finset.univ : Finset (Omega n q)).filter fun s =>
        OffDiagonal s ∧ CondG1 q α s ∧ ¬ CondG2 q α κ s).card : ℝ) ≤
      ∑ p ∈ ((Finset.univ : Finset (IndexTriple n)) ×ˢ Finset.univ) ×ˢ Finset.Ico 1 M,
        ((BadTri p).card : ℝ) := by
    have hnat : ((Finset.univ : Finset (Omega n q)).filter fun s =>
          OffDiagonal s ∧ CondG1 q α s ∧ ¬ CondG2 q α κ s).card ≤
        ∑ p ∈ ((Finset.univ : Finset (IndexTriple n)) ×ˢ Finset.univ) ×ˢ Finset.Ico 1 M,
          (BadTri p).card :=
      calc (Finset.univ.filter fun s => OffDiagonal s ∧ CondG1 q α s ∧ ¬ CondG2 q α κ s).card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
    exact_mod_cast hnat
  calc _ ≤ ∑ _p ∈ ((Finset.univ : Finset (IndexTriple n)) ×ˢ Finset.univ) ×ˢ Finset.Ico 1 M,
            K_big * (Nat.totient q : ℝ) ^ (n - 1) := hbi.trans (Finset.sum_le_sum hper)
    _ = (((Finset.univ : Finset (IndexTriple n)).card : ℝ) ^ 2 * ((M - 1 : ℕ) : ℝ)) *
          (K_big * (Nat.totient q : ℝ) ^ (n - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_product,
            Nat.card_Ico]
        push_cast; ring
    _ ≤ (4 * (n : ℝ) ^ 4 * (M : ℝ)) * (K_big * (Nat.totient q : ℝ) ^ (n - 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have ht_r : ((Finset.univ : Finset (IndexTriple n)).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
          exact_mod_cast hcard_trip
        have hsq : ((Finset.univ : Finset (IndexTriple n)).card : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 4 := by
          nlinarith
        have hm1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        exact mul_le_mul hsq hm1 (by positivity) (by positivity)
    _ = 4 * (n : ℝ) ^ 4 * (M : ℝ) * K_big * (Nat.totient q : ℝ) ^ (n - 1) := by ring

/-! ### Part 4: Bad-Set Bound for `(G3a)` (Cases 4a, 4b, 4c via `quad_roots_zmod_general_bound`) -/

/-- A monic quadratic `A^2 + b * A + c = 0` over `ℤ` has at most 2 roots. -/
private lemma int_monic_quad_roots_le_two (b c : ℤ) (S : Finset ℤ) :
    (S.filter fun A : ℤ => A ^ 2 + b * A + c = 0).card ≤ 2 := by
  by_cases hne : (S.filter fun A : ℤ => A ^ 2 + b * A + c = 0).Nonempty
  · obtain ⟨A₀, hA₀⟩ := hne
    have h0 : A₀ ^ 2 + b * A₀ + c = 0 := (Finset.mem_filter.mp hA₀).2
    have hsub : (S.filter fun A : ℤ => A ^ 2 + b * A + c = 0) ⊆ {A₀, -A₀ - b} := by
      intro A hA
      have hAeq : A ^ 2 + b * A + c = 0 := (Finset.mem_filter.mp hA).2
      have hfac : (A - A₀) * (A + A₀ + b) = 0 := by linear_combination hAeq - h0
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

private lemma bad_G3a_case4c_quad_one (q : ℕ) (hq : 3 ≤ q) [NeZero q]
    (D U : ℝ) (hD_pos : 0 < D) (hDU : D ≤ U) (σ₁ σ₂ : Bool)
    (d₁ d₂ : ℕ) (hd₂ : d₂ ∈ q.divisors)
    (hd₁D : (d₁ : ℝ) ≤ D) (hd₂D : (d₂ : ℝ) ≤ D)
    (u₁ u₂ : ℤ) (hu₁_nz : 1 ≤ |u₁|) (hu₁_le : (|u₁| : ℝ) ≤ U) (hu₂_le : (|u₂| : ℝ) ≤ U)
    (C₃ : ℤ) (hC₃ : C₃ ∈ ({0, 2 * (d₁ : ℤ) * (d₂ : ℤ), -(2 * (d₁ : ℤ) * (d₂ : ℤ))} : Finset ℤ)) :
    let c₂ : ℤ := (d₁ : ℤ) * u₂ * signInt σ₂ - (d₂ : ℤ) * u₁ * signInt σ₁ - C₃
    let Δ : ℤ := c₂ ^ 2 + 4 * ((d₂ : ℤ) * u₁) * ((d₁ : ℤ) * u₂)
    (((Finset.univ : Finset (ZMod q)ˣ).filter fun r₁ : (ZMod q)ˣ =>
        (((d₂ : ℤ) * u₁ : ℤ) : ZMod q) * (r₁ : ZMod q) ^ 2 +
        (c₂ : ZMod q) * (r₁ : ZMod q) +
        ((-(d₁ : ℤ) * u₂ : ℤ) : ZMod q) = 0).card : ℝ) ≤
      if Δ = 0 then
        4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ))
      else
        20 * (2 : ℝ) ^ q.primeFactors.card * (D * U) := by
  classical
  intro c₂ Δ
  have hU_pos : 0 < U := lt_of_lt_of_le hD_pos hDU
  have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
  set c₁ : ℤ := (d₂ : ℤ) * u₁
  set c₃ : ℤ := -(d₁ : ℤ) * u₂
  have hc₁_ne0 : c₁ ≠ 0 := by
    have hu1_nz' : u₁ ≠ 0 := by intro h0; rw [h0] at hu₁_nz; norm_num at hu₁_nz
    exact mul_ne_zero (by positivity) hu1_nz'
  have hc₁_le : |(c₁ : ℝ)| ≤ D * U := by
    simp only [c₁, Int.cast_mul, Int.cast_natCast, abs_mul,
               abs_of_nonneg (show (0 : ℝ) ≤ (d₂ : ℝ) by positivity)]
    exact mul_le_mul hd₂D (by simpa [Int.cast_abs] using hu₁_le) (abs_nonneg _) (le_of_lt hD_pos)
  have hc₃_le : |(c₃ : ℝ)| ≤ D * U := by
    simp only [c₃, Int.cast_mul, Int.cast_neg, Int.cast_natCast, abs_mul, abs_neg,
               abs_of_nonneg (show (0 : ℝ) ≤ (d₁ : ℝ) by positivity)]
    exact mul_le_mul hd₁D (by simpa [Int.cast_abs] using hu₂_le) (abs_nonneg _) (le_of_lt hD_pos)
  set g := Nat.gcd (Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs) q
  have hg_q : g ∣ q := Nat.gcd_dvd_right _ _
  have hg_c1 : g ∣ c₁.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hg_c2 : g ∣ c₂.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hg_c3 : g ∣ c₃.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_le_DU : (g : ℝ) ≤ D * U := by
    have hle : g ≤ c₁.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc₁_ne0) hg_c1
    have h1 : (g : ℝ) ≤ (c₁.natAbs : ℝ) := by exact_mod_cast hle
    have h2 : (c₁.natAbs : ℝ) = |(c₁ : ℝ)| := by simp [Int.cast_abs]
    linarith
  set q' := q / g
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_q) hg_pos
  have : NeZero q' := ⟨by omega⟩
  set c₁' := c₁ / (g : ℤ)
  set c₂' := c₂ / (g : ℤ)
  set c₃' := c₃ / (g : ℤ)
  have hc₁_mul : (g : ℤ) * c₁' = c₁ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_c1)
  have hc₂_mul : (g : ℤ) * c₂' = c₂ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_c2)
  have hc₃_mul : (g : ℤ) * c₃' = c₃ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_c3)
  have hcop' : Nat.gcd (Nat.gcd (Nat.gcd c₁'.natAbs c₂'.natAbs) c₃'.natAbs) q' = 1 := by
    have hnat_div : ∀ (x : ℤ), g ∣ x.natAbs → (x / (g : ℤ)).natAbs = x.natAbs / g := by
      intro x hx
      have hm := congrArg Int.natAbs (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hx))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hm
      rw [← hm, Nat.mul_div_cancel_left _ hg_pos]
    rw [hnat_div c₁ hg_c1, hnat_div c₂ hg_c2, hnat_div c₃ hg_c3]
    have hgcd_div : ∀ a b : ℕ, g ∣ a → g ∣ b → Nat.gcd (a / g) (b / g) = Nat.gcd a b / g := by
      intro a b ha hb
      have hm : g * Nat.gcd (a / g) (b / g) = Nat.gcd a b := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
      rw [← hm, Nat.mul_div_cancel_left _ hg_pos]
    rw [hgcd_div _ _ hg_c1 hg_c2, hgcd_div _ _ (Nat.dvd_gcd hg_c1 hg_c2) hg_c3]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  obtain ⟨h_sq, hsq_q', hsq_Δ', hcard_q'⟩ :=
    quad_roots_zmod_general_bound q' hq'_pos c₁' c₂' c₃' hcop'
  have hcard_units :
      ((Finset.univ : Finset (ZMod q)ˣ).filter fun r₁ : (ZMod q)ˣ =>
        (c₁ : ZMod q) * (r₁ : ZMod q) ^ 2 + (c₂ : ZMod q) * (r₁ : ZMod q) + (c₃ : ZMod q) = 0).card ≤
      g * (4 * 2 ^ q.primeFactors.card * h_sq) := by
    let Pq' : ZMod q' → Prop := fun x =>
      (c₁' : ZMod q') * x ^ 2 + (c₂' : ZMod q') * x + (c₃' : ZMod q') = 0
    have hval_le :
        ((Finset.univ : Finset (ZMod q)ˣ).filter fun r₁ : (ZMod q)ˣ =>
          (c₁ : ZMod q) * (r₁ : ZMod q) ^ 2 + (c₂ : ZMod q) * (r₁ : ZMod q) + (c₃ : ZMod q) = 0).card ≤
        ((Finset.univ : Finset (ZMod q)).filter fun r₁ : ZMod q =>
          Pq' (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') r₁)).card := by
      let f : {r₁ : (ZMod q)ˣ // (c₁ : ZMod q) * (r₁ : ZMod q) ^ 2 + (c₂ : ZMod q) * (r₁ : ZMod q) + (c₃ : ZMod q) = 0} →
          {r₁ : ZMod q // Pq' (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') r₁)} :=
        fun ⟨r₁, hr₁⟩ => ⟨(r₁ : ZMod q), by
          have hqdvd : (q : ℤ) ∣ c₁ * ((r₁ : ZMod q).val : ℤ) ^ 2 + c₂ * ((r₁ : ZMod q).val : ℤ) + c₃ := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact hr₁
          have hq'dvd : (q' : ℤ) ∣ c₁' * ((r₁ : ZMod q).val : ℤ) ^ 2 + c₂' * ((r₁ : ZMod q).val : ℤ) + c₃' := by
            have hqmul : (q : ℤ) = (g : ℤ) * (q' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg_q).symm
            have hfac : c₁ * ((r₁ : ZMod q).val : ℤ) ^ 2 + c₂ * ((r₁ : ZMod q).val : ℤ) + c₃ =
                (g : ℤ) * (c₁' * ((r₁ : ZMod q).val : ℤ) ^ 2 + c₂' * ((r₁ : ZMod q).val : ℤ) + c₃') := by
              rw [← hc₁_mul, ← hc₂_mul, ← hc₃_mul]; ring
            rw [hqmul, hfac] at hqdvd
            exact (mul_dvd_mul_iff_left (by positivity : (g : ℤ) ≠ 0)).mp hqdvd
          have h0 : ((c₁' * ((r₁ : ZMod q).val : ℤ) ^ 2 + c₂' * ((r₁ : ZMod q).val : ℤ) + c₃' : ℤ) : ZMod q') = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq'dvd
          have hcast : ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (r₁ : ZMod q) =
              (((r₁ : ZMod q).val : ℕ) : ZMod q') := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (r₁ : ZMod q)]; rw [map_natCast]
          simp only [Pq', hcast]; simpa using h0⟩
      have hfinj : Function.Injective f := fun ⟨r₁, _⟩ ⟨r₂, _⟩ h =>
        Subtype.ext (Units.ext (congrArg Subtype.val h))
      have := Fintype.card_le_of_injective f hfinj
      rwa [Fintype.card_subtype, Fintype.card_subtype] at this
    have hlift := zmod_lift_card_le (by omega : 1 ≤ q) (Nat.div_dvd_of_dvd hg_q) Pq'
    have hdiv_eq : q / q' = g := by
      have := Nat.mul_div_cancel' hg_q; rw [← this, Nat.mul_div_cancel _ hq'_pos]
    rw [hdiv_eq] at hlift
    have hpf : q'.primeFactors.card ≤ q.primeFactors.card :=
      Finset.card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg_q) (by omega))
    calc _ ≤ g * _ := hval_le.trans hlift
      _ ≤ g * (4 * 2 ^ q'.primeFactors.card * h_sq) := Nat.mul_le_mul_left g hcard_q'
      _ ≤ g * (4 * 2 ^ q.primeFactors.card * h_sq) :=
          Nat.mul_le_mul_left g (Nat.mul_le_mul_right h_sq
            (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hpf)))
  have hcard_r :
      (((Finset.univ : Finset (ZMod q)ˣ).filter fun r₁ : (ZMod q)ˣ =>
        (c₁ : ZMod q) * (r₁ : ZMod q) ^ 2 + (c₂ : ZMod q) * (r₁ : ZMod q) + (c₃ : ZMod q) = 0).card : ℝ) ≤
      4 * (2 : ℝ) ^ q.primeFactors.card * ((g : ℝ) * (h_sq : ℝ)) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hcard_units
    push_cast at h1; linarith
  by_cases hΔ0 : Δ = 0
  · simp only [hΔ0, ↓reduceIte]
    have hgh_sq : ((g : ℝ) * (h_sq : ℝ)) ^ 2 ≤ D * U * (q : ℝ) := by
      have hle_q' : h_sq ^ 2 ≤ q' := Nat.le_of_dvd hq'_pos hsq_q'
      have hle_q : g * h_sq ^ 2 ≤ q := by
        calc g * h_sq ^ 2 ≤ g * q' := Nat.mul_le_mul_left g hle_q'
          _ = q := Nat.mul_div_cancel' hg_q
      have hle_qr : (g : ℝ) * (h_sq : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hle_q
      calc ((g : ℝ) * (h_sq : ℝ)) ^ 2 = (g : ℝ) * ((g : ℝ) * (h_sq : ℝ) ^ 2) := by ring
        _ ≤ (D * U) * (q : ℝ) := mul_le_mul hg_le_DU hle_qr (by positivity) (by positivity)
        _ = D * U * (q : ℝ) := by ring
    have hgh_le : (g : ℝ) * (h_sq : ℝ) ≤ Real.sqrt (D * U * (q : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (g : ℝ) * (h_sq : ℝ))]
      exact Real.sqrt_le_sqrt hgh_sq
    exact hcard_r.trans (mul_le_mul_of_nonneg_left hgh_le (by positivity))
  · simp only [hΔ0, ↓reduceIte]
    have hΔ_rel : (g : ℤ) ^ 2 * (c₂' ^ 2 - 4 * c₁' * c₃') = Δ := by
      have : (g : ℤ) ^ 2 * (c₂' ^ 2 - 4 * c₁' * c₃') = c₂ ^ 2 - 4 * c₁ * c₃ := by
        rw [← hc₁_mul, ← hc₂_mul, ← hc₃_mul]; ring
      rw [this]; simp only [Δ, c₁, c₂, c₃]; ring
    have hgh_dvd : (((g * h_sq) ^ 2 : ℕ) : ℤ) ∣ Δ := by
      rw [mul_pow, Nat.cast_mul, ← hΔ_rel]
      exact mul_dvd_mul_left ((g : ℤ) ^ 2) (by simpa using hsq_Δ')
    have hgh_le_abs : ((g : ℝ) * (h_sq : ℝ)) ^ 2 ≤ |(Δ : ℝ)| := by
      have hnat : (g * h_sq) ^ 2 ∣ Δ.natAbs := Int.natCast_dvd.mp hgh_dvd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ0) hnat
      have h1 : (((g * h_sq) ^ 2 : ℕ) : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast hle
      have h2 : (Δ.natAbs : ℝ) = |(Δ : ℝ)| := by simp [Int.cast_abs]
      push_cast at h1; linarith
    have hC3_le : |(C₃ : ℝ)| ≤ 2 * D * D := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC₃
      rcases hC₃ with rfl | rfl | rfl
      · simp; positivity
      · push_cast; rw [abs_of_nonneg (by positivity)]; nlinarith
      · push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith
    have hc₂_le : |(c₂ : ℝ)| ≤ 4 * D * U := by
      have hsg1 : |(signInt σ₁ : ℝ)| = 1 := by cases σ₁ <;> simp [signInt]
      have hsg2 : |(signInt σ₂ : ℝ)| = 1 := by cases σ₂ <;> simp [signInt]
      have h1 : |(c₂ : ℝ)| ≤ |(c₃ : ℝ)| + |(c₁ : ℝ)| + |(C₃ : ℝ)| := by
        simp only [c₂, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        have ha := abs_sub ((d₁ : ℝ) * (u₂ : ℝ) * (signInt σ₂ : ℝ) -
          (d₂ : ℝ) * (u₁ : ℝ) * (signInt σ₁ : ℝ)) (C₃ : ℝ)
        have hb := abs_sub ((d₁ : ℝ) * (u₂ : ℝ) * (signInt σ₂ : ℝ))
          ((d₂ : ℝ) * (u₁ : ℝ) * (signInt σ₁ : ℝ))
        have h1' : |((d₁ : ℝ) * (u₂ : ℝ) * (signInt σ₂ : ℝ))| = |(c₃ : ℝ)| := by
          simp only [c₃, Int.cast_mul, Int.cast_neg, Int.cast_natCast, abs_mul, abs_neg, hsg2, mul_one]
        have h2' : |((d₂ : ℝ) * (u₁ : ℝ) * (signInt σ₁ : ℝ))| = |(c₁ : ℝ)| := by
          simp only [c₁, Int.cast_mul, Int.cast_natCast, abs_mul, hsg1, mul_one]
        linarith
      nlinarith
    have hΔ_abs_le : |(Δ : ℝ)| ≤ (5 * (D * U)) ^ 2 := by
      have hΔ_r : (Δ : ℝ) = (c₂ : ℝ) ^ 2 - 4 * (c₁ : ℝ) * (c₃ : ℝ) := by
        simp only [Δ, c₁, c₂, c₃]; push_cast; ring
      rw [hΔ_r]
      have h1 := abs_sub ((c₂ : ℝ) ^ 2) (4 * (c₁ : ℝ) * (c₃ : ℝ))
      have h2 : |(c₂ : ℝ) ^ 2| ≤ (4 * D * U) ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc₂_le 2
      have h3 : |4 * (c₁ : ℝ) * (c₃ : ℝ)| ≤ 4 * (D * U) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have := mul_le_mul hc₁_le hc₃_le (abs_nonneg _) (by positivity)
        nlinarith
      nlinarith
    have hgh_le5 : (g : ℝ) * (h_sq : ℝ) ≤ 5 * (D * U) := by
      nlinarith [show (0 : ℝ) ≤ (g : ℝ) * (h_sq : ℝ) by positivity, show (0 : ℝ) ≤ 5 * (D * U) by positivity]
    calc _ ≤ 4 * (2 : ℝ) ^ q.primeFactors.card * (5 * (D * U)) :=
          hcard_r.trans (mul_le_mul_of_nonneg_left hgh_le5 (by positivity))
      _ = 20 * (2 : ℝ) ^ q.primeFactors.card * (D * U) := by ring

private lemma bad_G3a_case4c_Q_card (q : ℕ) (hq : 3 ≤ q) [NeZero q]
    (D U : ℝ) (hD_pos : 0 < D) (hDU : D ≤ U) (σ₁ σ₂ : Bool)
    (Uset : Finset ℤ) (hUset_card : (Uset.card : ℝ) ≤ 2 * U)
    (hUset_mem : ∀ u ∈ Uset, 1 ≤ |u| ∧ (|u| : ℝ) ≤ U) :
    let C3set (d₁ d₂ : ℕ) : Finset ℤ := {0, 2 * (d₁ : ℤ) * (d₂ : ℤ), -(2 * (d₁ : ℤ) * (d₂ : ℤ))}
    let c₂_fn (d₁ d₂ : ℕ) (u₁ u₂ C₃ : ℤ) : ℤ :=
      (d₁ : ℤ) * u₂ * signInt σ₂ - (d₂ : ℤ) * u₁ * signInt σ₁ - C₃
    let Q4c (r₁ : (ZMod q)ˣ) : Prop :=
      ∃ d₁ ∈ q.divisors, ∃ d₂ ∈ q.divisors, (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧
      ∃ u₁ ∈ Uset, ∃ u₂ ∈ Uset, ∃ C₃ ∈ C3set d₁ d₂,
        (((d₂ : ℤ) * u₁ : ℤ) : ZMod q) * (r₁ : ZMod q) ^ 2 +
        ((c₂_fn d₁ d₂ u₁ u₂ C₃ : ℤ) : ZMod q) * (r₁ : ZMod q) +
        ((-(d₁ : ℤ) * u₂ : ℤ) : ZMod q) = 0
    (((Finset.univ : Finset (ZMod q)ˣ).filter Q4c).card : ℝ) ≤
      (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
        (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) := by
  classical
  intro C3set c₂_fn Q4c
  have hU_pos : 0 < U := lt_of_lt_of_le hD_pos hDU
  have hC3_card : ∀ d₁ d₂ : ℕ, (C3set d₁ d₂).card ≤ 3 := fun d₁ d₂ => by
    calc (C3set d₁ d₂).card ≤ ({2 * (d₁ : ℤ) * (d₂ : ℤ), -(2 * (d₁ : ℤ) * (d₂ : ℤ))} : Finset ℤ).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      _ = 3 := rfl
  let Δ_fn (d₁ d₂ : ℕ) (u₁ u₂ C₃ : ℤ) : ℤ :=
    (c₂_fn d₁ d₂ u₁ u₂ C₃) ^ 2 + 4 * ((d₂ : ℤ) * u₁) * ((d₁ : ℤ) * u₂)
  let P_d := q.divisors ×ˢ q.divisors
  let R (d₁ d₂ : ℕ) (C₃ u₁ u₂ : ℤ) : Finset (ZMod q)ˣ :=
    Finset.univ.filter fun r₁ : (ZMod q)ˣ =>
      (((d₂ : ℤ) * u₁ : ℤ) : ZMod q) * (r₁ : ZMod q) ^ 2 +
      ((c₂_fn d₁ d₂ u₁ u₂ C₃ : ℤ) : ZMod q) * (r₁ : ZMod q) +
      ((-(d₁ : ℤ) * u₂ : ℤ) : ZMod q) = 0
  let S_dd (p : ℕ × ℕ) : Finset (ZMod q)ˣ :=
    if (p.1 : ℝ) ≤ D ∧ (p.2 : ℝ) ≤ D then
      (C3set p.1 p.2).biUnion fun C₃ =>
        Uset.biUnion fun u₁ =>
          Uset.biUnion fun u₂ => R p.1 p.2 C₃ u₁ u₂
    else ∅
  have hsubQ : ((Finset.univ : Finset (ZMod q)ˣ).filter Q4c) ⊆ P_d.biUnion S_dd := by
    intro r₁ hr₁
    obtain ⟨d₁, hd₁, d₂, hd₂, hd₁D, hd₂D, u₁, hu₁, u₂, hu₂, C₃, hC₃, heq⟩ :=
      (Finset.mem_filter.mp hr₁).2
    simp only [Finset.mem_biUnion, P_d, Finset.mem_product, S_dd]
    refine ⟨(d₁, d₂), ⟨hd₁, hd₂⟩, ?_⟩
    simp only [hd₁D, hd₂D, and_self, ↓reduceIte, Finset.mem_biUnion, R, Finset.mem_filter,
               Finset.mem_univ, true_and]
    exact ⟨C₃, hC₃, u₁, hu₁, u₂, hu₂, heq⟩
  have hbi : (((Finset.univ : Finset (ZMod q)ˣ).filter Q4c).card : ℝ) ≤
      ∑ p ∈ P_d, ((S_dd p).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsubQ).trans Finset.card_biUnion_le
  apply hbi.trans
  calc ∑ p ∈ P_d, ((S_dd p).card : ℝ)
      ≤ ∑ _p ∈ P_d, (2 : ℝ) ^ q.primeFactors.card *
          (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) := by
        apply Finset.sum_le_sum
        rintro ⟨d₁, d₂⟩ hp
        have hd₁ : d₁ ∈ q.divisors := (Finset.mem_product.mp hp).1
        have hd₂ : d₂ ∈ q.divisors := (Finset.mem_product.mp hp).2
        have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors hd₁
        by_cases hD : (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D
        · dsimp only [S_dd]; rw [ite_eq_left_iff.mpr (fun h => absurd hD h)]
          have hnat : ((C3set d₁ d₂).biUnion fun C₃ => Uset.biUnion fun u₁ =>
              Uset.biUnion fun u₂ => R d₁ d₂ C₃ u₁ u₂).card ≤
              ∑ C₃ ∈ C3set d₁ d₂, ∑ u₁ ∈ Uset, ∑ u₂ ∈ Uset, (R d₁ d₂ C₃ u₁ u₂).card := by
            refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun C₃ _ => ?_)
            refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u₁ _ => ?_)
            exact Finset.card_biUnion_le
          have h1 := (Nat.cast_le (α := ℝ)).mpr hnat
          simp only [Nat.cast_sum] at h1
          have hsum3 : (((C3set d₁ d₂).biUnion fun C₃ => Uset.biUnion fun u₁ =>
              Uset.biUnion fun u₂ => R d₁ d₂ C₃ u₁ u₂).card : ℝ) ≤
              ∑ C₃ ∈ C3set d₁ d₂, ∑ u₁ ∈ Uset, ∑ u₂ ∈ Uset,
                (if Δ_fn d₁ d₂ u₁ u₂ C₃ = 0 then
                  4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ))
                else
                  20 * (2 : ℝ) ^ q.primeFactors.card * (D * U)) :=
            h1.trans (Finset.sum_le_sum fun C₃ hC₃ => Finset.sum_le_sum fun u₁ hu₁ =>
              Finset.sum_le_sum fun u₂ hu₂ =>
                bad_G3a_case4c_quad_one q hq D U hD_pos hDU σ₁ σ₂ d₁ d₂ hd₂ hD.1 hD.2
                  u₁ u₂ (hUset_mem u₁ hu₁).1 (hUset_mem u₁ hu₁).2 (hUset_mem u₂ hu₂).2 C₃ hC₃)
          apply hsum3.trans
          have hinner : ∀ C₃ ∈ C3set d₁ d₂, ∀ u₁ ∈ Uset,
              ∑ u₂ ∈ Uset,
                (if Δ_fn d₁ d₂ u₁ u₂ C₃ = 0 then
                  4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ))
                else
                  20 * (2 : ℝ) ^ q.primeFactors.card * (D * U)) ≤
              8 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ)) +
                40 * (2 : ℝ) ^ q.primeFactors.card * (D * U ^ 2) := by
            intro C₃ _ u₁ _
            have hzero_le2 : (Uset.filter fun u₂ => Δ_fn d₁ d₂ u₁ u₂ C₃ = 0).card ≤ 2 := by
              set A₁ : ℤ := (d₂ : ℤ) * u₁
              set b_q : ℤ := 4 * A₁ - 2 * signInt σ₂ * (signInt σ₁ * A₁ + C₃)
              set c_q : ℤ := (signInt σ₁ * A₁ + C₃) ^ 2
              have hmap_inj : Set.InjOn (fun u₂ : ℤ => (d₁ : ℤ) * u₂)
                  (Uset.filter fun u₂ => Δ_fn d₁ d₂ u₁ u₂ C₃ = 0) := by
                intro x _ y _ hxy
                exact mul_left_cancel₀ (by positivity : (d₁ : ℤ) ≠ 0) hxy
              have hmaps : ∀ u₂ ∈ Uset.filter (fun u₂ => Δ_fn d₁ d₂ u₁ u₂ C₃ = 0),
                  (d₁ : ℤ) * u₂ ∈ (Uset.image fun u₂ => (d₁ : ℤ) * u₂).filter
                    (fun A : ℤ => A ^ 2 + b_q * A + c_q = 0) := by
                intro u₂ hu₂
                obtain ⟨hu₂U, hΔ⟩ := Finset.mem_filter.mp hu₂
                simp only [Finset.mem_filter, Finset.mem_image]
                refine ⟨⟨u₂, hu₂U, rfl⟩, ?_⟩
                have hsg2_sq : (signInt σ₂) ^ 2 = 1 := by cases σ₂ <;> simp [signInt]
                have hid : ((d₁ : ℤ) * u₂) ^ 2 + b_q * ((d₁ : ℤ) * u₂) + c_q =
                    Δ_fn d₁ d₂ u₁ u₂ C₃ := by
                  simp only [Δ_fn, c₂_fn, A₁, b_q, c_q]
                  calc ((d₁ : ℤ) * u₂) ^ 2 +
                          (4 * ((d₂ : ℤ) * u₁) - 2 * signInt σ₂ * (signInt σ₁ * ((d₂ : ℤ) * u₁) + C₃)) *
                            ((d₁ : ℤ) * u₂) + (signInt σ₁ * ((d₂ : ℤ) * u₁) + C₃) ^ 2
                      = (signInt σ₂) ^ 2 * ((d₁ : ℤ) * u₂) ^ 2 -
                          2 * signInt σ₂ * ((d₁ : ℤ) * u₂) * ((d₂ : ℤ) * u₁ * signInt σ₁ + C₃) +
                          ((d₂ : ℤ) * u₁ * signInt σ₁ + C₃) ^ 2 +
                          4 * ((d₂ : ℤ) * u₁) * ((d₁ : ℤ) * u₂) := by rw [hsg2_sq]; ring
                    _ = _ := by ring
                rw [hid, hΔ]
              exact (Finset.card_le_card_of_injOn _ hmaps hmap_inj).trans
                (int_monic_quad_roots_le_two b_q c_q _)
            rw [← Finset.sum_filter_add_sum_filter_not Uset (fun u₂ => Δ_fn d₁ d₂ u₁ u₂ C₃ = 0)]
            have h1 : ∑ u₂ ∈ Uset.filter (fun u₂ => Δ_fn d₁ d₂ u₁ u₂ C₃ = 0),
                (if Δ_fn d₁ d₂ u₁ u₂ C₃ = 0 then
                  4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ))
                else 20 * (2 : ℝ) ^ q.primeFactors.card * (D * U)) ≤
                8 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ)) := by
              have heq : ∑ u₂ ∈ Uset.filter (fun u₂ => Δ_fn d₁ d₂ u₁ u₂ C₃ = 0),
                  (if Δ_fn d₁ d₂ u₁ u₂ C₃ = 0 then
                    4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ))
                  else 20 * (2 : ℝ) ^ q.primeFactors.card * (D * U)) =
                  ((Uset.filter fun u₂ => Δ_fn d₁ d₂ u₁ u₂ C₃ = 0).card : ℝ) *
                    (4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ))) := by
                rw [Finset.sum_congr rfl
                      (g := fun _ => 4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ)))
                      (fun u₂ hu₂ => by simp only [(Finset.mem_filter.mp hu₂).2, ↓reduceIte]),
                    Finset.sum_const, nsmul_eq_mul]
              rw [heq]
              have hle2 : ((Uset.filter fun u₂ => Δ_fn d₁ d₂ u₁ u₂ C₃ = 0).card : ℝ) ≤ 2 := by
                exact_mod_cast hzero_le2
              have := mul_le_mul_of_nonneg_right hle2
                (by positivity : 0 ≤ 4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ)))
              linarith
            have h2 : ∑ u₂ ∈ Uset.filter (fun u₂ => ¬ Δ_fn d₁ d₂ u₁ u₂ C₃ = 0),
                (if Δ_fn d₁ d₂ u₁ u₂ C₃ = 0 then
                  4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ))
                else 20 * (2 : ℝ) ^ q.primeFactors.card * (D * U)) ≤
                40 * (2 : ℝ) ^ q.primeFactors.card * (D * U ^ 2) := by
              have heq : ∑ u₂ ∈ Uset.filter (fun u₂ => ¬ Δ_fn d₁ d₂ u₁ u₂ C₃ = 0),
                  (if Δ_fn d₁ d₂ u₁ u₂ C₃ = 0 then
                    4 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ))
                  else 20 * (2 : ℝ) ^ q.primeFactors.card * (D * U)) =
                  ((Uset.filter fun u₂ => ¬ Δ_fn d₁ d₂ u₁ u₂ C₃ = 0).card : ℝ) *
                    (20 * (2 : ℝ) ^ q.primeFactors.card * (D * U)) := by
                rw [Finset.sum_congr rfl
                      (g := fun _ => 20 * (2 : ℝ) ^ q.primeFactors.card * (D * U))
                      (fun u₂ hu₂ => by simp only [(Finset.mem_filter.mp hu₂).2, ↓reduceIte]),
                    Finset.sum_const, nsmul_eq_mul]
              rw [heq]
              have hleU : ((Uset.filter fun u₂ => ¬ Δ_fn d₁ d₂ u₁ u₂ C₃ = 0).card : ℝ) ≤ 2 * U :=
                (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hUset_card
              have := mul_le_mul_of_nonneg_right hleU
                (by positivity : 0 ≤ 20 * (2 : ℝ) ^ q.primeFactors.card * (D * U))
              linarith
            linarith
          calc ∑ C₃ ∈ C3set d₁ d₂, ∑ u₁ ∈ Uset, _
              ≤ ∑ _C₃ ∈ C3set d₁ d₂, ∑ _u₁ ∈ Uset,
                  (8 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ)) +
                   40 * (2 : ℝ) ^ q.primeFactors.card * (D * U ^ 2)) :=
                Finset.sum_le_sum fun C₃ hC₃ => Finset.sum_le_sum fun u₁ hu₁ => hinner C₃ hC₃ u₁ hu₁
            _ = ((C3set d₁ d₂).card : ℝ) * (Uset.card : ℝ) *
                  (8 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ)) +
                   40 * (2 : ℝ) ^ q.primeFactors.card * (D * U ^ 2)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 3 * (2 * U) *
                  (8 * (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (D * U * (q : ℝ)) +
                   40 * (2 : ℝ) ^ q.primeFactors.card * (D * U ^ 2)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul (by exact_mod_cast hC3_card d₁ d₂) hUset_card (by positivity) (by norm_num)
            _ = (2 : ℝ) ^ q.primeFactors.card *
                  (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) := by ring
        · simp only [S_dd, hD, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    _ = (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
          (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [P_d, Finset.card_product, Nat.cast_mul]; ring

private lemma bad_G3a_case4b_Q_card (q : ℕ) (hq : 3 ≤ q) [NeZero q]
    (D U : ℝ) (hD_pos : 0 < D) (hU_pos : 0 < U) (σ₁ : Bool)
    (Uset : Finset ℤ) (hUset_card : (Uset.card : ℝ) ≤ 2 * U)
    (hUset_mem : ∀ u ∈ Uset, 1 ≤ |u| ∧ (|u| : ℝ) ≤ U) :
    let C3set (d₁ d₂ : ℕ) : Finset ℤ := {0, 2 * (d₁ : ℤ) * (d₂ : ℤ), -(2 * (d₁ : ℤ) * (d₂ : ℤ))}
    let Q4b (r₁ : (ZMod q)ˣ) : Prop :=
      ∃ d₁ ∈ q.divisors, ∃ d₂ ∈ q.divisors, (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧
      ∃ u₁ ∈ Uset, ∃ u₂ ∈ Uset, ∃ C₃ ∈ C3set d₁ d₂,
        (d₂ : ℤ) * u₁ ≠ (d₁ : ℤ) * u₂ ∧
        (((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂ : ℤ) : ZMod q) * (r₁ : ZMod q) =
          (((d₂ : ℤ) * u₁ + (d₁ : ℤ) * u₂ : ℤ) : ZMod q) * signZMod σ₁ + (C₃ : ZMod q)
    (((Finset.univ : Finset (ZMod q)ˣ).filter Q4b).card : ℝ) ≤
      (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
        (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) := by
  classical
  intro C3set Q4b
  have h2pow1 : (1 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
  have hC3_card : ∀ d₁ d₂ : ℕ, (C3set d₁ d₂).card ≤ 3 := fun d₁ d₂ => by
    calc (C3set d₁ d₂).card ≤ ({2 * (d₁ : ℤ) * (d₂ : ℤ), -(2 * (d₁ : ℤ) * (d₂ : ℤ))} : Finset ℤ).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      _ = 3 := rfl
  let P5 := (q.divisors ×ˢ q.divisors) ×ˢ (Uset ×ˢ Uset)
  let F4b (x : (ℕ × ℕ) × (ℤ × ℤ)) : Finset (ZMod q)ˣ :=
    if (x.1.1 : ℝ) ≤ D ∧ (x.1.2 : ℝ) ≤ D ∧ (x.1.2 : ℤ) * x.2.1 ≠ (x.1.1 : ℤ) * x.2.2 then
      (C3set x.1.1 x.1.2).biUnion fun C₃ =>
        Finset.univ.filter fun r₁ : (ZMod q)ˣ =>
          (((x.1.2 : ℤ) * x.2.1 - (x.1.1 : ℤ) * x.2.2 : ℤ) : ZMod q) * (r₁ : ZMod q) =
            (((x.1.2 : ℤ) * x.2.1 + (x.1.1 : ℤ) * x.2.2 : ℤ) : ZMod q) * signZMod σ₁ +
              (C₃ : ZMod q)
    else ∅
  have hsubQ : ((Finset.univ : Finset (ZMod q)ˣ).filter Q4b) ⊆ P5.biUnion F4b := by
    intro r₁ hr₁
    obtain ⟨d₁, hd₁, d₂, hd₂, hd₁D, hd₂D, u₁, hu₁, u₂, hu₂, C₃, hC₃, hneA, hlin⟩ :=
      (Finset.mem_filter.mp hr₁).2
    simp only [Finset.mem_biUnion, P5, Finset.mem_product]
    refine ⟨((d₁, d₂), (u₁, u₂)), ⟨⟨hd₁, hd₂⟩, ⟨hu₁, hu₂⟩⟩, ?_⟩
    dsimp only [F4b]
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hd₁D, hd₂D, hneA⟩ h)]
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨C₃, hC₃, hlin⟩
  have hbi : (((Finset.univ : Finset (ZMod q)ˣ).filter Q4b).card : ℝ) ≤
      ∑ x ∈ P5, ((F4b x).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsubQ).trans Finset.card_biUnion_le
  apply hbi.trans
  calc ∑ x ∈ P5, ((F4b x).card : ℝ)
      ≤ ∑ _x ∈ P5, 6 * D * U := by
        apply Finset.sum_le_sum
        rintro ⟨⟨d₁, d₂⟩, ⟨u₁, u₂⟩⟩ hx
        by_cases hc : (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧ (d₂ : ℤ) * u₁ ≠ (d₁ : ℤ) * u₂
        · dsimp only [F4b]
          rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
          have hdiff_pos : 1 ≤ ((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂).natAbs := by
            have : (d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂ ≠ 0 := sub_ne_zero.mpr hc.2.2
            exact Int.natAbs_pos.mpr this
          have hdiff_le : ((((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂).natAbs : ℕ) : ℝ) ≤ 2 * D * U := by
            have hu1_le : |(u₁ : ℝ)| ≤ U := by
              have h := (hUset_mem u₁ (Finset.mem_product.mp (Finset.mem_product.mp hx).2).1).2
              simpa [Int.cast_abs] using h
            have hu2_le : |(u₂ : ℝ)| ≤ U := by
              have h := (hUset_mem u₂ (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2).2
              simpa [Int.cast_abs] using h
            have h1 : |((d₂ : ℝ) * (u₁ : ℝ) - (d₁ : ℝ) * (u₂ : ℝ))| ≤ 2 * D * U := by
              calc |((d₂ : ℝ) * (u₁ : ℝ) - (d₁ : ℝ) * (u₂ : ℝ))|
                  ≤ |(d₂ : ℝ) * (u₁ : ℝ)| + |(d₁ : ℝ) * (u₂ : ℝ)| := abs_sub _ _
                _ = (d₂ : ℝ) * |(u₁ : ℝ)| + (d₁ : ℝ) * |(u₂ : ℝ)| := by
                    rw [abs_mul, abs_mul,
                        abs_of_nonneg (show (0 : ℝ) ≤ (d₂ : ℝ) by positivity),
                        abs_of_nonneg (show (0 : ℝ) ≤ (d₁ : ℝ) by positivity)]
                _ ≤ D * U + D * U := by
                    have ha := mul_le_mul hc.2.1 hu1_le (abs_nonneg _) (le_of_lt hD_pos)
                    have hb := mul_le_mul hc.1 hu2_le (abs_nonneg _) (le_of_lt hD_pos)
                    linarith
                _ = 2 * D * U := by ring
            have hcast : ((((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂).natAbs : ℕ) : ℝ) =
                |((d₂ : ℝ) * (u₁ : ℝ) - (d₁ : ℝ) * (u₂ : ℝ))| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; rfl
            rw [hcast]; exact h1
          have hnat : ((C3set d₁ d₂).biUnion fun C₃ =>
                Finset.univ.filter fun r₁ : (ZMod q)ˣ =>
                  (((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂ : ℤ) : ZMod q) * (r₁ : ZMod q) =
                    (((d₂ : ℤ) * u₁ + (d₁ : ℤ) * u₂ : ℤ) : ZMod q) * signZMod σ₁ +
                      (C₃ : ZMod q)).card ≤ 3 * ((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂).natAbs := by
            calc _ ≤ ∑ C₃ ∈ C3set d₁ d₂, _ := Finset.card_biUnion_le
              _ ≤ ∑ _C₃ ∈ C3set d₁ d₂, ((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂).natAbs :=
                  Finset.sum_le_sum fun C₃ _ =>
                    (card_linear_zmod_units_le (by omega) _ _).trans
                      (Nat.le_of_dvd hdiff_pos (Nat.gcd_dvd_left _ q))
              _ = (C3set d₁ d₂).card * _ := by simp
              _ ≤ 3 * _ := Nat.mul_le_mul_right _ (hC3_card d₁ d₂)
          have hr := (Nat.cast_le (α := ℝ)).mpr hnat
          rw [Nat.cast_mul, Nat.cast_ofNat] at hr
          linarith
        · simp only [F4b, hc, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    _ = (q.divisors.card : ℝ) ^ 2 * (Uset.card : ℝ) ^ 2 * (6 * D * U) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [P5, Finset.card_product, Nat.cast_mul]; ring
    _ ≤ (q.divisors.card : ℝ) ^ 2 * (2 * U) ^ 2 * (6 * D * U) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hUset_card 2
    _ ≤ (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
          (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) := by
        have hnn : 0 ≤ (q.divisors.card : ℝ) ^ 2 *
            (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) := by positivity
        have h1 : 24 * D * U ^ 3 ≤ 240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ)) := by
          have : 0 ≤ D * U ^ 3 := by positivity
          have : 0 ≤ 48 * U * Real.sqrt (D * U * (q : ℝ)) := by positivity
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (q.divisors.card : ℝ) ^ 2)
        have h3 := mul_le_mul_of_nonneg_right h2pow1 hnn
        linarith

/-- Explicit bad-set bound for `(G3a)` at `q ≥ q₀` (where `6 * D * U < q` and `1 ≤ D ≤ U`). -/
private lemma bad_G3a_card_le (n q : ℕ) (α κ : ℝ) (_hn : 3 ≤ n) (hq : 3 ≤ q)
    (hD1 : 1 ≤ gcdBound q α) (hU1 : 1 ≤ spikeBound n q α κ)
    (hDU : gcdBound q α ≤ spikeBound n q α κ)
    (h6DU : 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ)) :
    let D := gcdBound q α
    let U := spikeBound n q α κ
    (Nat.card {s : Omega n q // ¬ CondG3a q α κ s} : ℝ) ≤
      4 * (n : ℝ) ^ 4 * (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
        (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) *
        (Nat.totient q : ℝ) ^ (n - 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set D := gcdBound q α
  set U := spikeBound n q α κ
  have hD_pos : 0 < D := by linarith
  have hU_pos : 0 < U := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have h2pow1 : (1 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
  have : Finite (IndexTriple n) := indexTriple_finite_bl n
  let _ : Fintype (IndexTriple n) := Fintype.ofFinite (IndexTriple n)
  set Bu : ℕ := Nat.floor U
  have hBu_le : (Bu : ℝ) ≤ U := Nat.floor_le (le_of_lt hU_pos)
  set Uset : Finset ℤ := (Finset.Icc (-(Bu : ℤ)) (Bu : ℤ)).filter fun u : ℤ => 1 ≤ |u|
  have hUset_card : (Uset.card : ℝ) ≤ 2 * U := by
    have hsub : Uset ⊆ (Finset.Icc (1 : ℤ) (Bu : ℤ)) ∪ (Finset.Icc (-(Bu : ℤ)) (-1 : ℤ)) := by
      intro u hu
      simp only [Uset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hu ⊢
      rcases le_or_gt 0 u with hnn | hneg
      · left; rw [abs_of_nonneg hnn] at hu; omega
      · right; rw [abs_of_neg hneg] at hu; omega
    have hc : Uset.card ≤ 2 * Bu := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : (Finset.Icc (1 : ℤ) (Bu : ℤ)).card = Bu := by
        rw [Int.card_Icc]; omega
      have h3 : (Finset.Icc (-(Bu : ℤ)) (-1 : ℤ)).card = Bu := by
        rw [Int.card_Icc]; omega
      omega
    have hcr : (Uset.card : ℝ) ≤ 2 * (Bu : ℝ) := by exact_mod_cast hc
    linarith
  have hu_mem_Uset : ∀ u : ℤ, 1 ≤ |u| → (|u| : ℝ) ≤ U → u ∈ Uset := by
    intro u hu1 huU
    simp only [Uset, Finset.mem_filter, Finset.mem_Icc]
    have habs_nat : u.natAbs ≤ Bu := Nat.le_floor (by simpa [Int.cast_abs] using huU)
    have h1 : -(Bu : ℤ) ≤ u := by omega
    have h2 : u ≤ (Bu : ℤ) := by omega
    exact ⟨⟨h1, h2⟩, hu1⟩
  let C3set (d₁ d₂ : ℕ) : Finset ℤ := {0, 2 * (d₁ : ℤ) * (d₂ : ℤ), -(2 * (d₁ : ℤ) * (d₂ : ℤ))}
  have hC3_card : ∀ d₁ d₂ : ℕ, (C3set d₁ d₂).card ≤ 3 := fun d₁ d₂ => by
    calc (C3set d₁ d₂).card ≤ ({2 * (d₁ : ℤ) * (d₂ : ℤ), -(2 * (d₁ : ℤ) * (d₂ : ℤ))} : Finset ℤ).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ 2 + 1 := by have := Finset.card_le_two (a := 2 * (d₁ : ℤ) * (d₂ : ℤ)) (b := -(2 * (d₁ : ℤ) * (d₂ : ℤ))); omega
      _ = 3 := rfl
  let K_pair : ℝ := (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
    (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ)))
  -- Per `(t₁, t₂)` bad set
  let BadPair (p : IndexTriple n × IndexTriple n) : Finset (Omega n q) :=
    if p.1 = p.2 then ∅
    else Finset.univ.filter fun s : Omega n q =>
      ∃ d₁ ∈ q.divisors, ∃ d₂ ∈ q.divisors,
        (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧
        ∃ u₁ ∈ Uset, ∃ u₂ ∈ Uset, ∃ C₃ ∈ C3set d₁ d₂,
          ¬ (p.2.i = p.1.i ∧ p.2.j = p.1.j ∧ p.2.σ = !p.1.σ ∧
             (d₂ : ℤ) * u₁ = (d₁ : ℤ) * u₂ ∧ C₃ = -2 * signInt p.1.σ * (d₂ : ℤ) * u₁) ∧
          ((d₂ : ZMod q) * (u₁ : ZMod q) * (((s p.1.i * (s p.1.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod p.1.σ) -
           (d₁ : ZMod q) * (u₂ : ZMod q) * (((s p.2.i * (s p.2.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod p.2.σ)) =
            (C₃ : ZMod q)
  have hsub : ((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3a q α κ s) ⊆
      (Finset.univ : Finset (IndexTriple n × IndexTriple n)).biUnion BadPair := by
    intro s hs
    have hs' : ¬ CondG3a q α κ s := (Finset.mem_filter.mp hs).2
    simp only [CondG3a] at hs'
    push Not at hs'
    obtain ⟨t₁, t₂, hne, d₁, d₂, hd₁, hd₂, _, _, hd₁D, hd₂D, u₁, u₂, hu₁1, hu₂1, hu₁U, hu₂U,
            C₃, hC₃, hndeg, heq⟩ := hs'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨(t₁, t₂), ?_⟩
    dsimp only [BadPair]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨d₁, Nat.mem_divisors.mpr ⟨hd₁, by omega⟩, d₂, Nat.mem_divisors.mpr ⟨hd₂, by omega⟩,
            hd₁D, hd₂D, u₁, hu_mem_Uset u₁ hu₁1 hu₁U, u₂, hu_mem_Uset u₂ hu₂1 hu₂U, C₃, ?_,
            fun ⟨h1, h2, h3, h4, h5⟩ => hndeg h1 h2 h3 h4 h5, heq⟩
    simp only [C3set, Finset.mem_insert, Finset.mem_singleton]
    exact hC₃
  -- Bound each `BadPair (t₁, t₂)` by `K_pair * φ(q)^{n - 1}`!
  have hper : ∀ p : IndexTriple n × IndexTriple n,
      ((BadPair p).card : ℝ) ≤ K_pair * (Nat.totient q : ℝ) ^ (n - 1) := by
    rintro ⟨t₁, t₂⟩
    by_cases heq_t : t₁ = t₂
    · simp only [BadPair, heq_t, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    · simp only [BadPair, heq_t, ↓reduceIte]
      -- Clean Case Split on `{t₁.i, t₁.j}` vs `{t₂.i, t₂.j}`:
      -- Check if there is a coordinate `k` in ONE pair and not the other (Case 4a),
      -- or same pair opposite sign (Case 4b), or swapped pair (Case 4c)!
      by_cases h4a : (t₁.i ≠ t₂.i ∧ t₁.i ≠ t₂.j) ∨ (t₁.j ≠ t₂.i ∧ t₁.j ≠ t₂.j)
      · -- **Case 4a**: pick `k ∈ {t₁.i, t₁.j} \ {t₂.i, t₂.j}`, fix all other coords, linear in `s k`!
        -- Union over `(d₁, d₂, u₁, u₂, C₃)`: at most `τ(q)^2 * (2 U)^2 * 3 * (D * U) = 12 τ(q)^2 D U^3`!
        let P5 := ((q.divisors ×ˢ q.divisors) ×ˢ (Uset ×ˢ Uset))
        let F5 (x : (ℕ × ℕ) × (ℤ × ℤ)) : Finset (Omega n q) :=
          if (x.1.1 : ℝ) ≤ D ∧ (x.1.2 : ℝ) ≤ D then
            (C3set x.1.1 x.1.2).biUnion fun C₃ =>
              Finset.univ.filter fun s : Omega n q =>
                ((x.1.2 : ZMod q) * (x.2.1 : ZMod q) *
                  (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                 (x.1.1 : ZMod q) * (x.2.2 : ZMod q) *
                  (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) = (C₃ : ZMod q)
          else ∅
        have hsub5 : ((Finset.univ : Finset (Omega n q)).filter fun s =>
              ∃ d₁ ∈ q.divisors, ∃ d₂ ∈ q.divisors, (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧
              ∃ u₁ ∈ Uset, ∃ u₂ ∈ Uset, ∃ C₃ ∈ C3set d₁ d₂,
                ¬ (t₂.i = t₁.i ∧ t₂.j = t₁.j ∧ t₂.σ = !t₁.σ ∧
                   (d₂ : ℤ) * u₁ = (d₁ : ℤ) * u₂ ∧ C₃ = -2 * signInt t₁.σ * (d₂ : ℤ) * u₁) ∧
                ((d₂ : ZMod q) * (u₁ : ZMod q) * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                 (d₁ : ZMod q) * (u₂ : ZMod q) * (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) =
                  (C₃ : ZMod q)) ⊆ P5.biUnion F5 := by
          intro s hs
          obtain ⟨d₁, hd₁, d₂, hd₂, hd₁D, hd₂D, u₁, hu₁, u₂, hu₂, C₃, hC₃, _, heq⟩ :=
            (Finset.mem_filter.mp hs).2
          simp only [Finset.mem_biUnion, P5, Finset.mem_product, F5]
          refine ⟨((d₁, d₂), (u₁, u₂)), ⟨⟨hd₁, hd₂⟩, ⟨hu₁, hu₂⟩⟩, ?_⟩
          simp only [hd₁D, hd₂D, and_self, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter,
                     Finset.mem_univ, true_and]
          exact ⟨C₃, hC₃, heq⟩
        have hF5_le : ∀ x ∈ P5, ((F5 x).card : ℝ) ≤ 3 * D * U * (Nat.totient q : ℝ) ^ (n - 1) := by
          rintro ⟨⟨d₁, d₂⟩, ⟨u₁, u₂⟩⟩ hx
          have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_product.mp hx).1).2
          have hu₁_mem : u₁ ∈ Uset := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).1
          by_cases hD : (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D
          · dsimp only [F5]
            rw [ite_eq_left_iff.mpr (fun h => absurd hD h)]
            have hA1_pos : 1 ≤ ((d₂ : ℤ) * u₁).natAbs := by
              have hu1 : 1 ≤ |u₁| := (Finset.mem_filter.mp hu₁_mem).2
              have hu1_nz : u₁ ≠ 0 := by intro h0; rw [h0] at hu1; norm_num at hu1
              rw [Int.natAbs_mul]; exact Nat.mul_pos hd₂_pos (Int.natAbs_pos.mpr hu1_nz)
            have hA1_le : ((((d₂ : ℤ) * u₁).natAbs : ℕ) : ℝ) ≤ D * U := by
              have hm : -(Bu : ℤ) ≤ u₁ ∧ u₁ ≤ (Bu : ℤ) := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁_mem).1
              have hu1_nat : u₁.natAbs ≤ Bu := by
                have h1 : (u₁.natAbs : ℤ) ≤ (Bu : ℤ) := by rw [Int.natCast_natAbs]; exact abs_le.mpr hm
                exact_mod_cast h1
              have hu1_le : (u₁.natAbs : ℝ) ≤ U := le_trans (by exact_mod_cast hu1_nat) hBu_le
              rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
              exact mul_le_mul hD.2 hu1_le (by positivity) (by positivity)
            have hperC : ∀ C₃ : ℤ,
                ((Finset.univ : Finset (Omega n q)).filter fun s : Omega n q =>
                  ((d₂ : ZMod q) * (u₁ : ZMod q) *
                    (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                   (d₁ : ZMod q) * (u₂ : ZMod q) *
                    (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) = (C₃ : ZMod q)).card ≤
                ((d₂ : ℤ) * u₁).natAbs * (Nat.totient q) ^ (n - 1) := by
              intro C₃
              rcases h4a with ⟨hi1, hi2⟩ | ⟨hj1, hj2⟩
              · apply card_omega_filter_of_coord_bound t₁.i _ ((d₂ : ℤ) * u₁).natAbs
                intro rest
                set sj1 : (ZMod q)ˣ := rest ⟨t₁.j, t₁.hij.symm⟩
                set si2 : (ZMod q)ˣ := rest ⟨t₂.i, hi1.symm⟩
                set sj2 : (ZMod q)ˣ := rest ⟨t₂.j, hi2.symm⟩
                set rhs : ZMod q := ((C₃ : ZMod q) + (d₁ : ZMod q) * (u₂ : ZMod q) *
                    (((si2 * sj2⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ) +
                    (d₂ : ZMod q) * (u₁ : ZMod q) * signZMod t₁.σ) * (sj1 : ZMod q)
                have hsub_x :
                    ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
                      let s : Omega n q := fun j => if hj : j = t₁.i then x else rest ⟨j, hj⟩
                      ((d₂ : ZMod q) * (u₁ : ZMod q) *
                        (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                       (d₁ : ZMod q) * (u₂ : ZMod q) *
                        (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) = (C₃ : ZMod q)) ⊆
                    (Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
                      (((d₂ : ℤ) * u₁ : ℤ) : ZMod q) * (x : ZMod q) = rhs := by
                  intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte,
                             t₁.hij.symm, hi1.symm, hi2.symm] at hx ⊢
                  have hsj1_inv : ((sj1⁻¹ : (ZMod q)ˣ) : ZMod q) * (sj1 : ZMod q) = 1 := by
                    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
                  have hmul := congrArg (· * (sj1 : ZMod q)) hx
                  simp only [Units.val_mul] at hmul
                  push_cast
                  calc (d₂ : ZMod q) * (u₁ : ZMod q) * (x : ZMod q)
                      = (d₂ : ZMod q) * (u₁ : ZMod q) * (x : ZMod q) *
                          (((sj1⁻¹ : (ZMod q)ˣ) : ZMod q) * (sj1 : ZMod q)) := by rw [hsj1_inv, mul_one]
                    _ = rhs := by
                        dsimp only [rhs]
                        change (d₂ : ZMod q) * (u₁ : ZMod q) * (x : ZMod q) * (((sj1⁻¹ : (ZMod q)ˣ) : ZMod q) * (sj1 : ZMod q)) =
                          ((C₃ : ZMod q) + (d₁ : ZMod q) * (u₂ : ZMod q) * (((si2 : ZMod q) * ((sj2⁻¹ : (ZMod q)ˣ) : ZMod q)) - signZMod t₂.σ) +
                           (d₂ : ZMod q) * (u₁ : ZMod q) * signZMod t₁.σ) * (sj1 : ZMod q)
                        change ((d₂ : ZMod q) * (u₁ : ZMod q) * ((x : ZMod q) * ((sj1⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                          (d₁ : ZMod q) * (u₂ : ZMod q) * ((si2 : ZMod q) * ((sj2⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) * (sj1 : ZMod q) =
                          (C₃ : ZMod q) * (sj1 : ZMod q) at hmul
                        linear_combination hmul
                exact (Finset.card_le_card hsub_x).trans
                  ((card_linear_zmod_units_le (by omega) ((d₂ : ℤ) * u₁) rhs).trans
                    (Nat.le_of_dvd hA1_pos (Nat.gcd_dvd_left _ q)))
              · apply card_omega_filter_of_coord_bound t₁.j _ ((d₂ : ℤ) * u₁).natAbs
                intro rest
                set si1 : (ZMod q)ˣ := rest ⟨t₁.i, t₁.hij⟩
                set si2 : (ZMod q)ˣ := rest ⟨t₂.i, hj1.symm⟩
                set sj2 : (ZMod q)ˣ := rest ⟨t₂.j, hj2.symm⟩
                set rhs : ZMod q := ((C₃ : ZMod q) + (d₁ : ZMod q) * (u₂ : ZMod q) *
                    (((si2 * sj2⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ) +
                    (d₂ : ZMod q) * (u₁ : ZMod q) * signZMod t₁.σ) * ((si1⁻¹ : (ZMod q)ˣ) : ZMod q)
                have hsub_x :
                    ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
                      let s : Omega n q := fun j => if hj : j = t₁.j then x else rest ⟨j, hj⟩
                      ((d₂ : ZMod q) * (u₁ : ZMod q) *
                        (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                       (d₁ : ZMod q) * (u₂ : ZMod q) *
                        (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) = (C₃ : ZMod q)) ⊆
                    (Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
                      (((d₂ : ℤ) * u₁ : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = rhs := by
                  intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte,
                             t₁.hij, hj1.symm, hj2.symm] at hx ⊢
                  have hsi1_inv : (si1 : ZMod q) * ((si1⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
                    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
                  have hmul := congrArg (· * ((si1⁻¹ : (ZMod q)ˣ) : ZMod q)) hx
                  simp only [Units.val_mul] at hmul
                  push_cast
                  calc (d₂ : ZMod q) * (u₁ : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)
                      = (d₂ : ZMod q) * (u₁ : ZMod q) *
                          ((si1 : ZMod q) * ((si1⁻¹ : (ZMod q)ˣ) : ZMod q)) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
                          rw [hsi1_inv, mul_one]
                    _ = rhs := by
                        dsimp only [rhs]
                        change (d₂ : ZMod q) * (u₁ : ZMod q) * ((si1 : ZMod q) * ((si1⁻¹ : (ZMod q)ˣ) : ZMod q)) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) =
                          ((C₃ : ZMod q) + (d₁ : ZMod q) * (u₂ : ZMod q) * (((si2 : ZMod q) * ((sj2⁻¹ : (ZMod q)ˣ) : ZMod q)) - signZMod t₂.σ) +
                           (d₂ : ZMod q) * (u₁ : ZMod q) * signZMod t₁.σ) * ((si1⁻¹ : (ZMod q)ˣ) : ZMod q)
                        change ((d₂ : ZMod q) * (u₁ : ZMod q) * ((si1 : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                          (d₁ : ZMod q) * (u₂ : ZMod q) * ((si2 : ZMod q) * ((sj2⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) * ((si1⁻¹ : (ZMod q)ˣ) : ZMod q) =
                          (C₃ : ZMod q) * ((si1⁻¹ : (ZMod q)ˣ) : ZMod q) at hmul
                        linear_combination hmul
                have hinv_card :
                    ((Finset.univ : Finset (ZMod q)ˣ).filter fun x : (ZMod q)ˣ =>
                      (((d₂ : ℤ) * u₁ : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = rhs).card =
                    ((Finset.univ : Finset (ZMod q)ˣ).filter fun y : (ZMod q)ˣ =>
                      (((d₂ : ℤ) * u₁ : ℤ) : ZMod q) * (y : ZMod q) = rhs).card := by
                  refine Finset.card_bij (fun (x : (ZMod q)ˣ) _ => x⁻¹) ?_ ?_ ?_
                  · intro x hx
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                    exact hx
                  · intro x₁ _ x₂ _ h; exact inv_injective h
                  · intro y hy
                    have hy' := (Finset.mem_filter.mp hy).2
                    exact ⟨y⁻¹, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_inv]; exact hy', inv_inv y⟩
                exact (Finset.card_le_card hsub_x).trans (by
                  rw [hinv_card]
                  exact (card_linear_zmod_units_le (by omega) ((d₂ : ℤ) * u₁) rhs).trans
                    (Nat.le_of_dvd hA1_pos (Nat.gcd_dvd_left _ q)))
            let Q_C3 (C₃ : ℤ) : Finset (Omega n q) :=
              Finset.univ.filter fun s : Omega n q =>
                ((d₂ : ZMod q) * (u₁ : ZMod q) *
                  (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                 (d₁ : ZMod q) * (u₂ : ZMod q) *
                  (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) = (C₃ : ZMod q)
            have hbi_nat : ((C3set d₁ d₂).biUnion Q_C3).card ≤
                3 * (((d₂ : ℤ) * u₁).natAbs * (Nat.totient q) ^ (n - 1)) := by
              calc _ ≤ ∑ C₃ ∈ C3set d₁ d₂, (Q_C3 C₃).card := Finset.card_biUnion_le
                _ ≤ ∑ _C₃ ∈ C3set d₁ d₂, (((d₂ : ℤ) * u₁).natAbs * (Nat.totient q) ^ (n - 1)) :=
                    Finset.sum_le_sum fun C₃ _ => hperC C₃
                _ = (C3set d₁ d₂).card * (((d₂ : ℤ) * u₁).natAbs * (Nat.totient q) ^ (n - 1)) := by simp
                _ ≤ 3 * (((d₂ : ℤ) * u₁).natAbs * (Nat.totient q) ^ (n - 1)) :=
                    Nat.mul_le_mul_right _ (hC3_card d₁ d₂)
            have hr : (((C3set d₁ d₂).biUnion Q_C3).card : ℝ) ≤
                3 * ((((d₂ : ℤ) * u₁).natAbs : ℕ) : ℝ) * (Nat.totient q : ℝ) ^ (n - 1) := by
              have h1 := Nat.cast_le (α := ℝ).mpr hbi_nat
              push_cast at h1; linarith
            calc (((C3set d₁ d₂).biUnion Q_C3).card : ℝ)
                ≤ 3 * ((((d₂ : ℤ) * u₁).natAbs : ℕ) : ℝ) * (Nat.totient q : ℝ) ^ (n - 1) := hr
              _ ≤ 3 * (D * U) * (Nat.totient q : ℝ) ^ (n - 1) := by
                  have := mul_le_mul_of_nonneg_left hA1_le (by norm_num : (0 : ℝ) ≤ 3)
                  exact mul_le_mul_of_nonneg_right this (by positivity)
              _ = 3 * D * U * (Nat.totient q : ℝ) ^ (n - 1) := by ring
          · simp only [F5, hD, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
        have hbi := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hsub5).trans Finset.card_biUnion_le)
        rw [Nat.cast_sum] at hbi
        calc _ ≤ ∑ _x ∈ P5, 3 * D * U * (Nat.totient q : ℝ) ^ (n - 1) :=
              hbi.trans (Finset.sum_le_sum hF5_le)
          _ = (q.divisors.card : ℝ) ^ 2 * (Uset.card : ℝ) ^ 2 *
                (3 * D * U * (Nat.totient q : ℝ) ^ (n - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp only [P5, Finset.card_product, Nat.cast_mul]; ring
          _ ≤ (q.divisors.card : ℝ) ^ 2 * (2 * U) ^ 2 *
                (3 * D * U * (Nat.totient q : ℝ) ^ (n - 1)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_left₀ (by positivity) hUset_card 2
          _ ≤ K_pair * (Nat.totient q : ℝ) ^ (n - 1) := by
              have h12 : (q.divisors.card : ℝ) ^ 2 * (2 * U) ^ 2 * (3 * D * U) ≤ K_pair := by
                have hpos : 0 ≤ 48 * U * Real.sqrt (D * U * (q : ℝ)) := by positivity
                have h240 : 12 * D * U ^ 3 ≤ 240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ)) := by
                  have : 0 ≤ D * U ^ 3 := by positivity
                  linarith
                have hstep := mul_le_mul_of_nonneg_left h240 (by positivity : 0 ≤ (q.divisors.card : ℝ) ^ 2)
                have hstep2 : (q.divisors.card : ℝ) ^ 2 * (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) ≤
                    K_pair := by
                  have hnn : 0 ≤ (q.divisors.card : ℝ) ^ 2 *
                      (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) := by positivity
                  have := mul_le_mul_of_nonneg_right h2pow1 hnn
                  simp only [K_pair]; linarith
                linarith
              have := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ (Nat.totient q : ℝ) ^ (n - 1))
              linarith
      · -- `{t₁.i, t₁.j} = {t₂.i, t₂.j}`: either same pair opposite sign (4b) or swapped pair (4c)!
        have h4bc : (t₂.i = t₁.i ∧ t₂.j = t₁.j ∧ t₂.σ = !t₁.σ) ∨ (t₂.i = t₁.j ∧ t₂.j = t₁.i) := by
          push Not at h4a
          have h1 : t₁.i = t₂.i ∨ t₁.i = t₂.j := by
            by_cases h : t₁.i = t₂.i; exact Or.inl h; exact Or.inr (h4a.1 h)
          have h2 : t₁.j = t₂.i ∨ t₁.j = t₂.j := by
            by_cases h : t₁.j = t₂.i; exact Or.inl h; exact Or.inr (h4a.2 h)
          rcases h1 with hi | hi <;> rcases h2 with hj | hj
          · exact absurd (hi.trans hj.symm) t₁.hij
          · left; refine ⟨hi.symm, hj.symm, ?_⟩
            cases hσ1 : t₁.σ <;> cases hσ2 : t₂.σ <;> try rfl
            · exfalso; apply heq_t; cases t₁; cases t₂; simp_all
            · exfalso; apply heq_t; cases t₁; cases t₂; simp_all
          · right; exact ⟨hj.symm, hi.symm⟩
          · exact absurd (hi.trans hj.symm) t₁.hij
        rcases h4bc with ⟨hi, hj, hσ⟩ | ⟨hi, hj⟩
        · -- **Case 4b**: `t₂ = (t₁.i, t₁.j, !t₁.σ)` → `(A₁ - A₂) * r₁ = (A₁ + A₂) * σ₁ + C₃`!
          let Q4b (r₁ : (ZMod q)ˣ) : Prop :=
            ∃ d₁ ∈ q.divisors, ∃ d₂ ∈ q.divisors, (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧
            ∃ u₁ ∈ Uset, ∃ u₂ ∈ Uset, ∃ C₃ ∈ C3set d₁ d₂,
              (d₂ : ℤ) * u₁ ≠ (d₁ : ℤ) * u₂ ∧
              (((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂ : ℤ) : ZMod q) * (r₁ : ZMod q) =
                (((d₂ : ℤ) * u₁ + (d₁ : ℤ) * u₂ : ℤ) : ZMod q) * signZMod t₁.σ + (C₃ : ZMod q)
          have h4b_sub :
              ((Finset.univ : Finset (Omega n q)).filter fun s =>
                ∃ d₁ ∈ q.divisors, ∃ d₂ ∈ q.divisors, (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧
                ∃ u₁ ∈ Uset, ∃ u₂ ∈ Uset, ∃ C₃ ∈ C3set d₁ d₂,
                  ¬ (t₂.i = t₁.i ∧ t₂.j = t₁.j ∧ t₂.σ = !t₁.σ ∧
                     (d₂ : ℤ) * u₁ = (d₁ : ℤ) * u₂ ∧ C₃ = -2 * signInt t₁.σ * (d₂ : ℤ) * u₁) ∧
                  ((d₂ : ZMod q) * (u₁ : ZMod q) * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                   (d₁ : ZMod q) * (u₂ : ZMod q) * (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) =
                    (C₃ : ZMod q)) ⊆
              (Finset.univ : Finset (Omega n q)).filter fun s => Q4b (s t₁.i * (s t₁.j)⁻¹) := by
            intro s hs
            obtain ⟨d₁, hd₁, d₂, hd₂, hd₁D, hd₂D, u₁, hu₁, u₂, hu₂, C₃, hC₃, hndeg, heq⟩ :=
              (Finset.mem_filter.mp hs).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q4b]
            have hsg : (signZMod (!t₁.σ) : ZMod q) = -signZMod t₁.σ := by cases t₁.σ <;> simp [signZMod]
            have hlin : (((d₂ : ℤ) * u₁ - (d₁ : ℤ) * u₂ : ℤ) : ZMod q) * ((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) =
                (((d₂ : ℤ) * u₁ + (d₁ : ℤ) * u₂ : ℤ) : ZMod q) * signZMod t₁.σ + (C₃ : ZMod q) := by
              rw [hi, hj, hσ, hsg] at heq
              simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
              linear_combination heq
            have hneA : (d₂ : ℤ) * u₁ ≠ (d₁ : ℤ) * u₂ := by
              intro hAeq
              apply hndeg
              refine ⟨hi, hj, hσ, hAeq, ?_⟩
              rw [hAeq, sub_self, Int.cast_zero, zero_mul] at hlin
              -- `2 * A₁ * signInt t₁.σ + C₃ ≡ 0 (mod q)` and `|2 * A₁ * σ₁ + C₃| < q`, so `= 0`!
              have hqdvd : (q : ℤ) ∣ 2 * signInt t₁.σ * ((d₂ : ℤ) * u₁) + C₃ := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                have hsg_cast : (signInt t₁.σ : ZMod q) = signZMod t₁.σ := by
                  cases t₁.σ <;> simp [signInt, signZMod]
                push_cast at hlin ⊢
                rw [hsg_cast]
                have hA_z : (d₁ : ZMod q) * (u₂ : ZMod q) = (d₂ : ZMod q) * (u₁ : ZMod q) := by
                  have := congrArg (Int.cast (R := ZMod q)) hAeq.symm
                  simpa using this
                rw [hA_z] at hlin
                linear_combination -hlin
              have hsmall : |(2 * signInt t₁.σ * ((d₂ : ℤ) * u₁) + C₃ : ℤ)| < (q : ℤ) := by
                have hu1_le : (|u₁| : ℝ) ≤ U := by
                  have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1
                  have : (u₁.natAbs : ℝ) ≤ U := le_trans (by exact_mod_cast (show u₁.natAbs ≤ Bu by omega)) hBu_le
                  simpa [Int.cast_abs] using this
                have hA1_r : |(d₂ : ℝ) * (u₁ : ℝ)| ≤ D * U := by
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d₂)]
                  exact mul_le_mul hd₂D (by simpa [Int.cast_abs] using hu1_le) (abs_nonneg _) (le_of_lt hD_pos)
                have hC3_r : |(C₃ : ℝ)| ≤ 2 * D * D := by
                  simp only [C3set, Finset.mem_insert, Finset.mem_singleton] at hC₃
                  rcases hC₃ with rfl | rfl | rfl
                  · simp; positivity
                  · push_cast; rw [abs_of_nonneg (by positivity)]; nlinarith
                  · push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith
                have hsg_abs : |(signInt t₁.σ : ℝ)| = 1 := by cases t₁.σ <;> simp [signInt]
                have hr : |(2 * (signInt t₁.σ : ℝ) * ((d₂ : ℝ) * (u₁ : ℝ)) + (C₃ : ℝ))| < (q : ℝ) := by
                  calc |(2 * (signInt t₁.σ : ℝ) * ((d₂ : ℝ) * (u₁ : ℝ)) + (C₃ : ℝ))|
                      ≤ |2 * (signInt t₁.σ : ℝ) * ((d₂ : ℝ) * (u₁ : ℝ))| + |(C₃ : ℝ)| := abs_add_le _ _
                    _ = 2 * |(d₂ : ℝ) * (u₁ : ℝ)| + |(C₃ : ℝ)| := by
                        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hsg_abs, mul_one]
                    _ ≤ 2 * (D * U) + 2 * D * D := by linarith
                    _ ≤ 4 * D * U := by nlinarith
                    _ < (q : ℝ) := by linarith
                exact_mod_cast hr
              have h0 : 2 * signInt t₁.σ * ((d₂ : ℤ) * u₁) + C₃ = 0 := by
                by_contra hnz
                have hq_nat : q ∣ (2 * signInt t₁.σ * ((d₂ : ℤ) * u₁) + C₃).natAbs := Int.natCast_dvd.mp hqdvd
                have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hq_nat
                have habs : (q : ℤ) ≤ |(2 * signInt t₁.σ * ((d₂ : ℤ) * u₁) + C₃ : ℤ)| := by
                  rw [← Int.natCast_natAbs]; exact_mod_cast hle
                linarith
              linarith
            exact ⟨d₁, hd₁, d₂, hd₂, hd₁D, hd₂D, u₁, hu₁, u₂, hu₂, C₃, hC₃, hneA, hlin⟩
          -- Bound `Q4b` cardinality by `24 * τ(q)^2 * D * U^3 ≤ K_pair`!
          have hUset_mem : ∀ u ∈ Uset, 1 ≤ |u| ∧ (|u| : ℝ) ≤ U := by
            intro u hu
            obtain ⟨hIcc, hge1⟩ := Finset.mem_filter.mp hu
            have hm := Finset.mem_Icc.mp hIcc
            have hnat : u.natAbs ≤ Bu := by
              have : (u.natAbs : ℤ) ≤ (Bu : ℤ) := by rw [Int.natCast_natAbs]; exact abs_le.mpr hm
              exact_mod_cast this
            have hleU : (|u| : ℝ) ≤ U := by
              have : (u.natAbs : ℝ) ≤ U := le_trans (by exact_mod_cast hnat) hBu_le
              simpa [Int.cast_abs] using this
            exact ⟨hge1, hleU⟩
          have hQ4b_card : (((Finset.univ : Finset (ZMod q)ˣ).filter Q4b).card : ℝ) ≤ K_pair :=
            bad_G3a_case4b_Q_card q hq D U hD_pos hU_pos t₁.σ Uset hUset_card hUset_mem
          have hcard_fin := (Finset.card_le_card h4b_sub).trans
            (card_omega_filter_ratio t₁.hij Q4b _ (le_refl _))
          have hr := (Nat.cast_le (α := ℝ)).mpr hcard_fin
          push_cast at hr
          exact hr.trans (mul_le_mul_of_nonneg_right hQ4b_card (by positivity))
        · -- **Case 4c**: `t₂.i = t₁.j ∧ t₂.j = t₁.i` → quadratic `A₁ r₁^2 + c₂ r₁ - A₂ = 0`!
          let c₂_fn (d₁ d₂ : ℕ) (u₁ u₂ C₃ : ℤ) : ℤ :=
            (d₁ : ℤ) * u₂ * signInt t₂.σ - (d₂ : ℤ) * u₁ * signInt t₁.σ - C₃
          let Q4c (r₁ : (ZMod q)ˣ) : Prop :=
            ∃ d₁ ∈ q.divisors, ∃ d₂ ∈ q.divisors, (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧
            ∃ u₁ ∈ Uset, ∃ u₂ ∈ Uset, ∃ C₃ ∈ C3set d₁ d₂,
              (((d₂ : ℤ) * u₁ : ℤ) : ZMod q) * (r₁ : ZMod q) ^ 2 +
              ((c₂_fn d₁ d₂ u₁ u₂ C₃ : ℤ) : ZMod q) * (r₁ : ZMod q) +
              ((-(d₁ : ℤ) * u₂ : ℤ) : ZMod q) = 0
          have h4c_sub :
              ((Finset.univ : Finset (Omega n q)).filter fun s =>
                ∃ d₁ ∈ q.divisors, ∃ d₂ ∈ q.divisors, (d₁ : ℝ) ≤ D ∧ (d₂ : ℝ) ≤ D ∧
                ∃ u₁ ∈ Uset, ∃ u₂ ∈ Uset, ∃ C₃ ∈ C3set d₁ d₂,
                  ¬ (t₂.i = t₁.i ∧ t₂.j = t₁.j ∧ t₂.σ = !t₁.σ ∧
                     (d₂ : ℤ) * u₁ = (d₁ : ℤ) * u₂ ∧ C₃ = -2 * signInt t₁.σ * (d₂ : ℤ) * u₁) ∧
                  ((d₂ : ZMod q) * (u₁ : ZMod q) * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
                   (d₁ : ZMod q) * (u₂ : ZMod q) * (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) =
                    (C₃ : ZMod q)) ⊆
              (Finset.univ : Finset (Omega n q)).filter fun s => Q4c (s t₁.i * (s t₁.j)⁻¹) := by
            intro s hs
            obtain ⟨d₁, hd₁, d₂, hd₂, hd₁D, hd₂D, u₁, hu₁, u₂, hu₂, C₃, hC₃, _, heq⟩ :=
              (Finset.mem_filter.mp hs).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q4c]
            refine ⟨d₁, hd₁, d₂, hd₂, hd₁D, hd₂D, u₁, hu₁, u₂, hu₂, C₃, hC₃, ?_⟩
            set r₁ := s t₁.i * (s t₁.j)⁻¹
            have hr₂ : s t₂.i * (s t₂.j)⁻¹ = r₁⁻¹ := by simp only [hi, hj, r₁, mul_inv_rev, inv_inv]
            rw [hr₂] at heq
            change ((d₂ : ZMod q) * (u₁ : ZMod q) * ((r₁ : ZMod q) - signZMod t₁.σ) -
              (d₁ : ZMod q) * (u₂ : ZMod q) * (((r₁⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) = (C₃ : ZMod q) at heq
            have hrinv : ((r₁⁻¹ : (ZMod q)ˣ) : ZMod q) * (r₁ : ZMod q) = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            have hsg1 : (signInt t₁.σ : ZMod q) = signZMod t₁.σ := by cases t₁.σ <;> simp [signInt, signZMod]
            have hsg2 : (signInt t₂.σ : ZMod q) = signZMod t₂.σ := by cases t₂.σ <;> simp [signInt, signZMod]
            have hmul := congrArg (· * (r₁ : ZMod q)) heq
            simp only [c₂_fn, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_neg, hsg1, hsg2]
            linear_combination hmul + (d₁ : ZMod q) * (u₂ : ZMod q) * hrinv
          have hUset_mem : ∀ u ∈ Uset, 1 ≤ |u| ∧ (|u| : ℝ) ≤ U := by
            intro u hu
            obtain ⟨hIcc, hge1⟩ := Finset.mem_filter.mp hu
            have hm := Finset.mem_Icc.mp hIcc
            have hnat : u.natAbs ≤ Bu := by
              have : (u.natAbs : ℤ) ≤ (Bu : ℤ) := by rw [Int.natCast_natAbs]; exact abs_le.mpr hm
              exact_mod_cast this
            have hleU : (|u| : ℝ) ≤ U := by
              have : (u.natAbs : ℝ) ≤ U := le_trans (by exact_mod_cast hnat) hBu_le
              simpa [Int.cast_abs] using this
            exact ⟨hge1, hleU⟩
          have hQ4c_card : (((Finset.univ : Finset (ZMod q)ˣ).filter Q4c).card : ℝ) ≤ K_pair :=
            bad_G3a_case4c_Q_card q hq D U hD_pos hDU t₁.σ t₂.σ Uset hUset_card hUset_mem
          have hcard_fin := (Finset.card_le_card h4c_sub).trans
            (card_omega_filter_ratio t₁.hij Q4c _ (le_refl _))
          have hr := (Nat.cast_le (α := ℝ)).mpr hcard_fin
          push_cast at hr
          exact hr.trans (mul_le_mul_of_nonneg_right hQ4c_card (by positivity))
  -- Sum over all `(t₁, t₂)` (`≤ 4 n^4` pairs)!
  have hcard_trip : (Finset.univ : Finset (IndexTriple n)).card ≤ 2 * n ^ 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, indexTriple_card_eq n]
    have hle : n - 1 ≤ n := Nat.sub_le n 1
    calc 2 * n * (n - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ hle
      _ = 2 * n ^ 2 := by ring
  have hbi : (((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3a q α κ s).card : ℝ) ≤
      ∑ p : IndexTriple n × IndexTriple n, ((BadPair p).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ ∑ _p : IndexTriple n × IndexTriple n, K_pair * (Nat.totient q : ℝ) ^ (n - 1) :=
        hbi.trans (Finset.sum_le_sum fun p _ => hper p)
    _ = ((Finset.univ : Finset (IndexTriple n)).card : ℝ) ^ 2 * (K_pair * (Nat.totient q : ℝ) ^ (n - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
            Finset.card_univ]; ring
    _ ≤ (4 * (n : ℝ) ^ 4) * (K_pair * (Nat.totient q : ℝ) ^ (n - 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have ht_r : ((Finset.univ : Finset (IndexTriple n)).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
          exact_mod_cast hcard_trip
        nlinarith
    _ = 4 * (n : ℝ) ^ 4 * (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
          (240 * D * U ^ 3 + 48 * U * Real.sqrt (D * U * (q : ℝ))) *
          (Nat.totient q : ℝ) ^ (n - 1) := by simp only [K_pair]; ring

/-! ### Part 5: Bad-Set Bound for `(G3c)` (Cases 6A & 6B) -/

/-- Helper: express `cofactorFreq q s hn τ - cofactorFreqStar q s hn` as `(Z.val / q) + integer`! -/
private lemma cofactorFreq_diff_zmod {n q : ℕ} (hn : 3 ≤ n) (hq : 1 ≤ q)
    (s : Omega n q) (τ : CofactorTerm n) :
    let i₀ := finZeroOfThreeLe hn
    let i₁ := finOneOfThreeLe hn
    let m₀ := crtMultiplier q (s i₁ * (s i₀)⁻¹) true
    let termZ (i : {i : Fin n // 2 ≤ i.val}) : ZMod q :=
      let αZ : ZMod q :=
        if τ.1 then (m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ)
        else (m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ)
      match τ.2 i with
      | FactorChoice.posTheta => (m₀ : ZMod q)
      | FactorChoice.negTheta => -(m₀ : ZMod q)
      | FactorChoice.posAlpha => αZ
      | FactorChoice.negAlpha => -αZ
    let Z : ZMod q :=
      ∑ i : {i : Fin n // 2 ≤ i.val},
        (termZ i - ((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q))
    ∃ K_int : ℤ,
      cofactorFreq q s hn τ - cofactorFreqStar q s hn =
        ((Z.val : ℕ) : ℝ) / (q : ℝ) + (K_int : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  intro i₀ i₁ m₀ termZ Z
  -- Sum of `((z_i).val : ℤ)` equals `Z.val` modulo `q`.
  let numTerm (i : {i : Fin n // 2 ≤ i.val}) : ℤ :=
    let αval : ℤ :=
      if τ.1 then (((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)
      else (((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)
    (match τ.2 i with
     | FactorChoice.posTheta => ((m₀ : ZMod q).val : ℤ)
     | FactorChoice.negTheta => -((m₀ : ZMod q).val : ℤ)
     | FactorChoice.posAlpha => αval
     | FactorChoice.negAlpha => -αval) -
    (((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)
  have hfreq_eq : cofactorFreq q s hn τ - cofactorFreqStar q s hn =
      ((∑ i : {i : Fin n // 2 ≤ i.val}, numTerm i : ℤ) : ℝ) / (q : ℝ) := by
    simp only [cofactorFreqStar, cofactorFreq, distinguishedTerm, ↓reduceIte, ← Finset.sum_sub_distrib,
               Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [numTerm]
    cases τ.2 i <;> cases hτ1 : τ.1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.cast_sub,
      Int.cast_neg, Int.cast_natCast] <;> ring
  have hcast_Z : ((∑ i : {i : Fin n // 2 ≤ i.val}, numTerm i : ℤ) : ZMod q) = Z := by
    simp only [Z, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [numTerm, termZ]
    cases τ.2 i <;> cases hτ1 : τ.1 <;> simp
  have hdvd : (q : ℤ) ∣ (∑ i : {i : Fin n // 2 ≤ i.val}, numTerm i) - (Z.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast_Z, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
  obtain ⟨K_int, hK⟩ := hdvd
  refine ⟨K_int, ?_⟩
  rw [hfreq_eq]
  have hsum_eq : ((∑ i : {i : Fin n // 2 ≤ i.val}, numTerm i : ℤ) : ℝ) =
      ((Z.val : ℕ) : ℝ) + (q : ℝ) * (K_int : ℝ) := by
    have : (∑ i : {i : Fin n // 2 ≤ i.val}, numTerm i : ℤ) = (Z.val : ℤ) + (q : ℤ) * K_int := by
      linarith
    exact_mod_cast this
  rw [hsum_eq]
  field_simp [hq_pos.ne']

/-- Explicit bad-set bound for `(G3c)`:
`≤ 2 * 4^{n - 2} * 32 * 4^{ω(q)} * τ(q)^3 * (2 * q^{1/4} + √(E * q) + 2 * E * (2 * q^{1/4} + 1)) * φ(q)^{n - 1}`. -/
private lemma bad_G3c_dist_to_w (n q e : ℕ) (hn : 3 ≤ n) (hq : 3 ≤ q) [NeZero q]
    (τ : CofactorTerm n) (s : Omega n q)
    (hdist : distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) <
      (q : ℝ) ^ (-(3 / 4 : ℝ))) :
    let Bw : ℕ := Nat.floor ((q : ℝ) ^ (1 / 4 : ℝ)) + 1
    let Wq : Finset ℤ := (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
      |(w : ℝ)| < (q : ℝ) ^ (1 / 4 : ℝ)
    let i₀ := finZeroOfThreeLe hn
    let i₁ := finOneOfThreeLe hn
    let m₀ := crtMultiplier q (s i₁ * (s i₀)⁻¹) true
    let termZ (i : {i : Fin n // 2 ≤ i.val}) : ZMod q :=
      let αZ : ZMod q :=
        if τ.1 then (m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ)
        else (m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ)
      match τ.2 i with
      | FactorChoice.posTheta => (m₀ : ZMod q)
      | FactorChoice.negTheta => -(m₀ : ZMod q)
      | FactorChoice.posAlpha => αZ
      | FactorChoice.negAlpha => -αZ
    ∃ w ∈ Wq,
      (e : ZMod q) * (∑ i : {i : Fin n // 2 ≤ i.val},
        (termZ i - ((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q))) = (w : ZMod q) := by
  intro Bw Wq i₀ i₁ m₀ termZ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  obtain ⟨K_int, hK⟩ := cofactorFreq_diff_zmod hn (by omega) s τ
  set Z : ZMod q := ∑ i : {i : Fin n // 2 ≤ i.val},
    (termZ i - ((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q))
  have hdist' : distToInt ((e : ℝ) * ((Z.val : ℕ) : ℝ) / (q : ℝ)) < (q : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hrew : (e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn) =
        (e : ℝ) * ((Z.val : ℕ) : ℝ) / (q : ℝ) + ((e : ℤ) * K_int : ℤ) := by
      rw [hK]; push_cast; ring
    rw [hrew, distToInt_add_int] at hdist
    exact hdist
  obtain ⟨w, hw_lt, hw_eq⟩ := exists_small_int_of_distToInt (by omega) Z hdist'
  have hmul_q : (q : ℝ) ^ (-(3 / 4 : ℝ)) * (q : ℝ) = (q : ℝ) ^ (1 / 4 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq_pos]; congr 1; norm_num
  rw [hmul_q] at hw_lt
  have hw_mem : w ∈ Wq := by
    simp only [Wq, Finset.mem_filter, Finset.mem_Icc]
    have hfl := Nat.lt_floor_add_one ((q : ℝ) ^ (1 / 4 : ℝ))
    have h1 : (w : ℝ) < (Bw : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).2]
    have h2 : -(Bw : ℝ) < (w : ℝ) := by push_cast [Bw]; linarith [(abs_lt.mp hw_lt).1]
    exact ⟨⟨le_of_lt (by exact_mod_cast h2), le_of_lt (by exact_mod_cast h1)⟩, hw_lt⟩
  exact ⟨w, hw_mem, hw_eq.symm⟩

private lemma bad_G3c_W_gh_card_le (q g h_sq e : ℕ) (hq : 3 ≤ q) [NeZero q]
    (hg_q : g ∣ q) (hsq_q' : h_sq ^ 2 ∣ q / g)
    (m₀ r₀ : (ZMod q)ˣ) (σ_k : ℤ) (hσ : σ_k = 1 ∨ σ_k = -1) (C_fix : ZMod q)
    (hcop_er : Nat.Coprime ((e / g) ^ 2 * (r₀ : ZMod q).val) h_sq) :
    let Bw : ℕ := Nat.floor ((q : ℝ) ^ (1 / 4 : ℝ)) + 1
    let Wq : Finset ℤ := (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
      |(w : ℝ)| < (q : ℝ) ^ (1 / 4 : ℝ)
    (((Wq.filter fun w : ℤ =>
        let c₂ : ℤ := ((((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((w : ZMod q) - C_fix)).val : ℤ)
        (g : ℤ) ∣ c₂ ∧
        Nat.Coprime ((e / g) ^ 2 * (r₀ : ZMod q).val) h_sq ∧
        ((h_sq ^ 2 : ℕ) : ℤ) ∣
          ((c₂ / (g : ℤ)) ^ 2 + 4 * ((e / g : ℕ) : ℤ) ^ 2 * σ_k * ((r₀ : ZMod q).val : ℤ))).card : ℝ)) ≤
    8 * (2 : ℝ) ^ q.primeFactors.card *
      (2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1) := by
  intro Bw Wq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq14_pos : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq_pos _
  set q' := q / g
  set e' := e / g
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_q (by omega)
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_q) hg_pos
  have hh_pos : 1 ≤ h_sq := by
    have hpos : 0 < h_sq ^ 2 := Nat.pos_of_dvd_of_pos hsq_q' hq'_pos
    nlinarith
  have : NeZero (h_sq ^ 2) := ⟨by positivity⟩
  have : NeZero (g * h_sq ^ 2) := ⟨by positivity⟩
  set C_sq : ℤ := -((e' : ℤ) ^ 2 * σ_k * ((r₀ : ZMod q).val : ℤ))
  have hcop_C : Nat.Coprime C_sq.natAbs h_sq := by
    have hσabs : σ_k.natAbs = 1 := by rcases hσ with rfl | rfl <;> decide
    have hnat : C_sq.natAbs = e' ^ 2 * (r₀ : ZMod q).val := by
      simp only [C_sq, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow,
                 Int.natAbs_natCast, hσabs, mul_one]
    rwa [hnat]
  set Xsq : Finset (ZMod (h_sq ^ 2)) :=
    Finset.univ.filter fun y => y ^ 2 = ((4 * C_sq : ℤ) : ZMod (h_sq ^ 2))
  have hXsq_le : Xsq.card ≤ 8 * 2 ^ q.primeFactors.card := by
    have h1 := card_sq_mod_hsq_le h_sq hh_pos C_sq hcop_C
    have hh_q : h_sq ∣ q := dvd_trans (dvd_trans (dvd_pow_self h_sq (by decide)) hsq_q')
      (Nat.div_dvd_of_dvd hg_q)
    have hpf := Finset.card_le_card (Nat.primeFactors_mono hh_q (by omega))
    exact h1.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hpf))
  have hgh2_q : g * h_sq ^ 2 ∣ q := by
    have hmul : g * q' = q := Nat.mul_div_cancel' hg_q
    rw [← hmul]; exact mul_dvd_mul_left g hsq_q'
  let targetW (y : ZMod (h_sq ^ 2)) : ZMod (g * h_sq ^ 2) :=
    ZMod.castHom hgh2_q (ZMod (g * h_sq ^ 2)) (m₀ : ZMod q) *
      ((g * y.val : ℕ) : ZMod (g * h_sq ^ 2)) +
    ZMod.castHom hgh2_q (ZMod (g * h_sq ^ 2)) C_fix
  have hW_sub : (Wq.filter fun w : ℤ =>
      let c₂ : ℤ := ((((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((w : ZMod q) - C_fix)).val : ℤ)
      (g : ℤ) ∣ c₂ ∧
      Nat.Coprime (e' ^ 2 * (r₀ : ZMod q).val) h_sq ∧
      ((h_sq ^ 2 : ℕ) : ℤ) ∣
        ((c₂ / (g : ℤ)) ^ 2 + 4 * (e' : ℤ) ^ 2 * σ_k * ((r₀ : ZMod q).val : ℤ))) ⊆
      Xsq.biUnion fun y =>
        (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
          |(w : ℝ)| < (q : ℝ) ^ (1 / 4 : ℝ) ∧ (w : ZMod (g * h_sq ^ 2)) = targetW y := by
    intro w hw
    obtain ⟨hwWq, hgc2, _, hsq_w⟩ := Finset.mem_filter.mp hw
    obtain ⟨hIcc, hw_lt⟩ := Finset.mem_filter.mp hwWq
    set c₂ : ℤ := ((((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((w : ZMod q) - C_fix)).val : ℤ)
    set y : ZMod (h_sq ^ 2) := ((c₂ / (g : ℤ) : ℤ) : ZMod (h_sq ^ 2))
    have hy_mem : y ∈ Xsq := by
      simp only [Xsq, Finset.mem_filter, Finset.mem_univ, true_and, y, C_sq]
      have h0 : (((c₂ / (g : ℤ)) ^ 2 + 4 * (e' : ℤ) ^ 2 * σ_k * ((r₀ : ZMod q).val : ℤ) : ℤ) :
          ZMod (h_sq ^ 2)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hsq_w
      push_cast at h0 ⊢
      linear_combination h0
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨y, hy_mem, hIcc, hw_lt, ?_⟩
    have hgc2_eq : (c₂ : ZMod (g * h_sq ^ 2)) = ((g * y.val : ℕ) : ZMod (g * h_sq ^ 2)) := by
      have h1 : ((h_sq ^ 2 : ℕ) : ℤ) ∣ (c₂ / (g : ℤ)) - (y.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
            ZMod.natCast_zmod_val, sub_self]
      have h2 : ((g * h_sq ^ 2 : ℕ) : ℤ) ∣ c₂ - ((g * y.val : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        have hm : c₂ - ((g * y.val : ℕ) : ℤ) = (g : ℤ) * ((c₂ / (g : ℤ)) - (y.val : ℤ)) := by
          rw [mul_sub, Int.mul_ediv_cancel' hgc2, Nat.cast_mul]
        rw [hm]; exact mul_dvd_mul_left (g : ℤ) h1
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
      push_cast at h0 ⊢; exact sub_eq_zero.mp h0
    have hm0_eq : (w : ZMod q) = (m₀ : ZMod q) * (c₂ : ZMod q) + C_fix := by
      have hm0_mul : (m₀ : ZMod q) * ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp only [c₂, Int.cast_natCast, ZMod.natCast_zmod_val]
      calc (w : ZMod q) = ((m₀ : ZMod q) * ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q)) *
            ((w : ZMod q) - C_fix) + C_fix := by rw [hm0_mul, one_mul]; ring
        _ = _ := by ring
    have hproj := congrArg (ZMod.castHom hgh2_q (ZMod (g * h_sq ^ 2))) hm0_eq
    simp only [map_intCast, map_add, map_mul] at hproj
    rw [hproj, hgc2_eq]
  have hbi_w := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hW_sub).trans Finset.card_biUnion_le)
  rw [Nat.cast_sum] at hbi_w
  calc _ ≤ ∑ _y ∈ Xsq, (2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1) :=
        hbi_w.trans (Finset.sum_le_sum fun y _ =>
          int_interval_mod_card_le (g * h_sq ^ 2)
            (Nat.mul_pos hg_pos (Nat.one_le_pow 2 h_sq hh_pos))
            ((q : ℝ) ^ (1 / 4 : ℝ)) (le_of_lt hq14_pos) (targetW y))
    _ = (Xsq.card : ℝ) * (2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8 * (2 : ℝ) ^ q.primeFactors.card) *
          (2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hXsq_le

private lemma bad_G3c_quad_per_rest (n q : ℕ) (κ : ℝ) (hn : 3 ≤ n) (hq : 3 ≤ q) [NeZero q]
    (τ : CofactorTerm n) (k : {i : Fin n // 2 ≤ i.val})
    (e : ℕ) (he_pos : 1 ≤ e) (heE : (e : ℝ) ≤ mobiusSplit q κ)
    (hquad : τ.1 = false ∧ (τ.2 k = FactorChoice.posAlpha ∨ τ.2 k = FactorChoice.negAlpha))
    (rest : {j : Fin n // j ≠ k.1} → (ZMod q)ˣ) :
    (((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
      let s : Omega n q := fun j => if hj : j = k.1 then x else rest ⟨j, hj⟩
      distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) <
        (q : ℝ) ^ (-(3 / 4 : ℝ))).card : ℝ) ≤
    32 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
      (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (mobiusSplit q κ * (q : ℝ)) +
       2 * mobiusSplit q κ * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1)) := by
  classical
  set E := mobiusSplit q κ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hE_pos : 0 < E := Real.rpow_pos_of_pos hq_pos _
  have hq14_pos : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq_pos _
  have hk0 : k.1 ≠ finZeroOfThreeLe hn := by
    intro h; have := congrArg Fin.val h; simp [finZeroOfThreeLe] at this; have := k.2; omega
  have hk1 : k.1 ≠ finOneOfThreeLe hn := by
    intro h; have := congrArg Fin.val h; simp [finOneOfThreeLe] at this; have := k.2; omega
  set Bw : ℕ := Nat.floor ((q : ℝ) ^ (1 / 4 : ℝ)) + 1
  set Wq : Finset ℤ := (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
    |(w : ℝ)| < (q : ℝ) ^ (1 / 4 : ℝ)
  set K_e : ℝ := 32 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
    (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
     2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1))
  set si0 : (ZMod q)ˣ := rest ⟨finZeroOfThreeLe hn, hk0.symm⟩
  set si1 : (ZMod q)ˣ := rest ⟨finOneOfThreeLe hn, hk1.symm⟩
  set r₀ : (ZMod q)ˣ := si1 * si0⁻¹
  set m₀ : (ZMod q)ˣ := crtMultiplier q r₀ true
  set σ_k : ℤ := if τ.2 k = FactorChoice.posAlpha then 1 else -1
  have hσ_cases : σ_k = 1 ∨ σ_k = -1 := by simp only [σ_k]; split_ifs <;> simp
  let termRest (i : {i : Fin n // 2 ≤ i.val}) : ZMod q :=
    if hi : i = k then 0
    else
      let si : (ZMod q)ˣ := rest ⟨i.1, fun h => hi (Subtype.ext h)⟩
      let αZ : ZMod q := (m₀ * si1 * si⁻¹ : (ZMod q)ˣ)
      (match τ.2 i with
       | FactorChoice.posTheta => (m₀ : ZMod q)
       | FactorChoice.negTheta => -(m₀ : ZMod q)
       | FactorChoice.posAlpha => αZ
       | FactorChoice.negAlpha => -αZ) -
      ((m₀ * si * si0⁻¹ : (ZMod q)ˣ) : ZMod q)
  set C_fix : ZMod q := (e : ZMod q) * ∑ i : {i : Fin n // 2 ≤ i.val}, termRest i
  set Sx := (Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
    let s : Omega n q := fun j => if hj : j = k.1 then x else rest ⟨j, hj⟩
    distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) <
      (q : ℝ) ^ (-(3 / 4 : ℝ))
  let W_gh (g h_sq : ℕ) : Finset ℤ :=
    if hcond : g ∣ q ∧ g ∣ e ∧ h_sq ^ 2 ∣ (q / g) then
      let e' := e / g
      Wq.filter fun w : ℤ =>
        let c₂ : ℤ := ((((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((w : ZMod q) - C_fix)).val : ℤ)
        (g : ℤ) ∣ c₂ ∧
        Nat.Coprime (e' ^ 2 * (r₀ : ZMod q).val) h_sq ∧
        ((h_sq ^ 2 : ℕ) : ℤ) ∣
          ((c₂ / (g : ℤ)) ^ 2 + 4 * (e' : ℤ) ^ 2 * σ_k * ((r₀ : ZMod q).val : ℤ))
    else ∅
  let X_gh (g h_sq : ℕ) : Finset (ZMod q)ˣ :=
    if hcond : g ∣ q ∧ g ∣ e ∧ h_sq ^ 2 ∣ (q / g) then
      have : NeZero (q / g) := ⟨(Nat.div_pos (Nat.le_of_dvd (by omega) hcond.1)
        (Nat.pos_of_dvd_of_pos hcond.1 (by omega))).ne'⟩
      let q' := q / g
      let e' := e / g
      (W_gh g h_sq).biUnion fun w =>
        let c₂ : ℤ := ((((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((w : ZMod q) - C_fix)).val : ℤ)
        let c₂' : ℤ := c₂ / (g : ℤ)
        let c₃' : ℤ := -(e' : ℤ) * σ_k * ((r₀ : ZMod q).val : ℤ)
        if ((Finset.univ : Finset (ZMod q')).filter fun u =>
              (e' : ZMod q') * u ^ 2 + (c₂' : ZMod q') * u + (c₃' : ZMod q') = 0).card ≤
            4 * 2 ^ q'.primeFactors.card * h_sq then
          Finset.univ.filter fun x : (ZMod q)ˣ =>
            let u := ZMod.castHom (Nat.div_dvd_of_dvd hcond.1) (ZMod q') ((x * si0⁻¹ : (ZMod q)ˣ) : ZMod q)
            (e' : ZMod q') * u ^ 2 + (c₂' : ZMod q') * u + (c₃' : ZMod q') = 0
        else ∅
    else ∅
  have hSx_cover : Sx ⊆ (q.divisors ×ˢ q.divisors).biUnion fun p => X_gh p.1 p.2 := by
    intro x hx
    have hdist := (Finset.mem_filter.mp hx).2
    set s : Omega n q := fun j => if hj : j = k.1 then x else rest ⟨j, hj⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := bad_G3c_dist_to_w n q e hn hq τ s hdist
    have hs0 : s (finZeroOfThreeLe hn) = si0 := by simp [s, hk0.symm, si0]
    have hs1 : s (finOneOfThreeLe hn) = si1 := by simp [s, hk1.symm, si1]
    have hsk : s k.1 = x := by simp [s]
    set u : (ZMod q)ˣ := x * si0⁻¹
    have hquad_u : ((e : ℤ) : ZMod q) * (u : ZMod q) ^ 2 +
        (((((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((w : ZMod q) - C_fix)).val : ℤ) : ZMod q) * (u : ZMod q) +
        ((-(e : ℤ) * σ_k * ((r₀ : ZMod q).val : ℤ) : ℤ) : ZMod q) = 0 := by
      have hsum_split :
          (∑ i : {i : Fin n // 2 ≤ i.val},
            ((match τ.2 i with
              | FactorChoice.posTheta => (m₀ : ZMod q)
              | FactorChoice.negTheta => -(m₀ : ZMod q)
              | FactorChoice.posAlpha =>
                  if τ.1 then ((m₀ * s i.1 * si0⁻¹ : (ZMod q)ˣ) : ZMod q)
                  else ((m₀ * si1 * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q)
              | FactorChoice.negAlpha =>
                  -(if τ.1 then ((m₀ * s i.1 * si0⁻¹ : (ZMod q)ˣ) : ZMod q)
                    else ((m₀ * si1 * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q))) -
             ((m₀ * s i.1 * si0⁻¹ : (ZMod q)ˣ) : ZMod q))) =
          (σ_k : ZMod q) * ((m₀ * si1 * x⁻¹ : (ZMod q)ˣ) : ZMod q) -
            ((m₀ * x * si0⁻¹ : (ZMod q)ˣ) : ZMod q) +
          ∑ i : {i : Fin n // 2 ≤ i.val}, termRest i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ termRest (Finset.mem_univ k)]
        have hrest_k : termRest k = 0 := by simp [termRest]
        rw [hrest_k, zero_add]
        congr 1
        · simp only [hsk, hquad.1, Bool.false_eq_true, ↓reduceIte, σ_k]
          rcases hquad.2 with hpa | hna
          · rw [hpa]; simp
          · rw [hna]; simp
        · apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ k := (Finset.mem_erase.mp hi).1
          have hne1 : i.1 ≠ k.1 := fun h => hne (Subtype.ext h)
          simp only [termRest, hne, ↓reduceDIte, s, hne1, hquad.1, Bool.false_eq_true, ↓reduceIte]
      have hw_eq' : (e : ZMod q) *
          ((σ_k : ZMod q) * ((m₀ * si1 * x⁻¹ : (ZMod q)ˣ) : ZMod q) -
           ((m₀ * x * si0⁻¹ : (ZMod q)ˣ) : ZMod q)) = (w : ZMod q) - C_fix := by
        have h1 : (e : ZMod q) *
            ((σ_k : ZMod q) * ((m₀ * si1 * x⁻¹ : (ZMod q)ˣ) : ZMod q) -
             ((m₀ * x * si0⁻¹ : (ZMod q)ˣ) : ZMod q) +
             ∑ i : {i : Fin n // 2 ≤ i.val}, termRest i) = (w : ZMod q) := by
          rw [← hsum_split]
          simpa [hs0, hs1, m₀, r₀] using hw_eq
        simp only [C_fix]
        linear_combination h1
      have hmul_eq : ((m₀ * si1 * x⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) =
          (m₀ : ZMod q) * (r₀ : ZMod q) := by
        rw [← Units.val_mul]
        have : m₀ * si1 * x⁻¹ * u = m₀ * r₀ := by
          simp only [u, r₀]
          calc m₀ * si1 * x⁻¹ * (x * si0⁻¹) = m₀ * si1 * (x⁻¹ * x) * si0⁻¹ := by ac_rfl
            _ = m₀ * (si1 * si0⁻¹) := by rw [inv_mul_cancel, mul_one]; ac_rfl
        rw [this, Units.val_mul]
      have hm0_inv : ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (m₀ : ZMod q) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hstep := congrArg (fun z => ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * z * (u : ZMod q)) hw_eq'
      simp only [Int.cast_natCast, Int.cast_mul, Int.cast_neg, ZMod.natCast_zmod_val]
      have h1 : ((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((e : ZMod q) *
          ((σ_k : ZMod q) * ((m₀ * si1 * x⁻¹ : (ZMod q)ˣ) : ZMod q) -
           ((m₀ * x * si0⁻¹ : (ZMod q)ˣ) : ZMod q))) * (u : ZMod q) =
          (e : ZMod q) * ((σ_k : ZMod q) * (r₀ : ZMod q) - (u : ZMod q) ^ 2) := by
        have hmx : ((m₀ * x * si0⁻¹ : (ZMod q)ˣ) : ZMod q) = (m₀ : ZMod q) * (u : ZMod q) := by
          simp only [u, Units.val_mul]; ring
        calc _ = (e : ZMod q) * (((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) *
              ((σ_k : ZMod q) * (((m₀ * si1 * x⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q)) -
               ((m₀ * x * si0⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q))) := by ring
          _ = (e : ZMod q) * (((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * (m₀ : ZMod q) *
              ((σ_k : ZMod q) * (r₀ : ZMod q) - (u : ZMod q) ^ 2)) := by
              rw [hmul_eq, hmx]; ring
          _ = _ := by rw [hm0_inv, one_mul]
      rw [h1] at hstep
      linear_combination -hstep
    set c₁ : ℤ := (e : ℤ)
    set c₂ : ℤ := ((((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((w : ZMod q) - C_fix)).val : ℤ)
    set c₃ : ℤ := -(e : ℤ) * σ_k * ((r₀ : ZMod q).val : ℤ)
    set g := Nat.gcd (Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs) q
    have hg_q : g ∣ q := Nat.gcd_dvd_right _ _
    have hg_c1 : g ∣ c₁.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hg_e : g ∣ e := by simpa [c₁] using hg_c1
    have hg_c2 : g ∣ c₂.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hg_c3 : g ∣ c₃.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
    set q' := q / g
    set e' := e / g
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_q) hg_pos
    have : NeZero q' := ⟨by omega⟩
    set c₂' : ℤ := c₂ / (g : ℤ)
    set c₃' : ℤ := -(e' : ℤ) * σ_k * ((r₀ : ZMod q).val : ℤ)
    have hc₁_mul : (g : ℤ) * (e' : ℤ) = c₁ := by
      simp only [c₁, e']; exact_mod_cast Nat.mul_div_cancel' hg_e
    have hc₂_mul : (g : ℤ) * c₂' = c₂ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_c2)
    have hc₃_mul : (g : ℤ) * c₃' = c₃ := by
      simp only [c₃, c₃']
      calc (g : ℤ) * (-(e' : ℤ) * σ_k * ((r₀ : ZMod q).val : ℤ))
          = -((g : ℤ) * (e' : ℤ)) * σ_k * ((r₀ : ZMod q).val : ℤ) := by ring
        _ = -(e : ℤ) * σ_k * ((r₀ : ZMod q).val : ℤ) := by rw [hc₁_mul]
    have hcop' : Nat.gcd (Nat.gcd (Nat.gcd (e' : ℤ).natAbs c₂'.natAbs) c₃'.natAbs) q' = 1 := by
      have hnat_div : ∀ (y : ℤ), g ∣ y.natAbs → (y / (g : ℤ)).natAbs = y.natAbs / g := by
        intro y hy
        have hm := congrArg Int.natAbs (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hy))
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hm
        rw [← hm, Nat.mul_div_cancel_left _ hg_pos]
      have hc3'_eq : c₃' = c₃ / (g : ℤ) := by
        rw [← hc₃_mul, Int.mul_ediv_cancel_left _ (by positivity)]
      have he'_eq : (e' : ℤ).natAbs = c₁.natAbs / g := by
        simp only [c₁, e', Int.natAbs_natCast]
      rw [he'_eq, hnat_div c₂ hg_c2, hc3'_eq, hnat_div c₃ hg_c3]
      have hgcd_div : ∀ a b : ℕ, g ∣ a → g ∣ b → Nat.gcd (a / g) (b / g) = Nat.gcd a b / g := by
        intro a b ha hb
        have hm : g * Nat.gcd (a / g) (b / g) = Nat.gcd a b := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
        rw [← hm, Nat.mul_div_cancel_left _ hg_pos]
      rw [hgcd_div _ _ hg_c1 hg_c2, hgcd_div _ _ (Nat.dvd_gcd hg_c1 hg_c2) hg_c3]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    obtain ⟨h_sq, hsq_q', hsq_Δ', hcard_q'⟩ :=
      quad_roots_zmod_general_bound q' hq'_pos (e' : ℤ) c₂' c₃' hcop'
    have hΔ'_eq : c₂' ^ 2 - 4 * (e' : ℤ) * c₃' =
        c₂' ^ 2 + 4 * (e' : ℤ) ^ 2 * σ_k * ((r₀ : ZMod q).val : ℤ) := by
      simp only [c₃']; ring
    rw [hΔ'_eq] at hsq_Δ'
    have hcop_er : Nat.Coprime (e' ^ 2 * (r₀ : ZMod q).val) h_sq := by
      have hh_q' : h_sq ∣ q' := dvd_trans (dvd_pow_self h_sq (by decide)) hsq_q'
      have hh_q : h_sq ∣ q := dvd_trans hh_q' (Nat.div_dvd_of_dvd hg_q)
      have hcop_r : Nat.Coprime (r₀ : ZMod q).val h_sq := by
        have hunit_cop : Nat.Coprime (r₀ : ZMod q).val q := by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
          exact r₀.isUnit
        exact hunit_cop.coprime_dvd_right hh_q
      have hcop_e' : Nat.Coprime e' h_sq := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        set p := (Nat.gcd e' h_sq).minFac
        have hp : Nat.Prime p := Nat.minFac_prime hne1
        have hp_e' : p ∣ e' := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hp_h : p ∣ h_sq := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hp_q' : p ∣ q' := dvd_trans hp_h hh_q'
        have hp_c3' : p ∣ c₃'.natAbs := by
          simp only [c₃', Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_e' _) _
        have hp_c2' : p ∣ c₂'.natAbs := by
          have hp_h2 : (p : ℤ) ∣ ((h_sq ^ 2 : ℕ) : ℤ) := by
            exact_mod_cast dvd_trans hp_h (dvd_pow_self h_sq (by decide))
          have hp_Δ : (p : ℤ) ∣ c₂' ^ 2 + 4 * (e' : ℤ) ^ 2 * σ_k * ((r₀ : ZMod q).val : ℤ) :=
            dvd_trans hp_h2 hsq_Δ'
          have hp_term2 : (p : ℤ) ∣ 4 * (e' : ℤ) ^ 2 * σ_k * ((r₀ : ZMod q).val : ℤ) := by
            have hp_e2 : (p : ℤ) ∣ (e' : ℤ) ^ 2 :=
              dvd_pow (Int.natCast_dvd_natCast.mpr hp_e') (by decide)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_e2 4) _) _
          have hp_sq : (p : ℤ) ∣ c₂' ^ 2 := by simpa using dvd_sub hp_Δ hp_term2
          exact hp.dvd_of_dvd_pow (n := 2) (by
            rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Int.natAbs_sq]
            exact hp_sq)
        have hp_gcd : p ∣ Nat.gcd (Nat.gcd (Nat.gcd (e' : ℤ).natAbs c₂'.natAbs) c₃'.natAbs) q' :=
          Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (by simpa using hp_e') hp_c2') hp_c3') hp_q'
        rw [hcop'] at hp_gcd
        have := Nat.le_of_dvd (by decide) hp_gcd
        have := hp.two_le; omega
      exact (hcop_e'.pow_left 2).mul_left hcop_r
    have hcond : g ∣ q ∧ g ∣ e ∧ h_sq ^ 2 ∣ (q / g) := ⟨hg_q, hg_e, hsq_q'⟩
    have hh_q : h_sq ∣ q := dvd_trans (dvd_trans (dvd_pow_self h_sq (by decide)) hsq_q')
      (Nat.div_dvd_of_dvd hg_q)
    simp only [Finset.mem_biUnion, Finset.mem_product, Nat.mem_divisors]
    refine ⟨(g, h_sq), ⟨⟨hg_q, by omega⟩, ⟨hh_q, by omega⟩⟩, ?_⟩
    dsimp only [X_gh]
    split_ifs
    simp only [Finset.mem_biUnion]
    refine ⟨w, ?_, ?_⟩
    · dsimp only [W_gh]
      split_ifs
      simp only [Finset.mem_filter]
      exact ⟨hw_mem, Int.natCast_dvd.mpr hg_c2, hcop_er, hsq_Δ'⟩
    · split_ifs
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hqdvd : (q : ℤ) ∣ c₁ * ((u : ZMod q).val : ℤ) ^ 2 + c₂ * ((u : ZMod q).val : ℤ) + c₃ := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val]; exact hquad_u
        have hq'dvd : (q' : ℤ) ∣ (e' : ℤ) * ((u : ZMod q).val : ℤ) ^ 2 +
            c₂' * ((u : ZMod q).val : ℤ) + c₃' := by
          have hqmul : (q : ℤ) = (g : ℤ) * (q' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg_q).symm
          have hfac : c₁ * ((u : ZMod q).val : ℤ) ^ 2 + c₂ * ((u : ZMod q).val : ℤ) + c₃ =
              (g : ℤ) * ((e' : ℤ) * ((u : ZMod q).val : ℤ) ^ 2 + c₂' * ((u : ZMod q).val : ℤ) + c₃') := by
            rw [← hc₁_mul, ← hc₂_mul, ← hc₃_mul]; ring
          rw [hqmul, hfac] at hqdvd
          exact (mul_dvd_mul_iff_left (by positivity : (g : ℤ) ≠ 0)).mp hqdvd
        have h0 : (((e' : ℤ) * ((u : ZMod q).val : ℤ) ^ 2 + c₂' * ((u : ZMod q).val : ℤ) + c₃' : ℤ) : ZMod q') = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq'dvd
        have hcast : ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (u : ZMod q) =
            (((u : ZMod q).val : ℕ) : ZMod q') := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod q)]; rw [map_natCast]
        change ((e' : ZMod q') * (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (u : ZMod q)) ^ 2 +
          (c₂' : ZMod q') * (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') (u : ZMod q)) +
          (c₃' : ZMod q') = 0)
        rw [hcast]
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h0
      · rename_i hneg
        exact absurd (by simpa only [Int.cast_natCast] using hcard_q') hneg
  have hX_bound : ∀ p ∈ q.divisors ×ˢ q.divisors,
      ((X_gh p.1 p.2).card : ℝ) ≤
        32 * (4 : ℝ) ^ q.primeFactors.card * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ))) := by
    rintro ⟨g, h_sq⟩ _
    by_cases hcond : g ∣ q ∧ g ∣ e ∧ h_sq ^ 2 ∣ (q / g)
    · obtain ⟨hg_q, hg_e, hsq_q'⟩ := hcond
      set q' := q / g
      set e' := e / g
      have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_q (by omega)
      have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_q) hg_pos
      have hh_pos : 1 ≤ h_sq := by
        have hpos : 0 < h_sq ^ 2 := Nat.pos_of_dvd_of_pos hsq_q' hq'_pos
        nlinarith
      have : NeZero q' := ⟨by omega⟩
      by_cases hWne : (W_gh g h_sq).Nonempty
      · have hcond_all : g ∣ q ∧ g ∣ e ∧ h_sq ^ 2 ∣ (q / g) := ⟨hg_q, hg_e, hsq_q'⟩
        obtain ⟨w₀, hw₀⟩ := hWne
        have hcop_er : Nat.Coprime (e' ^ 2 * (r₀ : ZMod q).val) h_sq := by
          dsimp only [W_gh] at hw₀
          rw [dite_eq_left hcond_all] at hw₀
          exact (Finset.mem_filter.mp hw₀).2.2.1
        have hW_le : ((W_gh g h_sq).card : ℝ) ≤
            8 * (2 : ℝ) ^ q.primeFactors.card *
              (2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1) := by
          dsimp only [W_gh]
          rw [dite_eq_left hcond_all]
          exact bad_G3c_W_gh_card_le q g h_sq e hq hg_q hsq_q' m₀ r₀ σ_k hσ_cases C_fix hcop_er
        have hX_le_W : (X_gh g h_sq).card ≤
            (W_gh g h_sq).card * (g * (4 * 2 ^ q.primeFactors.card * h_sq)) := by
          dsimp only [X_gh]
          rw [dite_eq_left hcond_all]
          have hpf : q'.primeFactors.card ≤ q.primeFactors.card :=
            Finset.card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg_q) (by omega))
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ w ∈ W_gh g h_sq, _
              ≤ ∑ _w ∈ W_gh g h_sq, (g * (4 * 2 ^ q.primeFactors.card * h_sq)) := by
                apply Finset.sum_le_sum; intro w _
                set c₂ : ℤ := ((((m₀⁻¹ : (ZMod q)ˣ) : ZMod q) * ((w : ZMod q) - C_fix)).val : ℤ)
                set c₂' : ℤ := c₂ / (g : ℤ)
                set c₃' : ℤ := -(e' : ℤ) * σ_k * ((r₀ : ZMod q).val : ℤ)
                split_ifs with hc
                · let Pq' : ZMod q' → Prop := fun u =>
                    (e' : ZMod q') * u ^ 2 + (c₂' : ZMod q') * u + (c₃' : ZMod q') = 0
                  have hval_le :
                      ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
                        Pq' (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') ((x * si0⁻¹ : (ZMod q)ˣ) : ZMod q))).card ≤
                      ((Finset.univ : Finset (ZMod q)).filter fun u =>
                        Pq' (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') u)).card := by
                    let f : {x : (ZMod q)ˣ // Pq' (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') ((x * si0⁻¹ : (ZMod q)ˣ) : ZMod q))} →
                        {u : ZMod q // Pq' (ZMod.castHom (Nat.div_dvd_of_dvd hg_q) (ZMod q') u)} :=
                      fun ⟨x, hx⟩ => ⟨((x * si0⁻¹ : (ZMod q)ˣ) : ZMod q), hx⟩
                    have hfinj : Function.Injective f := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h =>
                      Subtype.ext (mul_right_cancel (Units.ext (congrArg Subtype.val h)))
                    have := Fintype.card_le_of_injective f hfinj
                    rwa [Fintype.card_subtype, Fintype.card_subtype] at this
                  have hlift := zmod_lift_card_le (by omega : 1 ≤ q) (Nat.div_dvd_of_dvd hg_q) Pq'
                  have hdiv_eq : q / q' = g := by
                    have := Nat.mul_div_cancel' hg_q; rw [← this, Nat.mul_div_cancel _ hq'_pos]
                  rw [hdiv_eq] at hlift
                  calc _ ≤ g * _ := hval_le.trans hlift
                    _ ≤ g * (4 * 2 ^ q'.primeFactors.card * h_sq) := Nat.mul_le_mul_left g hc
                    _ ≤ g * (4 * 2 ^ q.primeFactors.card * h_sq) :=
                        Nat.mul_le_mul_left g (Nat.mul_le_mul_right h_sq
                          (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hpf)))
                · simp
            _ = (W_gh g h_sq).card * (g * (4 * 2 ^ q.primeFactors.card * h_sq)) := by simp
        have hgh_le : (g : ℝ) * (h_sq : ℝ) ≤ Real.sqrt (E * (q : ℝ)) := by
          have hg_le_E : (g : ℝ) ≤ E :=
            le_trans (by exact_mod_cast Nat.le_of_dvd he_pos hg_e) heE
          have hgh2_le_q : (g : ℝ) * (h_sq : ℝ) ^ 2 ≤ (q : ℝ) := by
            have h1 : g * h_sq ^ 2 ≤ g * q' := Nat.mul_le_mul_left g (Nat.le_of_dvd hq'_pos hsq_q')
            rw [Nat.mul_div_cancel' hg_q] at h1
            exact_mod_cast h1
          have hsq_le : ((g : ℝ) * (h_sq : ℝ)) ^ 2 ≤ E * (q : ℝ) := by
            calc ((g : ℝ) * (h_sq : ℝ)) ^ 2 = (g : ℝ) * ((g : ℝ) * (h_sq : ℝ) ^ 2) := by ring
              _ ≤ E * (q : ℝ) := mul_le_mul hg_le_E hgh2_le_q (by positivity) (le_of_lt hE_pos)
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (g : ℝ) * (h_sq : ℝ))]
          exact Real.sqrt_le_sqrt hsq_le
        have hX_r : ((X_gh g h_sq).card : ℝ) ≤
            ((W_gh g h_sq).card : ℝ) * ((g : ℝ) * (4 * (2 : ℝ) ^ q.primeFactors.card * (h_sq : ℝ))) := by
          exact_mod_cast hX_le_W
        have h4pow : (2 : ℝ) ^ q.primeFactors.card * (2 : ℝ) ^ q.primeFactors.card =
            (4 : ℝ) ^ q.primeFactors.card := by rw [← mul_pow]; norm_num
        have hh1r : (1 : ℝ) ≤ (h_sq : ℝ) := by exact_mod_cast hh_pos
        have hprod : (2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1) *
            ((g : ℝ) * (h_sq : ℝ)) ≤ 2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) := by
          have hh0 : (h_sq : ℝ) ≠ 0 := by positivity
          have hg0 : (g : ℝ) ≠ 0 := by positivity
          have hexp : (2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1) *
              ((g : ℝ) * (h_sq : ℝ)) =
              2 * (q : ℝ) ^ (1 / 4 : ℝ) / (h_sq : ℝ) + (g : ℝ) * (h_sq : ℝ) := by
            push_cast; field_simp [hh0, hg0]
          rw [hexp]
          have hdiv : 2 * (q : ℝ) ^ (1 / 4 : ℝ) / (h_sq : ℝ) ≤ 2 * (q : ℝ) ^ (1 / 4 : ℝ) :=
            div_le_self (by positivity) hh1r
          linarith
        calc ((X_gh g h_sq).card : ℝ)
            ≤ (8 * (2 : ℝ) ^ q.primeFactors.card *
                (2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1)) *
                ((g : ℝ) * (4 * (2 : ℝ) ^ q.primeFactors.card * (h_sq : ℝ))) :=
              hX_r.trans (mul_le_mul_of_nonneg_right hW_le (by positivity))
          _ = 32 * (4 : ℝ) ^ q.primeFactors.card *
                ((2 * (q : ℝ) ^ (1 / 4 : ℝ) / ((g * h_sq ^ 2 : ℕ) : ℝ) + 1) *
                 ((g : ℝ) * (h_sq : ℝ))) := by rw [← h4pow]; ring
          _ ≤ 32 * (4 : ℝ) ^ q.primeFactors.card *
                (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
      · have hXemp : X_gh g h_sq = ∅ := by
          have hcond_all : g ∣ q ∧ g ∣ e ∧ h_sq ^ 2 ∣ (q / g) := ⟨hg_q, hg_e, hsq_q'⟩
          dsimp only [X_gh]
          rw [dite_eq_left hcond_all]
          rw [Finset.not_nonempty_iff_eq_empty.mp hWne, Finset.biUnion_empty]
        rw [hXemp, Finset.card_empty, Nat.cast_zero]; positivity
    · have hXemp : X_gh g h_sq = ∅ := by dsimp only [X_gh]; rw [dite_eq_right hcond]
      rw [hXemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hbi_x : (Sx.card : ℝ) ≤ ∑ p ∈ q.divisors ×ˢ q.divisors, ((X_gh p.1 p.2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSx_cover).trans Finset.card_biUnion_le
  calc (Sx.card : ℝ)
      ≤ ∑ _p ∈ q.divisors ×ˢ q.divisors,
          32 * (4 : ℝ) ^ q.primeFactors.card *
            (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ))) :=
        hbi_x.trans (Finset.sum_le_sum hX_bound)
    _ = 32 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
          (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]; ring
    _ ≤ K_e := by
        have hpos : 0 ≤ 32 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
            (2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1)) :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hE_pos)) (by linarith [hq14_pos]))
        simp only [K_e]; linarith

private lemma bad_G3c_card_le (n q : ℕ) (κ : ℝ) (hn : 3 ≤ n) (hq : 3 ≤ q) :
    let E := mobiusSplit q κ
    (Nat.card {s : Omega n q // ¬ CondG3c q κ hn s} : ℝ) ≤
      64 * (4 : ℝ) ^ (n - 2) * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
        (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
         2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1)) *
        (Nat.totient q : ℝ) ^ (n - 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set E := mobiusSplit q κ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hE_pos : 0 < E := Real.rpow_pos_of_pos hq_pos _
  have h4pow1 : (1 : ℝ) ≤ (4 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
  have htau1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
    have : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  have hq14_pos : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq_pos _
  -- `Fintype (CofactorTerm n)` has cardinality `2 * 4 ^ (n - 2)`.
  let eFC : FactorChoice ≃ Fin 4 :=
    { toFun := fun c => match c with
        | .posTheta => 0 | .negTheta => 1 | .posAlpha => 2 | .negAlpha => 3
      invFun := fun i => match i with
        | ⟨0, _⟩ => .posTheta | ⟨1, _⟩ => .negTheta | ⟨2, _⟩ => .posAlpha | ⟨3, _⟩ => .negAlpha
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let _ : Fintype FactorChoice := Fintype.ofEquiv (Fin 4) eFC.symm
  have hcard_FC : Fintype.card FactorChoice = 4 := by
    rw [Fintype.card_congr eFC, Fintype.card_fin]
  have hcard_sub : Fintype.card {i : Fin n // 2 ≤ i.val} = n - 2 := by
    let e : {i : Fin n // 2 ≤ i.val} ≃ Fin (n - 2) :=
      { toFun := fun i => ⟨i.1.val - 2, by have := i.1.isLt; have := i.2; omega⟩
        invFun := fun j => ⟨⟨j.val + 2, by have := j.isLt; omega⟩, by simp⟩
        left_inv := fun ⟨⟨v, hv⟩, hv2⟩ => by
          apply Subtype.ext; apply Fin.ext; dsimp only at hv2 ⊢; omega
        right_inv := fun ⟨v, hv⟩ => by
          apply Fin.ext; dsimp only; omega }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard_cof : Fintype.card (CofactorTerm n) = 2 * 4 ^ (n - 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, hcard_FC, hcard_sub]
  set K_tau : ℝ := 32 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
    (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
     2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1))
  let BadTau (τ : CofactorTerm n) : Finset (Omega n q) :=
    if τ = distinguishedTerm n then ∅
    else Finset.univ.filter fun s : Omega n q =>
      ∃ e ∈ q.divisors, (e : ℝ) ≤ E ∧
        distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) < (q : ℝ) ^ (-(3 / 4 : ℝ))
  have hsub : ((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3c q κ hn s) ⊆
      (Finset.univ : Finset (CofactorTerm n)).biUnion BadTau := by
    intro s hs
    have hs' : ¬ CondG3c q κ hn s := (Finset.mem_filter.mp hs).2
    simp only [CondG3c] at hs'
    push Not at hs'
    obtain ⟨τ, hτne, e, he_dvd, _, heE, hlt⟩ := hs'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, BadTau]
    refine ⟨τ, ?_⟩
    simp only [hτne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e, Nat.mem_divisors.mpr ⟨he_dvd, by omega⟩, heE, hlt⟩
  -- Bound each `BadTau τ` by `K_tau * φ(q)^{n - 1}`!
  have hper_tau : ∀ τ : CofactorTerm n, ((BadTau τ).card : ℝ) ≤ K_tau * (Nat.totient q : ℝ) ^ (n - 1) := by
    intro τ
    by_cases hτeq : τ = distinguishedTerm n
    · simp only [BadTau, hτeq, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    · simp only [BadTau, hτeq, ↓reduceIte]
      -- Pick index `k : {i : Fin n // 2 ≤ i.val}`:
      -- if `τ.1 = true`, pick `k` with `τ.2 k ≠ posAlpha`; if `τ.1 = false`, pick `k = ⟨2, _⟩`!
      have hex_k : ∃ k : {i : Fin n // 2 ≤ i.val},
          (τ.1 = true ∧ τ.2 k ≠ FactorChoice.posAlpha) ∨ τ.1 = false := by
        cases hτ1 : τ.1
        · exact ⟨⟨⟨2, by omega⟩, le_refl 2⟩, Or.inr rfl⟩
        · by_contra hall
          push Not at hall
          apply hτeq
          apply Prod.ext
          · exact hτ1
          · funext i
            simp only [distinguishedTerm]
            exact (hall i).1 rfl
      obtain ⟨k, hk⟩ := hex_k
      have hk0 : k.1 ≠ finZeroOfThreeLe hn := by
        intro h; have := congrArg Fin.val h; simp [finZeroOfThreeLe] at this; have := k.2; omega
      have hk1 : k.1 ≠ finOneOfThreeLe hn := by
        intro h; have := congrArg Fin.val h; simp [finOneOfThreeLe] at this; have := k.2; omega
      -- Sum over `e ∈ q.divisors` with `e ≤ E`!
      let BadE (e : ℕ) : Finset (Omega n q) :=
        if (e : ℝ) ≤ E then
          Finset.univ.filter fun s : Omega n q =>
            distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) < (q : ℝ) ^ (-(3 / 4 : ℝ))
        else ∅
      have hsub_e : ((Finset.univ : Finset (Omega n q)).filter fun s =>
            ∃ e ∈ q.divisors, (e : ℝ) ≤ E ∧
              distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) < (q : ℝ) ^ (-(3 / 4 : ℝ))) ⊆
          q.divisors.biUnion BadE := by
        intro s hs
        obtain ⟨e, he, heE, hlt⟩ := (Finset.mem_filter.mp hs).2
        simp only [Finset.mem_biUnion, BadE]
        refine ⟨e, he, ?_⟩
        simp only [heE, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      have hbi_e :
          (((Finset.univ : Finset (Omega n q)).filter fun s =>
              ∃ e ∈ q.divisors, (e : ℝ) ≤ E ∧
                distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) <
                  (q : ℝ) ^ (-(3 / 4 : ℝ))).card : ℝ) ≤
          ∑ e ∈ q.divisors, ((BadE e).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_e).trans Finset.card_biUnion_le
      apply hbi_e.trans
      -- Bound each `BadE e` by `(K_tau / τ(q)) * φ(q)^{n - 1}`!
      set K_e : ℝ := 32 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 *
        (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
         2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1))
      calc ∑ e ∈ q.divisors, ((BadE e).card : ℝ)
          ≤ ∑ _e ∈ q.divisors, K_e * (Nat.totient q : ℝ) ^ (n - 1) := by
            apply Finset.sum_le_sum
            intro e he
            have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
            have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
            by_cases heE : (e : ℝ) ≤ E
            · simp only [BadE, heE, ↓reduceIte]
              -- Fix all coordinates `≠ k.1` and bound the number of `x = s k.1` by `K_e`!
              set Bw : ℕ := Nat.floor ((q : ℝ) ^ (1 / 4 : ℝ)) + 1
              set Wq : Finset ℤ := (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                |(w : ℝ)| < (q : ℝ) ^ (1 / 4 : ℝ)
              have hWq_card : (Wq.card : ℝ) ≤ 2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1 := by
                have hc := int_interval_mod_card_le 1 (le_refl 1) ((q : ℝ) ^ (1 / 4 : ℝ))
                  (le_of_lt hq14_pos) (0 : ZMod 1)
                have heq : Wq = (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).filter fun w : ℤ =>
                    |(w : ℝ)| < (q : ℝ) ^ (1 / 4 : ℝ) ∧ (w : ZMod 1) = 0 := by
                  ext w; simp [Wq, Subsingleton.elim (w : ZMod 1) 0]
                rw [heq]
                simpa [Bw] using hc
              -- Now check whether `τ.1 = false ∧ (τ.2 k = posAlpha ∨ τ.2 k = negAlpha)` (quadratic Case 6B)
              -- OR linear (Case 6A or Case 6B with `posTheta`/`negTheta`)!
              by_cases hquad : τ.1 = false ∧ (τ.2 k = FactorChoice.posAlpha ∨ τ.2 k = FactorChoice.negAlpha)
              · -- **Quadratic Case 6B**: `e * u^2 + C' * u - e * σ_k * r₀ = 0` with `u = x * si0⁻¹`!
                have hfloor_nat :
                    ((Finset.univ : Finset (Omega n q)).filter fun s =>
                      distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) <
                        (q : ℝ) ^ (-(3 / 4 : ℝ))).card ≤
                    Nat.floor K_e * (Nat.totient q) ^ (n - 1) := by
                  apply card_omega_filter_of_coord_bound k.1 _ (Nat.floor K_e)
                  intro rest
                  exact Nat.le_floor (bad_G3c_quad_per_rest n q κ hn hq τ k e he_pos heE hquad rest)
                have hr := (Nat.cast_le (α := ℝ)).mpr hfloor_nat
                push_cast at hr
                exact hr.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
              · -- **Linear Case** (6A or 6B with `posTheta`/`negTheta`):
                -- `c * e * m₀ * si0⁻¹ * x = w - C_fix'` with `c ∈ {1, 2}` → at most `2 * e` solutions per `w ∈ Wq`!
                have hlin_nat :
                    ((Finset.univ : Finset (Omega n q)).filter fun s =>
                      distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) <
                        (q : ℝ) ^ (-(3 / 4 : ℝ))).card ≤
                    (Wq.card * (2 * e)) * (Nat.totient q) ^ (n - 1) := by
                  apply card_omega_filter_of_coord_bound k.1 _ (Wq.card * (2 * e))
                  intro rest
                  set si0 : (ZMod q)ˣ := rest ⟨finZeroOfThreeLe hn, hk0.symm⟩
                  set si1 : (ZMod q)ˣ := rest ⟨finOneOfThreeLe hn, hk1.symm⟩
                  set m₀ : (ZMod q)ˣ := crtMultiplier q (si1 * si0⁻¹) true
                  -- Determine the linear coefficient `c_coeff ∈ {1, 2}` and constant shift `c_theta` at `i = k`!
                  let c_coeff : ℕ :=
                    if τ.1 = true ∧ τ.2 k = FactorChoice.negAlpha then 2 else 1
                  let termRest (i : {i : Fin n // 2 ≤ i.val}) : ZMod q :=
                    if hi : i = k then 0
                    else
                      let si : (ZMod q)ˣ := rest ⟨i.1, fun h => hi (Subtype.ext h)⟩
                      let αZ : ZMod q :=
                        if τ.1 then (m₀ * si * si0⁻¹ : (ZMod q)ˣ) else (m₀ * si1 * si⁻¹ : (ZMod q)ˣ)
                      (match τ.2 i with
                       | FactorChoice.posTheta => (m₀ : ZMod q)
                       | FactorChoice.negTheta => -(m₀ : ZMod q)
                       | FactorChoice.posAlpha => αZ
                       | FactorChoice.negAlpha => -αZ) -
                      ((m₀ * si * si0⁻¹ : (ZMod q)ˣ) : ZMod q)
                  let thetaK : ZMod q :=
                    match τ.2 k with
                    | FactorChoice.posTheta => (m₀ : ZMod q)
                    | FactorChoice.negTheta => -(m₀ : ZMod q)
                    | _ => 0
                  set C_fix : ZMod q :=
                    (e : ZMod q) * (thetaK + ∑ i : {i : Fin n // 2 ≤ i.val}, termRest i)
                  set u_unit : (ZMod q)ˣ := m₀ * si0⁻¹
                  let Fx (w : ℤ) : Finset (ZMod q)ˣ :=
                    Finset.univ.filter fun x : (ZMod q)ˣ =>
                      (((c_coeff * e : ℕ) : ℤ) : ZMod q) * (x : ZMod q) =
                        ((u_unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (C_fix - (w : ZMod q))
                  have hsub_x :
                      ((Finset.univ : Finset (ZMod q)ˣ).filter fun x =>
                        let s : Omega n q := fun j => if hj : j = k.1 then x else rest ⟨j, hj⟩
                        distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn)) <
                          (q : ℝ) ^ (-(3 / 4 : ℝ))) ⊆ Wq.biUnion Fx := by
                    intro x hx
                    have hdist := (Finset.mem_filter.mp hx).2
                    set s : Omega n q := fun j => if hj : j = k.1 then x else rest ⟨j, hj⟩
                    obtain ⟨w, hw_mem, hw_eq⟩ := bad_G3c_dist_to_w n q e hn hq τ s hdist
                    have hs0 : s (finZeroOfThreeLe hn) = si0 := by simp [s, hk0.symm, si0]
                    have hs1 : s (finOneOfThreeLe hn) = si1 := by simp [s, hk1.symm, si1]
                    have hsk : s k.1 = x := by simp [s]
                    simp only [Finset.mem_biUnion, Fx, Finset.mem_filter, Finset.mem_univ, true_and]
                    refine ⟨w, hw_mem, ?_⟩
                    -- Show `(c_coeff * e) * u_unit * x = C_fix - w`!
                    have hsum_k :
                        (∑ i : {i : Fin n // 2 ≤ i.val},
                          ((match τ.2 i with
                            | FactorChoice.posTheta => (m₀ : ZMod q)
                            | FactorChoice.negTheta => -(m₀ : ZMod q)
                            | FactorChoice.posAlpha =>
                                if τ.1 then ((m₀ * s i.1 * si0⁻¹ : (ZMod q)ˣ) : ZMod q)
                                else ((m₀ * si1 * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q)
                            | FactorChoice.negAlpha =>
                                -(if τ.1 then ((m₀ * s i.1 * si0⁻¹ : (ZMod q)ˣ) : ZMod q)
                                  else ((m₀ * si1 * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q))) -
                           ((m₀ * s i.1 * si0⁻¹ : (ZMod q)ˣ) : ZMod q))) =
                        thetaK - (c_coeff : ZMod q) * (u_unit : ZMod q) * (x : ZMod q) +
                          ∑ i : {i : Fin n // 2 ≤ i.val}, termRest i := by
                      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
                          ← Finset.add_sum_erase _ termRest (Finset.mem_univ k)]
                      have hrest_k : termRest k = 0 := by simp [termRest]
                      rw [hrest_k, zero_add]
                      congr 1
                      · have hu_x : ((m₀ * x * si0⁻¹ : (ZMod q)ˣ) : ZMod q) =
                            (u_unit : ZMod q) * (x : ZMod q) := by
                          simp only [u_unit, Units.val_mul]; ring
                        rw [hsk, hu_x]
                        cases hτ1 : τ.1 <;> cases hτ2 : τ.2 k
                        · simp [thetaK, c_coeff, hτ1, hτ2]
                        · simp [thetaK, c_coeff, hτ1, hτ2]
                        · exfalso; exact hquad ⟨hτ1, Or.inl hτ2⟩
                        · exfalso; exact hquad ⟨hτ1, Or.inr hτ2⟩
                        · simp [thetaK, c_coeff, hτ1, hτ2]
                        · simp [thetaK, c_coeff, hτ1, hτ2]
                        · exfalso; rcases hk with ⟨_, hne⟩ | hfl
                          · exact hne hτ2
                          · rw [hτ1] at hfl; exact Bool.noConfusion hfl
                        · simp only [thetaK, c_coeff, hτ1, hτ2, ↓reduceIte, and_self, Nat.cast_ofNat]
                          ring
                      · apply Finset.sum_congr rfl
                        intro i hi
                        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
                        have hne1 : i.1 ≠ k.1 := fun h => hne (Subtype.ext h)
                        simp only [termRest, hne, ↓reduceDIte, s, hne1]
                    have hw_eq' : (e : ZMod q) * (thetaK - (c_coeff : ZMod q) * (u_unit : ZMod q) * (x : ZMod q) +
                        ∑ i : {i : Fin n // 2 ≤ i.val}, termRest i) = (w : ZMod q) := by
                      rw [← hsum_k]; simpa [hs0, hs1, m₀] using hw_eq
                    have hu_inv : ((u_unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (u_unit : ZMod q) = 1 := by
                      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
                    have hlin : (c_coeff : ZMod q) * (e : ZMod q) * (u_unit : ZMod q) * (x : ZMod q) =
                        C_fix - (w : ZMod q) := by
                      simp only [C_fix]; linear_combination -hw_eq'
                    have hmul := congrArg (((u_unit⁻¹ : (ZMod q)ˣ) : ZMod q) * ·) hlin
                    push_cast
                    calc (c_coeff : ZMod q) * (e : ZMod q) * (x : ZMod q)
                        = ((u_unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (u_unit : ZMod q) *
                            ((c_coeff : ZMod q) * (e : ZMod q) * (x : ZMod q)) := by rw [hu_inv, one_mul]
                      _ = ((u_unit⁻¹ : (ZMod q)ˣ) : ZMod q) *
                            ((c_coeff : ZMod q) * (e : ZMod q) * (u_unit : ZMod q) * (x : ZMod q)) := by ring
                      _ = ((u_unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (C_fix - (w : ZMod q)) := hmul
                  have hce_pos : 1 ≤ c_coeff * e := by
                    have hc1 : 1 ≤ c_coeff := by simp only [c_coeff]; split_ifs <;> omega
                    exact Nat.mul_pos hc1 he_pos
                  have hce_le : c_coeff * e ≤ 2 * e := by
                    have hc2 : c_coeff ≤ 2 := by simp only [c_coeff]; split_ifs <;> omega
                    exact Nat.mul_le_mul_right e hc2
                  calc _ ≤ (Wq.biUnion Fx).card := Finset.card_le_card hsub_x
                    _ ≤ ∑ w ∈ Wq, (Fx w).card := Finset.card_biUnion_le
                    _ ≤ ∑ _w ∈ Wq, (2 * e) := by
                        apply Finset.sum_le_sum; intro w _
                        exact (card_linear_zmod_units_le (by omega) ((c_coeff * e : ℕ) : ℤ) _).trans
                          ((Nat.le_of_dvd hce_pos (Nat.gcd_dvd_left _ q)).trans hce_le)
                    _ = Wq.card * (2 * e) := by simp
                have hr := (Nat.cast_le (α := ℝ)).mpr hlin_nat
                push_cast at hr
                have hle_Ke : (Wq.card : ℝ) * (2 * (e : ℝ)) ≤ K_e := by
                  have h1 : (Wq.card : ℝ) * (2 * (e : ℝ)) ≤ (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1) * (2 * E) :=
                    mul_le_mul hWq_card (by linarith) (by positivity) (by positivity)
                  have h2 : 1 ≤ 32 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 2 := by
                    nlinarith [sq_nonneg (q.divisors.card : ℝ)]
                  have h3 : 2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1) ≤
                      2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
                      2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1) := by
                    have : 0 ≤ 2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) := by positivity
                    linarith
                  have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
                  simp only [K_e]; linarith
                exact hr.trans (mul_le_mul_of_nonneg_right hle_Ke (by positivity))
            · simp only [BadE, heE, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
        _ = K_tau * (Nat.totient q : ℝ) ^ (n - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp only [K_tau, K_e]; ring
  -- Sum over all `τ : CofactorTerm n` (`2 * 4 ^ (n - 2)` terms)!
  have hbi : (((Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3c q κ hn s).card : ℝ) ≤
      ∑ τ : CofactorTerm n, ((BadTau τ).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ ∑ _τ : CofactorTerm n, K_tau * (Nat.totient q : ℝ) ^ (n - 1) :=
        hbi.trans (Finset.sum_le_sum fun τ _ => hper_tau τ)
    _ = (2 * (4 : ℝ) ^ (n - 2)) * (K_tau * (Nat.totient q : ℝ) ^ (n - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard_cof]
        push_cast; rfl
    _ = 64 * (4 : ℝ) ^ (n - 2) * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
          (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
           2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1)) *
          (Nat.totient q : ℝ) ^ (n - 1) := by simp only [K_tau]; ring

/-! ### Part 6: Assembly of Theorem 6.3 and Remark 6.4 -/

private lemma thm_6_3_hb2_aux {q : ℕ} {α κ η K_sub M D U η₀ : ℝ}
    (hq1 : 1 ≤ q) (_hκ : 0 < κ) (hsum : α + 2 * κ < 1 / 5) (hη : 0 < η)
    (hKsub1 : 1 ≤ K_sub) (hM_nn : 0 ≤ M) (hD_nn : 0 ≤ D) (hη₀_nn : 0 ≤ η₀)
    (hU1 : 1 ≤ U) (hηq_le_U : η₀ * (q : ℝ) ≤ U) (hMD_le_U : M * D ≤ U)
    (htau_q : (q.divisors.card : ℝ) ≤ K_sub * (q : ℝ) ^ (η / 20))
    (h4w_q : (4 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ (η / 20))
    (hM_q : M ≤ K_sub * (q : ℝ) ^ (η / 20))
    (hU_le : U ≤ K_sub * (q : ℝ) ^ (α + 2 * κ + η / 20))
    (hinv_phi : (1 : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ (-1 + η / 20)) :
    M * (4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
        (3 * η₀ * (q : ℝ) + 4 * M * D) + M * (2 * η₀ * (q : ℝ) + 1)) *
      (1 / (Nat.totient q : ℝ)) ≤
    (4 * 7 + 3) * K_sub ^ 10 * (q : ℝ) ^ (-(1 / 4 : ℝ) + η) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  set ε : ℝ := η / 20
  have hε_eq : ε = η / 20 := rfl
  have hε : 0 < ε := by positivity
  have hpartA : 4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
      (3 * η₀ * (q : ℝ) + 4 * M * D) ≤
      4 * 7 * K_sub ^ 5 * (q : ℝ) ^ (α + 2 * κ + 5 * ε) := by
    have hsum7 : 3 * η₀ * (q : ℝ) + 4 * M * D ≤ 7 * (K_sub * (q : ℝ) ^ (α + 2 * κ + ε)) := by
      linarith [hηq_le_U, hMD_le_U, hU_le]
    have htau3 : (q.divisors.card : ℝ) ^ 3 ≤ (K_sub * (q : ℝ) ^ ε) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) htau_q 3
    have hp1 : (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 ≤
        K_sub ^ 4 * (q : ℝ) ^ (4 * ε) := by
      have h := mul_le_mul h4w_q htau3 (by positivity) (by positivity)
      have hr : (q : ℝ) ^ ε * ((q : ℝ) ^ ε) ^ 3 = (q : ℝ) ^ (4 * ε) := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ ε) 3, ← Real.rpow_mul (le_of_lt hq_pos),
            ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
      calc _ ≤ (K_sub * (q : ℝ) ^ ε) * (K_sub * (q : ℝ) ^ ε) ^ 3 := h
        _ = K_sub ^ 4 * ((q : ℝ) ^ ε * ((q : ℝ) ^ ε) ^ 3) := by ring
        _ = _ := by rw [hr]
    have hp2 := mul_le_mul hp1 hsum7 (by positivity) (by positivity)
    have hr2 : (q : ℝ) ^ (4 * ε) * (q : ℝ) ^ (α + 2 * κ + ε) = (q : ℝ) ^ (α + 2 * κ + 5 * ε) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 4)
    calc _ ≤ 4 * (K_sub ^ 4 * (q : ℝ) ^ (4 * ε) * (7 * (K_sub * (q : ℝ) ^ (α + 2 * κ + ε)))) := by linarith [h3]
      _ = 4 * 7 * K_sub ^ 5 * ((q : ℝ) ^ (4 * ε) * (q : ℝ) ^ (α + 2 * κ + ε)) := by ring
      _ = _ := by rw [hr2]
  have hpartB : M * (2 * η₀ * (q : ℝ) + 1) ≤ 3 * K_sub ^ 5 * (q : ℝ) ^ (α + 2 * κ + 5 * ε) := by
    have h21 : 2 * η₀ * (q : ℝ) + 1 ≤ 3 * (K_sub * (q : ℝ) ^ (α + 2 * κ + ε)) := by
      have h1U : (1 : ℝ) ≤ K_sub * (q : ℝ) ^ (α + 2 * κ + ε) := le_trans hU1 hU_le
      linarith [hηq_le_U, hU_le, h1U]
    have hmul := mul_le_mul hM_q h21 (by positivity) (by positivity)
    have hr : (q : ℝ) ^ ε * (q : ℝ) ^ (α + 2 * κ + ε) = (q : ℝ) ^ (α + 2 * κ + 2 * ε) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    have hk25 : K_sub ^ 2 ≤ K_sub ^ 5 := pow_le_pow_right₀ hKsub1 (by decide)
    have hq25 : (q : ℝ) ^ (α + 2 * κ + 2 * ε) ≤ (q : ℝ) ^ (α + 2 * κ + 5 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hε])
    have hc := mul_le_mul hk25 hq25 (by positivity) (by positivity)
    calc _ ≤ K_sub * (q : ℝ) ^ ε * (3 * (K_sub * (q : ℝ) ^ (α + 2 * κ + ε))) := hmul
      _ = 3 * (K_sub ^ 2 * ((q : ℝ) ^ ε * (q : ℝ) ^ (α + 2 * κ + ε))) := by ring
      _ = 3 * (K_sub ^ 2 * (q : ℝ) ^ (α + 2 * κ + 2 * ε)) := by rw [hr]
      _ ≤ 3 * (K_sub ^ 5 * (q : ℝ) ^ (α + 2 * κ + 5 * ε)) := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = _ := by ring
  have hsumAB : 4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
        (3 * η₀ * (q : ℝ) + 4 * M * D) + M * (2 * η₀ * (q : ℝ) + 1) ≤
      (4 * 7 + 3) * K_sub ^ 5 * (q : ℝ) ^ (α + 2 * κ + 5 * ε) := by linarith [hpartA, hpartB]
  have hmulM := mul_le_mul hM_q hsumAB (by positivity) (by positivity)
  have hKbig : M * (4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
        (3 * η₀ * (q : ℝ) + 4 * M * D) + M * (2 * η₀ * (q : ℝ) + 1)) ≤
      (4 * 7 + 3) * K_sub ^ 6 * (q : ℝ) ^ (α + 2 * κ + 6 * ε) := by
    have hr : (q : ℝ) ^ ε * (q : ℝ) ^ (α + 2 * κ + 5 * ε) = (q : ℝ) ^ (α + 2 * κ + 6 * ε) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    calc _ ≤ K_sub * (q : ℝ) ^ ε * ((4 * 7 + 3) * K_sub ^ 5 * (q : ℝ) ^ (α + 2 * κ + 5 * ε)) := hmulM
      _ = (4 * 7 + 3) * K_sub ^ 6 * ((q : ℝ) ^ ε * (q : ℝ) ^ (α + 2 * κ + 5 * ε)) := by ring
      _ = _ := by rw [hr]
  have hmul_inv := mul_le_mul hKbig hinv_phi (by positivity) (by positivity)
  have hr3 : (q : ℝ) ^ (α + 2 * κ + 6 * ε) * (q : ℝ) ^ (-1 + ε) =
      (q : ℝ) ^ (-1 + α + 2 * κ + 7 * ε) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hk7 : K_sub ^ 7 ≤ K_sub ^ 10 := pow_le_pow_right₀ hKsub1 (by decide)
  have hq7 : (q : ℝ) ^ (-1 + α + 2 * κ + 7 * ε) ≤ (q : ℝ) ^ (-(1 / 4 : ℝ) + η) :=
    Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hsum, hε_eq, hη])
  calc _ ≤ (4 * 7 + 3) * K_sub ^ 6 * (q : ℝ) ^ (α + 2 * κ + 6 * ε) * (K_sub * (q : ℝ) ^ (-1 + ε)) := hmul_inv
    _ = (4 * 7 + 3) * (K_sub ^ 7 * ((q : ℝ) ^ (α + 2 * κ + 6 * ε) * (q : ℝ) ^ (-1 + ε))) := by ring
    _ = (4 * 7 + 3) * (K_sub ^ 7 * (q : ℝ) ^ (-1 + α + 2 * κ + 7 * ε)) := by rw [hr3]
    _ ≤ (4 * 7 + 3) * (K_sub ^ 10 * (q : ℝ) ^ (-(1 / 4 : ℝ) + η)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hk7 hq7 (by positivity) (by positivity)) (by norm_num)
    _ = _ := by ring

private lemma thm_6_3_hb3_aux {q : ℕ} {α κ η K_sub U Tsum : ℝ}
    (hq1 : 1 ≤ q) (hη : 0 < η) (hKsub1 : 1 ≤ K_sub) (hU_nn : 0 ≤ U)
    (htau_q : (q.divisors.card : ℝ) ≤ K_sub * (q : ℝ) ^ (η / 20))
    (h2w_q : (2 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ (η / 20))
    (hU_le : U ≤ K_sub * (q : ℝ) ^ (α + 2 * κ + η / 20))
    (hinv_phi : (1 : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ (-1 + η / 20))
    (hT2_le : (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) ≤ Tsum)
    (hT3_le : (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) ≤ Tsum) :
    (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card * (1 / (Nat.totient q : ℝ)) *
      (240 * ((q : ℝ) ^ α * U ^ 3) + 48 * (U * Real.sqrt ((q : ℝ) ^ α * U * (q : ℝ)))) ≤
    (240 + 48) * K_sub ^ 10 * Tsum := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  set ε : ℝ := η / 20
  have hε_eq : ε = η / 20 := rfl
  have hε : 0 < ε := by positivity
  have hDU3 : (q : ℝ) ^ α * U ^ 3 ≤ K_sub ^ 3 * (q : ℝ) ^ (4 * α + 6 * κ + 3 * ε) := by
    have hU3 := pow_le_pow_left₀ hU_nn hU_le 3
    have h := mul_le_mul_of_nonneg_left hU3 (Real.rpow_nonneg (le_of_lt hq_pos) α)
    have hr : (q : ℝ) ^ α * ((q : ℝ) ^ (α + 2 * κ + ε)) ^ 3 = (q : ℝ) ^ (4 * α + 6 * κ + 3 * ε) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (α + 2 * κ + ε)) 3, ← Real.rpow_mul (le_of_lt hq_pos),
          ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
    calc (q : ℝ) ^ α * U ^ 3 ≤ (q : ℝ) ^ α * (K_sub * (q : ℝ) ^ (α + 2 * κ + ε)) ^ 3 := h
      _ = K_sub ^ 3 * ((q : ℝ) ^ α * ((q : ℝ) ^ (α + 2 * κ + ε)) ^ 3) := by ring
      _ = _ := by rw [hr]
  have hUsqrt : U * Real.sqrt ((q : ℝ) ^ α * U * (q : ℝ)) ≤
      K_sub ^ 3 * (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 3 * ε) := by
    have hDUq : (q : ℝ) ^ α * U * (q : ℝ) ≤ (K_sub * (q : ℝ) ^ (1 / 2 + α + κ + ε)) ^ 2 := by
      have h1' : (q : ℝ) ^ α * U * (q : ℝ) ≤ (q : ℝ) ^ α * (K_sub * (q : ℝ) ^ (α + 2 * κ + ε)) * (q : ℝ) := by
        have := mul_le_mul_of_nonneg_left hU_le (Real.rpow_nonneg (le_of_lt hq_pos) α)
        exact mul_le_mul_of_nonneg_right this (le_of_lt hq_pos)
      have hK12 : K_sub ≤ K_sub ^ 2 := by nlinarith [hKsub1]
      have hq_eq : (q : ℝ) ^ α * (q : ℝ) ^ (α + 2 * κ + ε) * (q : ℝ) ≤
          ((q : ℝ) ^ (1 / 2 + α + κ + ε)) ^ 2 := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 + α + κ + ε)) 2,
            ← Real.rpow_mul (le_of_lt hq_pos), ← Real.rpow_add hq_pos]
        conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hq_pos]
        exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by push_cast; linarith [hε])
      have h2' := mul_le_mul hK12 hq_eq (by positivity) (by positivity)
      calc (q : ℝ) ^ α * U * (q : ℝ) ≤ K_sub * ((q : ℝ) ^ α * (q : ℝ) ^ (α + 2 * κ + ε) * (q : ℝ)) := by linarith [h1']
        _ ≤ K_sub ^ 2 * ((q : ℝ) ^ (1 / 2 + α + κ + ε)) ^ 2 := h2'
        _ = (K_sub * (q : ℝ) ^ (1 / 2 + α + κ + ε)) ^ 2 := by ring
    have hsq : Real.sqrt ((q : ℝ) ^ α * U * (q : ℝ)) ≤ K_sub * (q : ℝ) ^ (1 / 2 + α + κ + ε) := by
      calc Real.sqrt ((q : ℝ) ^ α * U * (q : ℝ))
          ≤ Real.sqrt ((K_sub * (q : ℝ) ^ (1 / 2 + α + κ + ε)) ^ 2) := Real.sqrt_le_sqrt hDUq
        _ = K_sub * (q : ℝ) ^ (1 / 2 + α + κ + ε) := Real.sqrt_sq (by positivity)
    have hmul := mul_le_mul hU_le hsq (by positivity) (by positivity)
    have hr : (q : ℝ) ^ (α + 2 * κ + ε) * (q : ℝ) ^ (1 / 2 + α + κ + ε) =
        (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 2 * ε) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    have hk23 : K_sub ^ 2 ≤ K_sub ^ 3 := pow_le_pow_right₀ hKsub1 (by decide)
    have hq23 : (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 2 * ε) ≤
        (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 3 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hε])
    calc _ ≤ K_sub ^ 2 * ((q : ℝ) ^ (α + 2 * κ + ε) * (q : ℝ) ^ (1 / 2 + α + κ + ε)) := by linarith [hmul]
      _ = K_sub ^ 2 * (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 2 * ε) := by rw [hr]
      _ ≤ K_sub ^ 3 * (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 3 * ε) :=
          mul_le_mul hk23 hq23 (by positivity) (by positivity)
  have htau2_2w : (q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
      (1 / (Nat.totient q : ℝ)) ≤ K_sub ^ 4 * (q : ℝ) ^ (-1 + 4 * ε) := by
    have ht2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htau_q 2
    have h12 := mul_le_mul ht2 h2w_q (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hinv_phi (by positivity) (by positivity)
    have hr : ((q : ℝ) ^ ε) ^ 2 * (q : ℝ) ^ ε * (q : ℝ) ^ (-1 + ε) = (q : ℝ) ^ (-1 + 4 * ε) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ ε) 2, ← Real.rpow_mul (le_of_lt hq_pos),
          ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
    calc _ ≤ (K_sub * (q : ℝ) ^ ε) ^ 2 * (K_sub * (q : ℝ) ^ ε) * (K_sub * (q : ℝ) ^ (-1 + ε)) := h123
      _ = K_sub ^ 4 * (((q : ℝ) ^ ε) ^ 2 * (q : ℝ) ^ ε * (q : ℝ) ^ (-1 + ε)) := by ring
      _ = _ := by rw [hr]
  have hbrack :
      240 * ((q : ℝ) ^ α * U ^ 3) + 48 * (U * Real.sqrt ((q : ℝ) ^ α * U * (q : ℝ))) ≤
      240 * (K_sub ^ 3 * (q : ℝ) ^ (4 * α + 6 * κ + 3 * ε)) +
      48 * (K_sub ^ 3 * (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 3 * ε)) := by
    linarith [hDU3, hUsqrt]
  have hmul := mul_le_mul htau2_2w hbrack (by positivity) (by positivity)
  have hr1 : (q : ℝ) ^ (-1 + 4 * ε) * (q : ℝ) ^ (4 * α + 6 * κ + 3 * ε) =
      (q : ℝ) ^ (-1 + 4 * α + 6 * κ + 7 * ε) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hr2 : (q : ℝ) ^ (-1 + 4 * ε) * (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 3 * ε) =
      (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + 7 * ε) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hk7 : K_sub ^ 7 ≤ K_sub ^ 10 := pow_le_pow_right₀ hKsub1 (by decide)
  have hp1 : (q : ℝ) ^ (-1 + 4 * α + 6 * κ + 7 * ε) ≤ Tsum :=
    (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hε_eq, hη])).trans hT3_le
  have hp2 : (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + 7 * ε) ≤ Tsum :=
    (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hε_eq, hη])).trans hT2_le
  have hsum_le : 240 * (q : ℝ) ^ (-1 + 4 * α + 6 * κ + 7 * ε) +
      48 * (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + 7 * ε) ≤ (240 + 48) * Tsum := by
    linarith [hp1, hp2]
  have hTsum_nn : 0 ≤ Tsum := le_trans (Real.rpow_nonneg (le_of_lt hq_pos) _) hT3_le
  have hfin := mul_le_mul hk7 hsum_le (by positivity) (by positivity)
  calc _ ≤ (K_sub ^ 4 * (q : ℝ) ^ (-1 + 4 * ε)) *
          (240 * (K_sub ^ 3 * (q : ℝ) ^ (4 * α + 6 * κ + 3 * ε)) +
           48 * (K_sub ^ 3 * (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 3 * ε))) := hmul
    _ = K_sub ^ 7 * (240 * ((q : ℝ) ^ (-1 + 4 * ε) * (q : ℝ) ^ (4 * α + 6 * κ + 3 * ε)) +
          48 * ((q : ℝ) ^ (-1 + 4 * ε) * (q : ℝ) ^ (1 / 2 + 2 * α + 3 * κ + 3 * ε))) := by ring
    _ = K_sub ^ 7 * (240 * (q : ℝ) ^ (-1 + 4 * α + 6 * κ + 7 * ε) +
          48 * (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + 7 * ε)) := by rw [hr1, hr2]
    _ ≤ K_sub ^ 10 * ((240 + 48) * Tsum) := hfin
    _ = (240 + 48) * K_sub ^ 10 * Tsum := by ring

private lemma thm_6_3_hb5_aux {q : ℕ} {α κ η K_sub Tsum : ℝ}
    (hq1 : 1 ≤ q) (hα : 0 < α) (hsum : α + 2 * κ < 1 / 5) (hη : 0 < η) (hKsub1 : 1 ≤ K_sub)
    (htau_q : (q.divisors.card : ℝ) ≤ K_sub * (q : ℝ) ^ (η / 20))
    (h4w_q : (4 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ (η / 20))
    (hinv_phi : (1 : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ (-1 + η / 20))
    (hT4_le : (q : ℝ) ^ (-(1 / 4 : ℝ) + η) ≤ Tsum) :
    (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 * (1 / (Nat.totient q : ℝ)) *
      (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (mobiusSplit q κ * (q : ℝ)) +
       2 * mobiusSplit q κ * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1)) ≤
    9 * K_sub ^ 10 * Tsum := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  set E := mobiusSplit q κ
  have hE_nn : 0 ≤ E := Real.rpow_nonneg (le_of_lt hq_pos) _
  set ε : ℝ := η / 20
  have hε_eq : ε = η / 20 := rfl
  have hbrack :
      2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
        2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1) ≤ 9 * (q : ℝ) ^ (3 / 4 : ℝ) := by
    have ha : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
    have hb : Real.sqrt (E * (q : ℝ)) ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
      have hsq : E * (q : ℝ) ≤ ((q : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
        simp only [E, mobiusSplit]
        rw [← Real.rpow_natCast ((q : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hq_pos)]
        conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hq_pos]
        exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by push_cast; linarith [hα, hsum])
      calc Real.sqrt (E * (q : ℝ)) ≤ Real.sqrt (((q : ℝ) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (q : ℝ) ^ (3 / 4 : ℝ) := Real.sqrt_sq (by positivity)
    have hc : E * (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
      simp only [E, mobiusSplit]
      rw [← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hα, hsum])
    have hd : E ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
      simp only [E, mobiusSplit]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hα, hsum])
    linarith [ha, hb, hc, hd]
  have h4tau3 : (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
      (1 / (Nat.totient q : ℝ)) ≤ K_sub ^ 5 * (q : ℝ) ^ (-1 + 5 * ε) := by
    have ht3 := pow_le_pow_left₀ (Nat.cast_nonneg _) htau_q 3
    have h12 := mul_le_mul h4w_q ht3 (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hinv_phi (by positivity) (by positivity)
    have hr : (q : ℝ) ^ ε * ((q : ℝ) ^ ε) ^ 3 * (q : ℝ) ^ (-1 + ε) = (q : ℝ) ^ (-1 + 5 * ε) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ ε) 3, ← Real.rpow_mul (le_of_lt hq_pos),
          ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
    calc _ ≤ K_sub * (q : ℝ) ^ ε * (K_sub * (q : ℝ) ^ ε) ^ 3 * (K_sub * (q : ℝ) ^ (-1 + ε)) := h123
      _ = K_sub ^ 5 * ((q : ℝ) ^ ε * ((q : ℝ) ^ ε) ^ 3 * (q : ℝ) ^ (-1 + ε)) := by ring
      _ = _ := by rw [hr]
  have hk5 : K_sub ^ 5 ≤ K_sub ^ 10 := pow_le_pow_right₀ hKsub1 (by decide)
  have hp : (q : ℝ) ^ (-(1 / 4 : ℝ) + 5 * ε) ≤ Tsum :=
    (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hε_eq, hη])).trans hT4_le
  have hr : (q : ℝ) ^ (-1 + 5 * ε) * (q : ℝ) ^ (3 / 4 : ℝ) = (q : ℝ) ^ (-(1 / 4 : ℝ) + 5 * ε) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hbrack_nn : 0 ≤ 2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
      2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1) := by positivity
  calc _ ≤ (K_sub ^ 5 * (q : ℝ) ^ (-1 + 5 * ε)) * (9 * (q : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul h4tau3 hbrack hbrack_nn (by positivity)
    _ = 9 * (K_sub ^ 5 * ((q : ℝ) ^ (-1 + 5 * ε) * (q : ℝ) ^ (3 / 4 : ℝ))) := by ring
    _ = 9 * (K_sub ^ 5 * (q : ℝ) ^ (-(1 / 4 : ℝ) + 5 * ε)) := by rw [hr]
    _ ≤ 9 * (K_sub ^ 10 * Tsum) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hk5 hp (Real.rpow_nonneg (le_of_lt hq_pos) _) (by positivity))
          (by norm_num)
    _ = 9 * K_sub ^ 10 * Tsum := by ring

private lemma thm_6_3_card_split (n q : ℕ) (α κ : ℝ) (hn : 3 ≤ n) (hq : 3 ≤ q) :
    (Nat.card {s : Omega n q // s ∉ GenericSet n q α κ hn} : ℝ) / ((Nat.totient q : ℝ) ^ n) ≤
    (Nat.card {s : Omega n q // ¬ OffDiagonal s} : ℝ) / ((Nat.totient q : ℝ) ^ n) +
    (Nat.card {s : Omega n q // ¬ CondG1 q α s} : ℝ) / ((Nat.totient q : ℝ) ^ n) +
    (Nat.card {s : Omega n q // OffDiagonal s ∧ CondG1 q α s ∧ ¬ CondG2 q α κ s} : ℝ) / ((Nat.totient q : ℝ) ^ n) +
    (Nat.card {s : Omega n q // ¬ CondG3a q α κ s} : ℝ) / ((Nat.totient q : ℝ) ^ n) +
    (Nat.card {s : Omega n q // ¬ CondG3b q s} : ℝ) / ((Nat.totient q : ℝ) ^ n) +
    (Nat.card {s : Omega n q // ¬ CondG3c q κ hn s} : ℝ) / ((Nat.totient q : ℝ) ^ n) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hphi_pos_r : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S0 := (Finset.univ : Finset (Omega n q)).filter fun s => ¬ OffDiagonal s
  set S1 := (Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG1 q α s
  set S2 := (Finset.univ : Finset (Omega n q)).filter fun s => OffDiagonal s ∧ CondG1 q α s ∧ ¬ CondG2 q α κ s
  set S3 := (Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3a q α κ s
  set S4 := (Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3b q s
  set S5 := (Finset.univ : Finset (Omega n q)).filter fun s => ¬ CondG3c q κ hn s
  have hsub : ((Finset.univ : Finset (Omega n q)).filter fun s => s ∉ GenericSet n q α κ hn) ⊆
      S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    intro s hs
    have hs' : s ∉ GenericSet n q α κ hn := (Finset.mem_filter.mp hs).2
    simp only [Finset.mem_union, S0, S1, S2, S3, S4, S5, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : OffDiagonal s
    · by_cases h1 : CondG1 q α s
      · by_cases h2 : CondG2 q α κ s
        · by_cases h3 : CondG3a q α κ s
          · by_cases h4 : CondG3b q s
            · by_cases h5 : CondG3c q κ hn s
              · exact absurd (show s ∈ GenericSet n q α κ hn from ⟨h0, h1, h2, h3, h4, h5⟩) hs'
              · right; exact h5
            · left; right; exact h4
          · left; left; right; exact h3
        · left; left; left; right; exact ⟨h0, h1, h2⟩
      · left; left; left; left; right; exact h1
    · left; left; left; left; left; exact h0
  have hnat : ((Finset.univ : Finset (Omega n q)).filter fun s => s ∉ GenericSet n q α κ hn).card ≤
      S0.card + S1.card + S2.card + S3.card + S4.card + S5.card := by
    calc _ ≤ (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5).card := Finset.card_le_card hsub
      _ ≤ (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4).card + S5.card := Finset.card_union_le _ _
      _ ≤ (S0 ∪ S1 ∪ S2 ∪ S3).card + S4.card + S5.card := by have := Finset.card_union_le (S0 ∪ S1 ∪ S2 ∪ S3) S4; omega
      _ ≤ (S0 ∪ S1 ∪ S2).card + S3.card + S4.card + S5.card := by have := Finset.card_union_le (S0 ∪ S1 ∪ S2) S3; omega
      _ ≤ (S0 ∪ S1).card + S2.card + S3.card + S4.card + S5.card := by have := Finset.card_union_le (S0 ∪ S1) S2; omega
      _ ≤ S0.card + S1.card + S2.card + S3.card + S4.card + S5.card := by have := Finset.card_union_le S0 S1; omega
  have hr : (((Finset.univ : Finset (Omega n q)).filter fun s => s ∉ GenericSet n q α κ hn).card : ℝ) ≤
      (S0.card : ℝ) + (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) + (S5.card : ℝ) := by
    exact_mod_cast hnat
  have hdiv := div_le_div_of_nonneg_right hr (pow_nonneg (le_of_lt hphi_pos_r) n)
  simpa only [add_div] using hdiv

private lemma thm_6_3_q_params {n q : ℕ} {α κ η C_log K_sub : ℝ}
    (hq3 : 3 ≤ q) (hα : 0 < α) (hκ : 0 < κ) (hsum : α + 2 * κ < 1 / 5) (hη : 0 < η)
    (hM2 : 2 ≤ fejerParam n q)
    (h10M : (10 * (fejerParam n q : ℝ)) ^ (bandCount n - 1) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ κ)
    (hq45 : (q : ℝ) ^ (4 / 5 : ℝ) ≥ 10 ^ 5)
    (hMlt : (fejerParam n q : ℝ) < (q : ℝ) ^ (4 / 5 : ℝ) / 4)
    (h6M : 6 * (fejerParam n q : ℝ) * (q : ℝ) ^ (2 / 5 : ℝ) < (q : ℝ))
    (h4w_q : (4 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ (η / 20))
    (hlog_q : Real.log (q : ℝ) ≤ C_log * (q : ℝ) ^ (η / 20))
    (hKM_le : 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * C_log + 1 ≤ K_sub) :
    let M := fejerParam n q
    let D := gcdBound q α
    let U := spikeBound n q α κ
    let L := bandLen n q α κ (bandCount n - 1)
    let η₀ : ℝ := (M : ℝ) / (L : ℝ)
    1 ≤ D ∧ 1 ≤ U ∧ 6 * D * U < (q : ℝ) ∧ 2 * (M : ℝ) * D < (q : ℝ) ∧
    1 ≤ L ∧ η₀ < 1 / 4 ∧ η₀ * (q : ℝ) ≤ U ∧
    (3 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ (η / 20) ∧
    (2 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ (η / 20) ∧
    (M : ℝ) ≤ K_sub * (q : ℝ) ^ (η / 20) ∧
    (q : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ (η / 20) ∧
    (1 : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ (-1 + η / 20) := by
  intro M D U L η₀
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hphi_pos_r : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
  set ε : ℝ := η / 20
  have hε : 0 < ε := by positivity
  have hD1 : 1 ≤ D := Real.one_le_rpow hq_ge1 (le_of_lt hα)
  have hU1 : 1 ≤ U := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hqp : (1 : ℝ) ≤ (q : ℝ) ^ (α + 2 * κ) := Real.one_le_rpow hq_ge1 (by linarith)
    simp only [U, spikeBound]; nlinarith
  have h6DU : 6 * D * U < (q : ℝ) := by
    have hmul : D * U = (M : ℝ) * (q : ℝ) ^ (2 * α + 2 * κ) := by
      simp only [D, U, gcdBound, spikeBound]
      have hpow_add : (q : ℝ) ^ α * (q : ℝ) ^ (α + 2 * κ) = (q : ℝ) ^ (2 * α + 2 * κ) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      calc (q : ℝ) ^ α * ((M : ℝ) * (q : ℝ) ^ (α + 2 * κ))
          = (M : ℝ) * ((q : ℝ) ^ α * (q : ℝ) ^ (α + 2 * κ)) := by ring
        _ = (M : ℝ) * (q : ℝ) ^ (2 * α + 2 * κ) := by rw [hpow_add]
    have hpow : (q : ℝ) ^ (2 * α + 2 * κ) ≤ (q : ℝ) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
    have h1 : 6 * (D * U) ≤ 6 * (M : ℝ) * (q : ℝ) ^ (2 / 5 : ℝ) := by
      rw [hmul]
      have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 6 * (M : ℝ))
      linarith
    linarith
  have hMDq : 2 * (M : ℝ) * D < (q : ℝ) := by
    have hM_le_U : (M : ℝ) ≤ U := by
      have hqp : (1 : ℝ) ≤ (q : ℝ) ^ (α + 2 * κ) := Real.one_le_rpow hq_ge1 (by linarith)
      simp only [U, spikeBound]; nlinarith
    nlinarith
  have hL_ge : (q : ℝ) ^ (1 - α - 2 * κ) ≤ (L : ℝ) := by
    have hreal : 2 * (q : ℝ) ^ (1 - α - 2 * κ) ≤
        (q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ (bandCount n - 1) := by
      have hden_pos : 0 < (10 * (M : ℝ)) ^ (bandCount n - 1) := by positivity
      rw [le_div_iff₀ hden_pos]
      have hmul : (q : ℝ) ^ (1 - α - 2 * κ) * (q : ℝ) ^ κ = (q : ℝ) ^ (1 - α - κ) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_left h10M (by positivity : 0 ≤ 2 * (q : ℝ) ^ (1 - α - 2 * κ))
      linarith
    have hq_big : (1 : ℝ) ≤ (q : ℝ) ^ (1 - α - 2 * κ) := Real.one_le_rpow hq_ge1 (by linarith)
    have hfl := Nat.lt_floor_add_one ((q : ℝ) ^ (1 - α - κ) / (10 * (M : ℝ)) ^ (bandCount n - 1))
    dsimp only [L, bandLen]
    linarith
  have hL_ge45 : (q : ℝ) ^ (4 / 5 : ℝ) ≤ (L : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)).trans hL_ge
  have hLpos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast h1
  have hη4 : η₀ < 1 / 4 := by
    simp only [η₀]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (L : ℝ))]
    linarith
  have hηq_le_U : η₀ * (q : ℝ) ≤ U := by
    simp only [η₀, U, spikeBound]
    have hdiv : (M : ℝ) / (L : ℝ) * (q : ℝ) ≤ (M : ℝ) / (q : ℝ) ^ (1 - α - 2 * κ) * (q : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hq_pos _) hL_ge
    have hsimp : (M : ℝ) / (q : ℝ) ^ (1 - α - 2 * κ) * (q : ℝ) = (M : ℝ) * (q : ℝ) ^ (α + 2 * κ) := by
      have hq1_eq : (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      rw [div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      conv_lhs => lhs; rw [hq1_eq]
      rw [← Real.rpow_sub hq_pos]
      congr 1; ring
    linarith
  have hqε_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow hq_ge1 (le_of_lt hε)
  have h3w_q : (3 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ ε :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 4) _).trans h4w_q
  have h2w_q : (2 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ ε :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) _).trans h4w_q
  have hM_q : (M : ℝ) ≤ K_sub * (q : ℝ) ^ ε := by
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ) from
      mul_nonneg (by positivity) (Real.log_nonneg hq_ge1))
    have h1 : (M : ℝ) ≤ 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (C_log * (q : ℝ) ^ ε) + 1 := by
      have hmul := mul_le_mul_of_nonneg_left hlog_q (by positivity : 0 ≤ 200 * Real.pi ^ 2 * (n : ℝ) ^ 2)
      dsimp only [M, fejerParam]
      linarith
    have h2 : 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (C_log * (q : ℝ) ^ ε) + 1 ≤
        (200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * C_log + 1) * (q : ℝ) ^ ε := by nlinarith
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hKM_le (by positivity))
  have hqphi_q : (q : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ ε := by
    have h1 := div_totient_le_primeFactors_add_one q hq1
    have h2 : (q.primeFactors.card : ℝ) + 1 ≤ (4 : ℝ) ^ q.primeFactors.card := by
      have hnat : q.primeFactors.card + 1 ≤ 4 ^ q.primeFactors.card := by
        induction q.primeFactors.card with
        | zero => decide
        | succ k ih =>
          have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
          omega
      exact_mod_cast hnat
    exact (h1.trans h2).trans h4w_q
  have hinv_phi : (1 : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ (-1 + ε) := by
    have h1 : (1 : ℝ) / (Nat.totient q : ℝ) = ((q : ℝ) / (Nat.totient q : ℝ)) * (q : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; field_simp [hq_pos.ne', hphi_pos_r.ne']
    have h2 := mul_le_mul_of_nonneg_right hqphi_q (Real.rpow_nonneg (le_of_lt hq_pos) (-1 : ℝ))
    have hmul : (q : ℝ) ^ ε * (q : ℝ) ^ (-1 : ℝ) = (q : ℝ) ^ (-1 + ε) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    calc (1 : ℝ) / (Nat.totient q : ℝ) = ((q : ℝ) / (Nat.totient q : ℝ)) * (q : ℝ) ^ (-1 : ℝ) := h1
      _ ≤ (K_sub * (q : ℝ) ^ ε) * (q : ℝ) ^ (-1 : ℝ) := h2
      _ = K_sub * ((q : ℝ) ^ ε * (q : ℝ) ^ (-1 : ℝ)) := by ring
      _ = K_sub * (q : ℝ) ^ (-1 + ε) := by rw [hmul]
  exact ⟨hD1, hU1, h6DU, hMDq, hLpos, hη4, hηq_le_U, h3w_q, h2w_q, hM_q, hqphi_q, hinv_phi⟩

private lemma thm_6_3_hb014 {n q : ℕ} {α η K_sub Tsum : ℝ}
    (hn : 3 ≤ n) (hq1 : 1 ≤ q) (hη : 0 < η) (hKsub1 : 1 ≤ K_sub)
    (htau_q : (q.divisors.card : ℝ) ≤ K_sub * (q : ℝ) ^ (η / 20))
    (h3w_q : (3 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ (η / 20))
    (hqphi_q : (q : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ (η / 20))
    (hinv_phi : (1 : ℝ) / (Nat.totient q : ℝ) ≤ K_sub * (q : ℝ) ^ (-1 + η / 20))
    (hT1_le : (q : ℝ) ^ (-α + η) ≤ Tsum)
    (hT4_le : (q : ℝ) ^ (-(1 / 4 : ℝ) + η) ≤ Tsum) :
    (Nat.card {s : Omega n q // ¬ OffDiagonal s} : ℝ) / ((Nat.totient q : ℝ) ^ n) ≤
      2 * (n : ℝ) ^ 2 * K_sub ^ 10 * Tsum ∧
    (Nat.card {s : Omega n q // ¬ CondG1 q α s} : ℝ) / ((Nat.totient q : ℝ) ^ n) ≤
      2 * (n : ℝ) ^ 2 * K_sub ^ 10 * Tsum ∧
    (Nat.card {s : Omega n q // ¬ CondG3b q s} : ℝ) / ((Nat.totient q : ℝ) ^ n) ≤
      16 * (n : ℝ) ^ 6 * K_sub ^ 10 * Tsum := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hphi_pos_r : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
  set ε : ℝ := η / 20
  have hε_eq : ε = η / 20 := rfl
  have hphi_cancel : ∀ X : ℝ,
      X * (Nat.totient q : ℝ) ^ (n - 1) / ((Nat.totient q : ℝ) ^ n) =
        X * (1 / (Nat.totient q : ℝ)) := by
    intro X
    have hpow : (Nat.totient q : ℝ) ^ n = (Nat.totient q : ℝ) ^ (n - 1) * (Nat.totient q : ℝ) := by
      have hs : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hs, pow_succ]
    rw [hpow]; field_simp [hphi_pos_r.ne']
  have hKsub_pow : ∀ k : ℕ, k ≤ 10 → K_sub ^ k ≤ K_sub ^ 10 := fun k hk =>
    pow_le_pow_right₀ hKsub1 hk
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Nat.card {s : Omega n q // ¬ OffDiagonal s} : ℝ) ≤
        2 * (n : ℝ) ^ 2 * (Nat.totient q : ℝ) ^ (n - 1) := by exact_mod_cast bad_diag_card_le n q hq1
    calc _ ≤ (2 * (n : ℝ) ^ 2 * (Nat.totient q : ℝ) ^ (n - 1)) / ((Nat.totient q : ℝ) ^ n) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * (1 / (Nat.totient q : ℝ)) := hphi_cancel _
      _ ≤ 2 * (n : ℝ) ^ 2 * (K_sub * (q : ℝ) ^ (-1 + ε)) := mul_le_mul_of_nonneg_left hinv_phi (by positivity)
      _ ≤ 2 * (n : ℝ) ^ 2 * (K_sub ^ 10 * Tsum) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hk := hKsub_pow 1 (by decide)
          have hp : (q : ℝ) ^ (-1 + ε) ≤ Tsum :=
            (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hε_eq, hη])).trans hT4_le
          simpa using mul_le_mul hk hp (Real.rpow_nonneg (le_of_lt hq_pos) _) (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * K_sub ^ 10 * Tsum := by ring
  · have h1 := bad_G1_card_le n q α hq1
    calc _ ≤ (2 * (n : ℝ) ^ 2 * (q.divisors.card : ℝ) * ((q : ℝ) / gcdBound q α) * (Nat.totient q : ℝ) ^ (n - 1)) /
              ((Nat.totient q : ℝ) ^ n) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * (q.divisors.card : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ)) * (q : ℝ) ^ (-α) := by
          rw [hphi_cancel, Real.rpow_neg (le_of_lt hq_pos)]
          simp only [gcdBound]; ring
      _ ≤ 2 * (n : ℝ) ^ 2 * (K_sub * (q : ℝ) ^ ε) * (K_sub * (q : ℝ) ^ ε) * (q : ℝ) ^ (-α) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hq_pos) _)
          have ha := mul_le_mul htau_q hqphi_q (by positivity) (by positivity)
          have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)
          linarith [hb]
      _ = 2 * (n : ℝ) ^ 2 * K_sub ^ 2 * (q : ℝ) ^ (-α + 2 * ε) := by
          have hr : (q : ℝ) ^ ε * (q : ℝ) ^ ε * (q : ℝ) ^ (-α) = (q : ℝ) ^ (-α + 2 * ε) := by
            rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; ring
          calc _ = 2 * (n : ℝ) ^ 2 * K_sub ^ 2 * ((q : ℝ) ^ ε * (q : ℝ) ^ ε * (q : ℝ) ^ (-α)) := by ring
            _ = _ := by rw [hr]
      _ ≤ 2 * (n : ℝ) ^ 2 * K_sub ^ 10 * Tsum := by
          have hk := hKsub_pow 2 (by decide)
          have hp : (q : ℝ) ^ (-α + 2 * ε) ≤ Tsum :=
            (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hε_eq, hη])).trans hT1_le
          have h1' := mul_le_mul hk hp (Real.rpow_nonneg (le_of_lt hq_pos) _) (by positivity)
          have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)
          linarith [h2']
  · have h1 : (Nat.card {s : Omega n q // ¬ CondG3b q s} : ℝ) ≤
        16 * (n : ℝ) ^ 6 * (3 : ℝ) ^ q.primeFactors.card * (Nat.totient q : ℝ) ^ (n - 1) := by
      exact_mod_cast bad_G3b_card_le n q hq1
    calc _ ≤ _ := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 16 * (n : ℝ) ^ 6 * ((3 : ℝ) ^ q.primeFactors.card * (1 / (Nat.totient q : ℝ))) := by
          rw [hphi_cancel]; ring
      _ ≤ 16 * (n : ℝ) ^ 6 * ((K_sub * (q : ℝ) ^ ε) * (K_sub * (q : ℝ) ^ (-1 + ε))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul h3w_q hinv_phi (by positivity) (by positivity)
      _ = 16 * (n : ℝ) ^ 6 * K_sub ^ 2 * (q : ℝ) ^ (-1 + 2 * ε) := by
          have hr : (q : ℝ) ^ ε * (q : ℝ) ^ (-1 + ε) = (q : ℝ) ^ (-1 + 2 * ε) := by
            rw [← Real.rpow_add hq_pos]; congr 1; ring
          calc _ = 16 * (n : ℝ) ^ 6 * K_sub ^ 2 * ((q : ℝ) ^ ε * (q : ℝ) ^ (-1 + ε)) := by ring
            _ = _ := by rw [hr]
      _ ≤ 16 * (n : ℝ) ^ 6 * K_sub ^ 10 * Tsum := by
          have hk := hKsub_pow 2 (by decide)
          have hp : (q : ℝ) ^ (-1 + 2 * ε) ≤ Tsum :=
            (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hε_eq, hη])).trans hT4_le
          have h1' := mul_le_mul hk hp (Real.rpow_nonneg (le_of_lt hq_pos) _) (by positivity)
          have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 16 * (n : ℝ) ^ 6)
          linarith [h2']

/-- Theorem 6.3 (uniform bad-set density bounds):
for every `n ≥ 3` and `κ > 0`, there exists `q₂ = q₂(n, κ)` uniform in `α > 0`
(`α + 2κ < 1/5`) and `η > 0` such that for every `η > 0` there exists `C > 0` with
`|Ω(n, q) \ 𝒢_n(q)| / φ(q)^n ≤ C (q^{-α+η} + q^{-1/2+2α+3κ+η} + q^{-1+4α+6κ+η} + q^{-1/4+η})`
for all `q ≥ q₂`. -/
theorem thm_6_3_bad_density_proved (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q₂ ≤ q →
      (Nat.card {s : Omega n q // s ∉ GenericSet n q α κ hn} : ℝ) /
        ((Nat.totient q : ℝ) ^ n) ≤
      C * ((q : ℝ) ^ (-α + η) +
           (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
           (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
           (q : ℝ) ^ (-(1 / 4 : ℝ) + η)) := by
  classical
  obtain ⟨q₂, hq₂3, hthresh⟩ := exists_band_ladder_threshold n hn κ hκ
  refine ⟨q₂, hq₂3, ?_⟩
  intro α hα hsum η hη
  set ε : ℝ := η / 20
  have hε : 0 < ε := by positivity
  obtain ⟨C_tau, _, htau_le⟩ := divisors_card_le_rpow ε hε
  obtain ⟨C_4w, _, h4w_le⟩ := pow_primeFactors_card_le_rpow 4 (by norm_num) ε hε
  obtain ⟨C_log, _, hlog_le⟩ := log_le_rpow_const ε hε
  set K_M : ℝ := 200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * C_log + 1
  set K_sub : ℝ := max (max C_tau C_4w) (max K_M 1)
  have hKsub1 : 1 ≤ K_sub := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC_tau_le : C_tau ≤ K_sub := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_4w_le : C_4w ≤ K_sub := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKM_le : K_M ≤ K_sub := le_trans (le_max_left _ _) (le_max_right _ _)
  set C_tot : ℝ :=
    (2 * (n : ℝ) ^ 2 +
     2 * (n : ℝ) ^ 2 +
     16 * (n : ℝ) ^ 6 +
     4 * (n : ℝ) ^ 4 * (4 * 7 + 3) +
     4 * (n : ℝ) ^ 4 * (240 + 48) +
     64 * (4 : ℝ) ^ (n - 2) * 9) * K_sub ^ 10
  refine ⟨C_tot, by positivity, ?_⟩
  intro q hq
  have hq3 : 3 ≤ q := le_trans hq₂3 hq
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hphi_pos_r : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  obtain ⟨hM2, h10M, hq45, hMlt, _, _, _, h6M⟩ := hthresh q hq
  set M := fejerParam n q
  set D := gcdBound q α
  set U := spikeBound n q α κ
  set E := mobiusSplit q κ
  set L := bandLen n q α κ (bandCount n - 1)
  set η₀ : ℝ := (M : ℝ) / (L : ℝ)
  have htau_q : (q.divisors.card : ℝ) ≤ K_sub * (q : ℝ) ^ ε :=
    (htau_le q hq1).trans (mul_le_mul_of_nonneg_right hC_tau_le (by positivity))
  have h4w_q : (4 : ℝ) ^ q.primeFactors.card ≤ K_sub * (q : ℝ) ^ ε :=
    (h4w_le q hq1).trans (mul_le_mul_of_nonneg_right hC_4w_le (by positivity))
  obtain ⟨hD1, hU1, h6DU, hMDq, hLpos, hη4, hηq_le_U, h3w_q, h2w_q, hM_q, hqphi_q, hinv_phi⟩ :=
    thm_6_3_q_params hq3 hα hκ hsum hη hM2 h10M hq45 hMlt h6M h4w_q (hlog_le (q : ℝ) hq_ge1) hKM_le
  have hcard_split := thm_6_3_card_split n q α κ hn hq3
  have hphi_cancel : ∀ X : ℝ,
      X * (Nat.totient q : ℝ) ^ (n - 1) / ((Nat.totient q : ℝ) ^ n) =
        X * (1 / (Nat.totient q : ℝ)) := by
    intro X
    have hpow : (Nat.totient q : ℝ) ^ n = (Nat.totient q : ℝ) ^ (n - 1) * (Nat.totient q : ℝ) := by
      have hs : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hs, pow_succ]
    rw [hpow]; field_simp [hphi_pos_r.ne']
  set Tsum : ℝ :=
    (q : ℝ) ^ (-α + η) +
    (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
    (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
    (q : ℝ) ^ (-(1 / 4 : ℝ) + η)
  have hT1_le : (q : ℝ) ^ (-α + η) ≤ Tsum := by
    simp only [Tsum]; linarith [Real.rpow_pos_of_pos hq_pos (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η),
      Real.rpow_pos_of_pos hq_pos (-1 + 4 * α + 6 * κ + η), Real.rpow_pos_of_pos hq_pos (-(1 / 4 : ℝ) + η)]
  have hT2_le : (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) ≤ Tsum := by
    simp only [Tsum]; linarith [Real.rpow_pos_of_pos hq_pos (-α + η),
      Real.rpow_pos_of_pos hq_pos (-1 + 4 * α + 6 * κ + η), Real.rpow_pos_of_pos hq_pos (-(1 / 4 : ℝ) + η)]
  have hT3_le : (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) ≤ Tsum := by
    simp only [Tsum]; linarith [Real.rpow_pos_of_pos hq_pos (-α + η),
      Real.rpow_pos_of_pos hq_pos (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η), Real.rpow_pos_of_pos hq_pos (-(1 / 4 : ℝ) + η)]
  have hT4_le : (q : ℝ) ^ (-(1 / 4 : ℝ) + η) ≤ Tsum := by
    simp only [Tsum]; linarith [Real.rpow_pos_of_pos hq_pos (-α + η),
      Real.rpow_pos_of_pos hq_pos (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η), Real.rpow_pos_of_pos hq_pos (-1 + 4 * α + 6 * κ + η)]
  obtain ⟨hb0, hb1, hb4⟩ := thm_6_3_hb014 hn hq1 hη hKsub1 htau_q h3w_q hqphi_q hinv_phi hT1_le hT4_le
  have hU_le : U ≤ K_sub * (q : ℝ) ^ (α + 2 * κ + ε) := by
    simp only [U, spikeBound]
    have h1' := mul_le_mul_of_nonneg_right hM_q (Real.rpow_nonneg (le_of_lt hq_pos) (α + 2 * κ))
    have hr : (q : ℝ) ^ ε * (q : ℝ) ^ (α + 2 * κ) = (q : ℝ) ^ (α + 2 * κ + ε) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    calc (M : ℝ) * (q : ℝ) ^ (α + 2 * κ) ≤ (K_sub * (q : ℝ) ^ ε) * (q : ℝ) ^ (α + 2 * κ) := h1'
      _ = K_sub * ((q : ℝ) ^ ε * (q : ℝ) ^ (α + 2 * κ)) := by ring
      _ = K_sub * (q : ℝ) ^ (α + 2 * κ + ε) := by rw [hr]
  -- (2) `Bad_G2`
  have hb2 : (Nat.card {s : Omega n q //
        OffDiagonal s ∧ CondG1 q α s ∧ ¬ CondG2 q α κ s} : ℝ) / ((Nat.totient q : ℝ) ^ n) ≤
      4 * (n : ℝ) ^ 4 * (4 * 7 + 3) * K_sub ^ 10 * Tsum := by
    have h1 := bad_G2_card_le n q α κ hn hq3 hM2 hLpos hMDq hη4
    have hMD_le_U : (M : ℝ) * D ≤ U := by
      simp only [D, U, gcdBound, spikeBound]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hκ])) (by positivity)
    have haux := thm_6_3_hb2_aux hq1 hκ hsum hη hKsub1 (Nat.cast_nonneg M) (by positivity) (by positivity)
      hU1 hηq_le_U hMD_le_U htau_q h4w_q hM_q hU_le hinv_phi
    have haux2 : (4 * 7 + 3) * K_sub ^ 10 * (q : ℝ) ^ (-(1 / 4 : ℝ) + η) ≤
        (4 * 7 + 3) * K_sub ^ 10 * Tsum :=
      mul_le_mul_of_nonneg_left hT4_le (by positivity)
    calc _ ≤ _ := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 4 * (n : ℝ) ^ 4 * ((M : ℝ) * (4 * (4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 *
            (3 * η₀ * (q : ℝ) + 4 * (M : ℝ) * D) + (M : ℝ) * (2 * η₀ * (q : ℝ) + 1)) *
            (1 / (Nat.totient q : ℝ))) := by rw [hphi_cancel]; ring
      _ ≤ 4 * (n : ℝ) ^ 4 * ((4 * 7 + 3) * K_sub ^ 10 * Tsum) :=
          mul_le_mul_of_nonneg_left (haux.trans haux2) (by positivity)
      _ = 4 * (n : ℝ) ^ 4 * (4 * 7 + 3) * K_sub ^ 10 * Tsum := by ring
  -- (3) `Bad_G3a`
  have hb3 : (Nat.card {s : Omega n q // ¬ CondG3a q α κ s} : ℝ) /
      ((Nat.totient q : ℝ) ^ n) ≤ 4 * (n : ℝ) ^ 4 * (240 + 48) * K_sub ^ 10 * Tsum := by
    have hDU : D ≤ U := by
      simp only [D, U, gcdBound, spikeBound]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hpow : (q : ℝ) ^ α ≤ (q : ℝ) ^ (α + 2 * κ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [hκ])
      calc (q : ℝ) ^ α = 1 * (q : ℝ) ^ α := (one_mul _).symm
        _ ≤ (M : ℝ) * (q : ℝ) ^ (α + 2 * κ) :=
            mul_le_mul hM1 hpow (Real.rpow_nonneg (le_of_lt hq_pos) α) (by positivity)
    have h1 := bad_G3a_card_le n q α κ hn hq3 hD1 hU1 hDU h6DU
    have haux := thm_6_3_hb3_aux hq1 hη hKsub1 (by positivity) htau_q h2w_q hU_le hinv_phi hT2_le hT3_le
    calc _ ≤ _ := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 4 * (n : ℝ) ^ 4 * ((q.divisors.card : ℝ) ^ 2 * (2 : ℝ) ^ q.primeFactors.card *
            (1 / (Nat.totient q : ℝ)) *
            (240 * ((q : ℝ) ^ α * U ^ 3) + 48 * (U * Real.sqrt ((q : ℝ) ^ α * U * (q : ℝ))))) := by
          rw [hphi_cancel]; simp only [gcdBound]; ring
      _ ≤ 4 * (n : ℝ) ^ 4 * ((240 + 48) * K_sub ^ 10 * Tsum) :=
          mul_le_mul_of_nonneg_left haux (by positivity)
      _ = 4 * (n : ℝ) ^ 4 * (240 + 48) * K_sub ^ 10 * Tsum := by ring
  -- (5) `Bad_G3c`
  have hb5 : (Nat.card {s : Omega n q // ¬ CondG3c q κ hn s} : ℝ) /
      ((Nat.totient q : ℝ) ^ n) ≤ 64 * (4 : ℝ) ^ (n - 2) * 9 * K_sub ^ 10 * Tsum := by
    have h1 := bad_G3c_card_le n q κ hn hq3
    have haux := thm_6_3_hb5_aux hq1 hα hsum hη hKsub1 htau_q h4w_q hinv_phi hT4_le
    calc _ ≤ _ := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 64 * (4 : ℝ) ^ (n - 2) *
            ((4 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ^ 3 * (1 / (Nat.totient q : ℝ)) *
             (2 * (q : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt (E * (q : ℝ)) +
              2 * E * (2 * (q : ℝ) ^ (1 / 4 : ℝ) + 1))) := by
          rw [hphi_cancel]; ring
      _ ≤ 64 * (4 : ℝ) ^ (n - 2) * (9 * K_sub ^ 10 * Tsum) :=
          mul_le_mul_of_nonneg_left haux (by positivity)
      _ = 64 * (4 : ℝ) ^ (n - 2) * 9 * K_sub ^ 10 * Tsum := by ring
  -- Sum all 6 bounds!
  have hsum_all :
      2 * (n : ℝ) ^ 2 * K_sub ^ 10 * Tsum +
      2 * (n : ℝ) ^ 2 * K_sub ^ 10 * Tsum +
      4 * (n : ℝ) ^ 4 * (4 * 7 + 3) * K_sub ^ 10 * Tsum +
      4 * (n : ℝ) ^ 4 * (240 + 48) * K_sub ^ 10 * Tsum +
      16 * (n : ℝ) ^ 6 * K_sub ^ 10 * Tsum +
      64 * (4 : ℝ) ^ (n - 2) * 9 * K_sub ^ 10 * Tsum = C_tot * Tsum := by
    simp only [C_tot]; ring
  rw [← hsum_all]
  exact hcard_split.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3) hb4) hb5)

/-- Remark 6.4 (compatibility with Lauret--Miatello--Rossetti infinite isospectral families):
for `q = r² t` (`r, t ≥ 1`), `gcd(r t, q) = r t ≥ √q`. -/
theorem rem_6_4_lmr_family_proved (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    Nat.gcd (r * t) (r ^ 2 * t) = r * t ∧
    Real.sqrt ((r ^ 2 * t : ℕ) : ℝ) ≤ ((r * t : ℕ) : ℝ) := by
  constructor
  · apply Nat.gcd_eq_left
    exact ⟨r, by ring⟩
  · rw [Real.sqrt_le_left (by positivity)]
    have hnat : r ^ 2 * t ≤ (r * t) ^ 2 := by
      have ht2 : t ≤ t ^ 2 := by nlinarith
      calc r ^ 2 * t ≤ r ^ 2 * t ^ 2 := Nat.mul_le_mul_left (r ^ 2) ht2
        _ = (r * t) ^ 2 := by ring
    exact_mod_cast hnat

end LauretLinowitz.Proofs
