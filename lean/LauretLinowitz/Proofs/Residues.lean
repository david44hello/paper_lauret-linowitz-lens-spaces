module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-!
# Section 2 Proofs: Generating Function, Pole Orders, and Simple-Pole Residues

Proves:
- `isometric_imp_isospectral`: isometric lens spaces have identical spectral generating functions.
- `eventually_pow_ne_one_nhdsWithin`: `{z : ℂ | z ^ q = 1}` is finite, so `z ^ q ≠ 1` holds on a
  punctured neighborhood of any point.
- `tendsto_laurent_at_xi`: general Laurent pole-order and leading-coefficient limit of
  `F_{L(q; s)}(z)` at any `q`-th root of unity `ξ_q^k` with `2k ≠ 0` in `ZMod q`
  (used for `z = ξ_q`, `z = ξ_q^m`, and Section 3 intermediate roots `ξ_5`, `ξ_8`, `ξ_{12}`).
- `lem_2_1_pole_order_proved`, `lem_2_1_invariants_proved`,
  `lem_2_1_simple_pole_residue_proved`, `lem_2_1_phi_eq_proved`.
- `sin_pi_bounds`, `eq_2_6_modulus_identity_proved`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz Filter Topology

/-! ### 1. Basic identities for `xi q k` -/

lemma xi_add (q : ℕ) (a b : ℤ) : xi q (a + b) = xi q a * xi q b := by
  unfold xi
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma xi_zero (q : ℕ) : xi q 0 = 1 := by
  simp [xi]

lemma xi_neg (q : ℕ) (a : ℤ) : xi q (-a) = (xi q a)⁻¹ := by
  unfold xi
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma xi_ne_zero (q : ℕ) (a : ℤ) : xi q a ≠ 0 :=
  Complex.exp_ne_zero _

lemma xi_add_mul_q (q : ℕ) (hq : q ≠ 0) (a m : ℤ) : xi q (a + m * (q : ℤ)) = xi q a := by
  rw [xi_add]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hm : xi q (m * (q : ℤ)) = 1 := by
    unfold xi
    have : 2 * ↑Real.pi * Complex.I * ↑(m * (q : ℤ)) / (q : ℂ) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      field_simp [hqC]
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [hm, mul_one]

lemma xi_eq_of_zmod_eq (q : ℕ) (hq : q ≠ 0) (a b : ℤ)
    (h : (a : ZMod q) = (b : ZMod q)) : xi q a = xi q b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  rcases h with ⟨m, hm⟩
  have ha : b = a + m * (q : ℤ) := by linarith
  rw [ha, xi_add_mul_q q hq]

lemma xi_pow_q (q : ℕ) (hq : q ≠ 0) (a : ℤ) : (xi q a) ^ q = 1 := by
  unfold xi
  rw [← Complex.exp_nat_mul]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have : (q : ℂ) * (2 * ↑Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) =
      (a : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hqC]
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma xi_eq_xi_iff (q : ℕ) (hq : 1 ≤ q) (a b : ℤ) :
    xi q a = xi q b ↔ (a : ZMod q) = (b : ZMod q) := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  constructor
  · intro h
    unfold xi at h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    rcases h with ⟨m, hm⟩
    have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have h1 : (a : ℂ) = (b : ℂ) + (m : ℂ) * (q : ℂ) := by
      apply mul_left_cancel₀ hpi
      apply mul_right_cancel₀ (inv_ne_zero hqC)
      calc (2 * ↑Real.pi * Complex.I) * (a : ℂ) * (q : ℂ)⁻¹
          = 2 * ↑Real.pi * Complex.I * (a : ℂ) / (q : ℂ) := by ring
        _ = 2 * ↑Real.pi * Complex.I * (b : ℂ) / (q : ℂ) +
              (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
        _ = (2 * ↑Real.pi * Complex.I) * ((b : ℂ) + (m : ℂ) * (q : ℂ)) * (q : ℂ)⁻¹ := by
              field_simp [hqC]
    have h2 : a = b + m * (q : ℤ) := by exact_mod_cast h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-m, ?_⟩
    linarith
  · exact xi_eq_of_zmod_eq q hq0 a b

lemma xi_add_xi_neg (q : ℕ) (a : ℤ) :
    xi q a + xi q (-a) = (2 : ℂ) * (Real.cos (2 * Real.pi * (a : ℝ) / (q : ℝ)) : ℂ) := by
  unfold xi
  have h1 : 2 * ↑Real.pi * Complex.I * (a : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : 2 * ↑Real.pi * Complex.I * ((-a : ℤ) : ℂ) / (q : ℂ) =
      -((2 * Real.pi * (a : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2]
  have hcos : (Real.cos (2 * Real.pi * (a : ℝ) / (q : ℝ)) : ℂ) =
      (Complex.exp (((2 * Real.pi * (a : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) +
       Complex.exp (-((2 * Real.pi * (a : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  linear_combination -2 * hcos

/-- Fundamental quadratic factor identity `(ξ_q^k - ξ_q^r)(ξ_q^k - ξ_q^{-r}) =
2 ξ_q^k (cos(2π k / q) - cos(2π r / q))` (eq. 2.3). -/
lemma quad_factor_at_xi (q : ℕ) (k r : ℤ) :
    (xi q k - xi q r) * (xi q k - xi q (-r)) =
      2 * xi q k * ((Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ)) -
                     Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
  have hk0 : xi q k ≠ 0 := xi_ne_zero q k
  have hprod : xi q r * xi q (-r) = 1 := by
    rw [xi_neg, mul_inv_cancel₀ (xi_ne_zero q r)]
  have hprod_k : xi q k * xi q (-k) = 1 := by
    rw [xi_neg, mul_inv_cancel₀ hk0]
  have hsum_k := xi_add_xi_neg q k
  have hsum_r := xi_add_xi_neg q r
  rw [Complex.ofReal_sub]
  calc (xi q k - xi q r) * (xi q k - xi q (-r))
      = xi q k * (xi q k + xi q (-k) - (xi q r + xi q (-r))) +
          (xi q r * xi q (-r) - xi q k * xi q (-k)) := by ring
    _ = xi q k * (xi q k + xi q (-k) - (xi q r + xi q (-r))) := by rw [hprod, hprod_k]; ring
    _ = xi q k * ((2 : ℂ) * (Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ)) : ℂ) -
                  (2 : ℂ) * (Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ)) : ℂ)) := by rw [hsum_k, hsum_r]
    _ = 2 * xi q k * ((Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ)) : ℂ) -
                      (Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ)) : ℂ)) := by ring

/-- Strict positivity of `cos(2π/q) - cos(2π r/q)` for `2 ≤ r ≤ q - 2`. -/
lemma cos_diff_pos_of_range (q r : ℕ) (hq : 3 ≤ q) (hr2 : 2 ≤ r) (hrq : r ≤ q - 2) :
    0 < Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : 2 * Real.pi / (q : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hqpos]
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      nlinarith
  by_cases hhalf : 2 * r ≤ q
  · have h2 : 2 * Real.pi * (r : ℝ) / (q : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor
      · positivity
      · rw [div_le_iff₀ hqpos]
        have : (2 * r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hhalf
        nlinarith
    have hlt : 2 * Real.pi / (q : ℝ) < 2 * Real.pi * (r : ℝ) / (q : ℝ) := by
      apply div_lt_div_of_pos_right _ hqpos
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
      nlinarith
    exact sub_pos.mpr (Real.strictAntiOn_cos h1 h2 hlt)
  · push Not at hhalf
    have hcos_sym : Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ)) =
        Real.cos (2 * Real.pi * ((q - r : ℕ) : ℝ) / (q : ℝ)) := by
      have hcast : ((q - r : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
      rw [hcast]
      have heq : 2 * Real.pi * ((q : ℝ) - (r : ℝ)) / (q : ℝ) =
          2 * Real.pi - 2 * Real.pi * (r : ℝ) / (q : ℝ) := by
        field_simp [ne_of_gt hqpos]
      rw [heq, Real.cos_two_pi_sub]
    rw [hcos_sym]
    have h2 : 2 * Real.pi * ((q - r : ℕ) : ℝ) / (q : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor
      · positivity
      · rw [div_le_iff₀ hqpos]
        have hnat : 2 * (q - r) ≤ q := by omega
        have : (2 : ℝ) * ((q - r : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnat
        nlinarith
    have hlt : 2 * Real.pi / (q : ℝ) < 2 * Real.pi * ((q - r : ℕ) : ℝ) / (q : ℝ) := by
      apply div_lt_div_of_pos_right _ hqpos
      have : (1 : ℝ) < ((q - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < q - r)
      nlinarith
    exact sub_pos.mpr (Real.strictAntiOn_cos h1 h2 hlt)

/-- For `r ∈ (ZMod q)ˣ` with `r ≠ ±1` and `q ≥ 3`, `2 ≤ r.val ≤ q - 2`. -/
lemma zmod_unit_val_range {q : ℕ} [NeZero q] (hq : 3 ≤ q) (r : (ZMod q)ˣ)
    (h1 : r ≠ 1) (hm1 : r ≠ -1) :
    2 ≤ (r : ZMod q).val ∧ (r : ZMod q).val ≤ q - 2 := by
  have hlt : (r : ZMod q).val < q := ZMod.val_lt _
  have hne0 : (r : ZMod q).val ≠ 0 := by
    intro h0
    have hr0 : (r : ZMod q) = 0 := by
      rw [← ZMod.natCast_zmod_val (r : ZMod q), h0]; simp
    have h10 : (1 : ZMod q) = 0 := by
      have := r.mul_inv
      rw [hr0, zero_mul] at this
      exact this.symm
    have hq1 : q = 1 := (ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h10.symm))
    omega
  have hne1 : (r : ZMod q).val ≠ 1 := by
    intro hv
    apply h1
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (r : ZMod q), hv]; simp
  have hneq1 : (r : ZMod q).val ≠ q - 1 := by
    intro hv
    apply hm1
    apply Units.ext
    have hadd : ((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    rw [← ZMod.natCast_zmod_val (r : ZMod q), hv]
    exact eq_neg_of_add_eq_zero_left (by simpa using hadd)
  omega

/-! ### 2. `ZMod q` indexing and Isometry implies Isospectrality -/

/-- `ZMod q`-indexed summand `T_{x, s}(z)`. -/
noncomputable def spectralTermZMod {n : ℕ} (q : ℕ) (x : ZMod q) (s : Omega n q) (z : ℂ) : ℂ :=
  ∏ j : Fin n,
    ((z - xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ)) *
     (z - xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ))))⁻¹

lemma spectralTerm_eq_zmod {n : ℕ} (q : ℕ) (hq : q ≠ 0) (h : ℕ) (s : Omega n q) (z : ℂ) :
    spectralTerm q h s z = spectralTermZMod q (h : ZMod q) s z := by
  have : NeZero q := ⟨hq⟩
  unfold spectralTerm spectralTermZMod
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : xi q ((h : ℤ) * (((s j : ZMod q).val : ℕ) : ℤ)) =
      xi q ((((h : ZMod q) * (s j : ZMod q)).val : ℕ) : ℤ) := by
    apply xi_eq_of_zmod_eq q hq
    simp
  have h2 : xi q (-((h : ℤ) * (((s j : ZMod q).val : ℕ) : ℤ))) =
      xi q (-((((h : ZMod q) * (s j : ZMod q)).val : ℕ) : ℤ)) := by
    apply xi_eq_of_zmod_eq q hq
    simp
  rw [h1, h2]

lemma spectralGenFun_eq_zmod {n : ℕ} (q : ℕ) [NeZero q] (s : Omega n q) (z : ℂ) :
    spectralGenFun q s z =
      ((1 - z ^ 2) / (q : ℂ)) * ∑ x : ZMod q, spectralTermZMod q x s z := by
  have hq : q ≠ 0 := NeZero.ne q
  unfold spectralGenFun
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => spectralTerm q k s z) q]
  refine Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    (fun k : Fin q => spectralTerm q k s z) (fun x : ZMod q => spectralTermZMod q x s z) fun k => ?_
  rw [spectralTerm_eq_zmod q hq]
  have hk : ((k : ℕ) : ZMod q) = (ZMod.finEquiv q).toEquiv k := by
    cases q with
    | zero => exact absurd rfl hq
    | succ q' =>
      exact Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  rw [hk]

/-- Isometric lens spaces have identical spectral generating functions everywhere. -/
theorem isometric_imp_isospectral {n q : ℕ} (s t : Omega n q) (hiso : Isometric s t) :
    Isospectral s t := by
  by_cases hq : q = 0
  · subst hq
    intro z _
    simp [spectralGenFun]
  have : NeZero q := ⟨hq⟩
  rcases hiso with ⟨σ, ε, c, h⟩
  intro z _
  rw [spectralGenFun_eq_zmod q s z, spectralGenFun_eq_zmod q t z]
  congr 1
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun x => x * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)
      invFun := fun x => x * (c : ZMod q)
      left_inv := fun x => by
        calc x * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)
            = x * (((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)) := mul_assoc _ _ _
          _ = x * 1 := by rw [Units.inv_mul]
          _ = x := mul_one x
      right_inv := fun x => by
        calc x * (c : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)
            = x * ((c : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) := mul_assoc _ _ _
          _ = x * 1 := by rw [Units.mul_inv]
          _ = x := mul_one x }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  unfold spectralTermZMod
  refine Fintype.prod_equiv σ _ _ fun j => ?_
  have hj : (t (σ j) : ZMod q) = ((signUnit (ε j) : (ZMod q)ˣ) : ZMod q) * (c : ZMod q) * (s j : ZMod q) := by
    simpa [Units.val_mul] using congrArg Units.val (h j)
  have hprod : e x * (t (σ j) : ZMod q) = ((signUnit (ε j) : (ZMod q)ˣ) : ZMod q) * (x * (s j : ZMod q)) := by
    dsimp [e]
    rw [hj]
    have hinv : ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q) = 1 := Units.inv_mul c
    calc x * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (((signUnit (ε j) : (ZMod q)ˣ) : ZMod q) * (c : ZMod q) * (s j : ZMod q))
        = ((signUnit (ε j) : (ZMod q)ˣ) : ZMod q) * (x * (((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)) * (s j : ZMod q)) := by ring
      _ = ((signUnit (ε j) : (ZMod q)ˣ) : ZMod q) * (x * (s j : ZMod q)) := by rw [hinv, mul_one]
  cases hε : ε j
  · -- `signUnit false = -1`: swaps the two conjugate factors
    have hneg : e x * (t (σ j) : ZMod q) = -(x * (s j : ZMod q)) := by
      rw [hprod, hε]; simp [signUnit]
    have h1 : xi q (((e x * (t (σ j) : ZMod q)).val : ℕ) : ℤ) =
        xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ)) := by
      apply xi_eq_of_zmod_eq q hq
      simp [hneg]
    have h2 : xi q (-(((e x * (t (σ j) : ZMod q)).val : ℕ) : ℤ)) =
        xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ) := by
      apply xi_eq_of_zmod_eq q hq
      simp [hneg]
    rw [h1, h2, mul_comm]
  · -- `signUnit true = +1`: factors match directly
    have hpos : e x * (t (σ j) : ZMod q) = x * (s j : ZMod q) := by
      rw [hprod, hε]; simp [signUnit]
    rw [hpos]

/-! ### 3. General Laurent Pole-Order and Leading-Coefficient Limit at `z = ξ_q^k` -/

/-- `{z : ℂ | z ^ q = 1}` is finite for `q ≥ 1`, so `z ^ q ≠ 1` holds on a punctured
neighborhood of any point `w : ℂ`. -/
lemma eventually_pow_ne_one_nhdsWithin (q : ℕ) (hq : 1 ≤ q) (w : ℂ) :
    ∀ᶠ z in nhdsWithin w {w}ᶜ, z ^ q ≠ 1 := by
  have hfin : ({z : ℂ | z ^ q = 1}).Finite := by
    let p : Polynomial ℂ := Polynomial.X ^ q - 1
    have hp : p ≠ 0 := by
      intro h0
      have hdeg : p.natDegree = q := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow q
        · simp; omega
      rw [h0] at hdeg
      simp at hdeg
      omega
    refine (Polynomial.roots p).toFinset.finite_toSet.subset ?_
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
      Polynomial.IsRoot, p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, hz, sub_self]
  have hclosed : IsClosed ({z : ℂ | z ^ q = 1} \ {w}) :=
    hfin.sdiff.isClosed
  have hopen : IsOpen ({z : ℂ | z ^ q = 1} \ {w})ᶜ := hclosed.isOpen_compl
  have hmem : w ∈ ({z : ℂ | z ^ q = 1} \ {w})ᶜ := by simp
  have hnhds : ({z : ℂ | z ^ q = 1} \ {w})ᶜ ∈ nhds w := hopen.mem_nhds hmem
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz hzw
  intro hpow
  exact hz ⟨hpow, hzw⟩

/-- Indices `j` where `x * s_j = ±k` in `ZMod q`. -/
def poleHitSet {n : ℕ} (q : ℕ) (k x : ZMod q) (s : Omega n q) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => x * (s j : ZMod q) = k ∨ x * (s j : ZMod q) = -k

/-- General Laurent limit of `(z - ξ_q^k)^M * F_{L(q; s)}(z)` as `z → ξ_q^k` (`z ≠ ξ_q^k`),
valid for ANY `k : ZMod q` with `k ≠ -k` (i.e. `2 k ≠ 0` in `ZMod q`) and ANY upper bound
`M ≥ max_x |poleHitSet q k x s|`. -/
theorem tendsto_laurent_at_xi {n : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (s : Omega n q) (k : ZMod q) (hk : k ≠ -k) (M : ℕ)
    (hM : ∀ x : ZMod q, (poleHitSet q k x s).card ≤ M) :
    Tendsto
      (fun z : ℂ => (z - xi q (k.val : ℤ)) ^ M * spectralGenFun q s z)
      (nhdsWithin (xi q (k.val : ℤ)) {xi q (k.val : ℤ)}ᶜ)
      (nhds
        (((1 - (xi q (k.val : ℤ)) ^ 2) / (q : ℂ)) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod q => (poleHitSet q k x s).card = M),
            (((xi q (k.val : ℤ) - xi q (-(k.val : ℤ))) ^ M)⁻¹ *
             ∏ i ∈ Finset.univ \ poleHitSet q k x s,
               (2 * xi q (k.val : ℤ) *
                 ((Real.cos (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) -
                   Real.cos (2 * Real.pi * ((x * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹))) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq1 : 1 ≤ q := by omega
  set w : ℂ := xi q (k.val : ℤ)
  set winv : ℂ := xi q (-(k.val : ℤ))
  have hw_ne_winv : w ≠ winv := by
    intro heq
    have hz := (xi_eq_xi_iff q hq1 (k.val : ℤ) (-(k.val : ℤ))).mp heq
    simp only [Int.cast_natCast, Int.cast_neg, ZMod.natCast_zmod_val] at hz
    exact hk hz
  -- Rewrite `(z - w)^M * F(z)` using `ZMod q` sum
  have hfun_eq : ∀ z : ℂ, (z - w) ^ M * spectralGenFun q s z =
      ((1 - z ^ 2) / (q : ℂ)) * ∑ x : ZMod q, ((z - w) ^ M * spectralTermZMod q x s z) := by
    intro z
    rw [spectralGenFun_eq_zmod q s z, mul_left_comm, Finset.mul_sum]
  simp_rw [hfun_eq]
  -- Limit of the prefactor `(1 - z^2) / q`
  have hpre : Tendsto (fun z : ℂ => (1 - z ^ 2) / (q : ℂ)) (nhdsWithin w {w}ᶜ)
      (nhds ((1 - w ^ 2) / (q : ℂ))) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    fun_prop
  -- Compute limit of each `x`-summand `(z - w)^M * spectralTermZMod q x s z`
  have hterm : ∀ x : ZMod q,
      Tendsto (fun z : ℂ => (z - w) ^ M * spectralTermZMod q x s z)
        (nhdsWithin w {w}ᶜ)
        (nhds (if (poleHitSet q k x s).card = M then
          ((w - winv) ^ M)⁻¹ *
            ∏ i ∈ Finset.univ \ poleHitSet q k x s,
              (2 * w *
                ((Real.cos (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) -
                  Real.cos (2 * Real.pi * ((x * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹
        else 0)) := by
    intro x
    set J := poleHitSet q k x s
    set Jc := Finset.univ \ J
    set m := J.card
    have hmM : m ≤ M := hM x
    -- On `z ≠ w`, factor `(z - w)^m` against the `J` product
    have hev : ∀ᶠ z in nhdsWithin w {w}ᶜ,
        (z - w) ^ M * spectralTermZMod q x s z =
        (z - w) ^ (M - m) *
          ((∏ _j ∈ J, (z - winv)⁻¹) *
           ∏ i ∈ Jc,
             ((z - xi q (((x * (s i : ZMod q)).val : ℕ) : ℤ)) *
              (z - xi q (-(((x * (s i : ZMod q)).val : ℕ) : ℤ))))⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with z hzw
      have hzw0 : z - w ≠ 0 := sub_ne_zero.mpr hzw
      unfold spectralTermZMod
      have hsplit : (∏ j : Fin n,
          ((z - xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ)) *
           (z - xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ))))⁻¹) =
          (∏ j ∈ J,
            ((z - xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ)) *
             (z - xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ))))⁻¹) *
          (∏ i ∈ Jc,
            ((z - xi q (((x * (s i : ZMod q)).val : ℕ) : ℤ)) *
             (z - xi q (-(((x * (s i : ZMod q)).val : ℕ) : ℤ))))⁻¹) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ J)]
        rw [mul_comm]
      rw [hsplit]
      have hJprod : (z - w) ^ m *
          (∏ j ∈ J,
            ((z - xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ)) *
             (z - xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ))))⁻¹) =
          ∏ _j ∈ J, (z - winv)⁻¹ := by
        have hpow : (z - w) ^ m = ∏ _j ∈ J, (z - w) := by simp [m]
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [J, poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hfac : (z - xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ)) *
            (z - xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ))) = (z - w) * (z - winv) := by
          rcases hj with hpos | hneg
          · have h1 : xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ) = w := by
              apply xi_eq_of_zmod_eq q hq0; simp [hpos]
            have h2 : xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ)) = winv := by
              apply xi_eq_of_zmod_eq q hq0; simp [hpos]
            rw [h1, h2]
          · have h1 : xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ) = winv := by
              apply xi_eq_of_zmod_eq q hq0; simp [hneg]
            have h2 : xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ)) = w := by
              apply xi_eq_of_zmod_eq q hq0; simp [hneg]
            rw [h1, h2, mul_comm]
        rw [hfac, mul_inv, ← mul_assoc, mul_inv_cancel₀ hzw0, one_mul]
      have hpowM : (z - w) ^ M = (z - w) ^ (M - m) * (z - w) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmM]
      calc (z - w) ^ M *
            ((∏ j ∈ J, ((z - xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ)) *
                (z - xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ))))⁻¹) *
             (∏ i ∈ Jc, ((z - xi q (((x * (s i : ZMod q)).val : ℕ) : ℤ)) *
                (z - xi q (-(((x * (s i : ZMod q)).val : ℕ) : ℤ))))⁻¹))
          = (z - w) ^ (M - m) *
              (((z - w) ^ m * ∏ j ∈ J, ((z - xi q (((x * (s j : ZMod q)).val : ℕ) : ℤ)) *
                  (z - xi q (-(((x * (s j : ZMod q)).val : ℕ) : ℤ))))⁻¹) *
               ∏ i ∈ Jc, ((z - xi q (((x * (s i : ZMod q)).val : ℕ) : ℤ)) *
                  (z - xi q (-(((x * (s i : ZMod q)).val : ℕ) : ℤ))))⁻¹) := by
              rw [hpowM]; ring
        _ = (z - w) ^ (M - m) *
              ((∏ _j ∈ J, (z - winv)⁻¹) *
               ∏ i ∈ Jc, ((z - xi q (((x * (s i : ZMod q)).val : ℕ) : ℤ)) *
                  (z - xi q (-(((x * (s i : ZMod q)).val : ℕ) : ℤ))))⁻¹) := by
              rw [hJprod]
    rw [tendsto_congr' hev]
    -- Limit of `∏ _j ∈ J, (z - winv)⁻¹`
    have hJlim : Tendsto (fun z : ℂ => ∏ _j ∈ J, (z - winv)⁻¹)
        (nhdsWithin w {w}ᶜ) (nhds (((w - winv) ^ m)⁻¹)) := by
      have h1 : (fun z : ℂ => ∏ _j ∈ J, (z - winv)⁻¹) = fun z => ((z - winv)⁻¹) ^ m := by
        ext z; simp [m]
      rw [h1, ← inv_pow]
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      have hsub : w - winv ≠ 0 := sub_ne_zero.mpr hw_ne_winv
      fun_prop (disch := assumption)
    -- Limit of `∏ i ∈ Jc, ...`
    have hJclim : Tendsto
        (fun z : ℂ => ∏ i ∈ Jc,
          ((z - xi q (((x * (s i : ZMod q)).val : ℕ) : ℤ)) *
           (z - xi q (-(((x * (s i : ZMod q)).val : ℕ) : ℤ))))⁻¹)
        (nhdsWithin w {w}ᶜ)
        (nhds (∏ i ∈ Jc,
          (2 * w *
            ((Real.cos (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) -
              Real.cos (2 * Real.pi * ((x * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹)) := by
      refine tendsto_finsetProd Jc fun i hi => ?_
      simp only [Jc, J, poleHitSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and, not_or] at hi
      have hne1 : w ≠ xi q (((x * (s i : ZMod q)).val : ℕ) : ℤ) := by
        intro heq
        have hz := (xi_eq_xi_iff q hq1 (k.val : ℤ) (((x * (s i : ZMod q)).val : ℕ) : ℤ)).mp heq
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
        exact hi.1 hz.symm
      have hne2 : w ≠ xi q (-(((x * (s i : ZMod q)).val : ℕ) : ℤ)) := by
        intro heq
        have hz := (xi_eq_xi_iff q hq1 (k.val : ℤ) (-(((x * (s i : ZMod q)).val : ℕ) : ℤ))).mp heq
        simp only [Int.cast_natCast, Int.cast_neg, ZMod.natCast_zmod_val] at hz
        exact hi.2 (neg_eq_iff_eq_neg.mp hz.symm)
      have hden0 : (w - xi q (((x * (s i : ZMod q)).val : ℕ) : ℤ)) *
          (w - xi q (-(((x * (s i : ZMod q)).val : ℕ) : ℤ))) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2)
      have hquad := quad_factor_at_xi q (k.val : ℤ) (((x * (s i : ZMod q)).val : ℕ) : ℤ)
      simp only [Int.cast_natCast] at hquad
      rw [← hquad]
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      fun_prop (disch := assumption)
    -- Combine with `(z - w)^(M - m)`
    by_cases hmeq : m = M
    · simp only [hmeq, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
      simpa [hmeq] using hJlim.mul hJclim
    · simp only [hmeq, ↓reduceIte]
      have hpos : 0 < M - m := Nat.sub_pos_of_lt (lt_of_le_of_ne hmM hmeq)
      have hpow0 : Tendsto (fun z : ℂ => (z - w) ^ (M - m)) (nhdsWithin w {w}ᶜ) (nhds 0) := by
        have : (0 : ℂ) = (w - w) ^ (M - m) := by simp [zero_pow (Nat.ne_of_gt hpos)]
        rw [this]
        refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
        fun_prop
      simpa using hpow0.mul (hJlim.mul hJclim)
  have hsum := tendsto_finsetSum Finset.univ (fun x _ => hterm x)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero] at hsum
  exact hpre.mul hsum

/-- Uniqueness of pole order and leading Laurent limit for isospectral lens spaces at `w = ξ_q^k`. -/
lemma isospectral_pole_limit_eq {n q : ℕ} (hq : 1 ≤ q) (s t : Omega n q) (hiso : Isospectral s t)
    (w : ℂ) (M₁ M₂ : ℕ) (L₁ L₂ : ℂ) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    (ht₁ : Tendsto (fun z : ℂ => (z - w) ^ M₁ * spectralGenFun q s z) (nhdsWithin w {w}ᶜ) (nhds L₁))
    (ht₂ : Tendsto (fun z : ℂ => (z - w) ^ M₂ * spectralGenFun q t z) (nhdsWithin w {w}ᶜ) (nhds L₂)) :
    M₁ = M₂ ∧ L₁ = L₂ := by
  have hev : ∀ᶠ z in nhdsWithin w {w}ᶜ, spectralGenFun q s z = spectralGenFun q t z := by
    filter_upwards [eventually_pow_ne_one_nhdsWithin q hq w] with z hz
    exact hiso z hz
  have ht₁' : Tendsto (fun z : ℂ => (z - w) ^ M₁ * spectralGenFun q t z)
      (nhdsWithin w {w}ᶜ) (nhds L₁) := by
    refine ht₁.congr' ?_
    filter_upwards [hev] with z hz
    rw [hz]
  have hle : ∀ {A B : ℕ} {LA LB : ℂ}, LB ≠ 0 →
      Tendsto (fun z : ℂ => (z - w) ^ A * spectralGenFun q t z) (nhdsWithin w {w}ᶜ) (nhds LA) →
      Tendsto (fun z : ℂ => (z - w) ^ B * spectralGenFun q t z) (nhdsWithin w {w}ᶜ) (nhds LB) →
      B ≤ A := by
    intro A B LA LB hLB hA hB
    by_contra hlt
    push Not at hlt
    have hpos : 0 < B - A := Nat.sub_pos_of_lt hlt
    have hpow0 : Tendsto (fun z : ℂ => (z - w) ^ (B - A)) (nhdsWithin w {w}ᶜ) (nhds 0) := by
      have : (0 : ℂ) = (w - w) ^ (B - A) := by simp [zero_pow (Nat.ne_of_gt hpos)]
      rw [this]
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      fun_prop
    have hmul := hpow0.mul hA
    rw [zero_mul] at hmul
    have hcongr : ∀ z : ℂ, (z - w) ^ (B - A) * ((z - w) ^ A * spectralGenFun q t z) =
        (z - w) ^ B * spectralGenFun q t z := by
      intro z
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    simp_rw [hcongr] at hmul
    exact hLB (tendsto_nhds_unique hB hmul)
  have hM : M₁ = M₂ := le_antisymm (hle hL₁ ht₂ ht₁') (hle hL₂ ht₁' ht₂)
  subst hM
  exact ⟨rfl, tendsto_nhds_unique ht₁' ht₂⟩

/-! ### 4. Proof of Lemma 2.1(1): Pole order `M(s)` and leading Laurent coefficient `C(s)` -/

lemma zmod_one_ne_neg_one (q : ℕ) (hq : 3 ≤ q) : (1 : ZMod q) ≠ -(1 : ZMod q) := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have h2 : (2 : ZMod q) = 0 := by
    have h11 : (1 : ZMod q) + (1 : ZMod q) = 0 := by
      have : (1 : ZMod q) + -(1 : ZMod q) = 0 := add_neg_cancel 1
      rwa [← h] at this
    simpa [one_add_one_eq_two] using h11
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma poleHitSet_one_eq_empty_of_not_unit {n q : ℕ} [NeZero q] (s : Omega n q)
    (x : ZMod q) (hx : ¬ IsUnit x) :
    poleHitSet q 1 x s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  apply hx
  rcases hj with hpos | hneg
  · exact isUnit_iff_exists_inv.mpr ⟨(s j : ZMod q), hpos⟩
  · exact isUnit_iff_exists_inv.mpr ⟨-(s j : ZMod q), by rw [mul_neg, hneg, neg_neg]⟩

lemma poleHitSet_one_card_unit {n q : ℕ} (s : Omega n q) (u : (ZMod q)ˣ) :
    (poleHitSet q 1 (u : ZMod q) s).card = coordMult s u⁻¹ := by
  unfold poleHitSet coordMult
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h)
    · left
      apply Units.ext
      calc (s j : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (s j : ZMod q)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [h, mul_one]
    · right
      apply Units.ext
      calc (s j : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (s j : ZMod q)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = -((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [h, mul_neg, mul_one]
  · rintro (h | h)
    · left
      rw [h]; exact Units.mul_inv u
    · right
      rw [h, Units.val_neg, mul_neg, Units.mul_inv u]

lemma coordMult_le_maxMult {n q : ℕ} (s : Omega n q) (a : (ZMod q)ˣ) :
    coordMult s a ≤ maxMult s := by
  by_cases h0 : coordMult s a = 0
  · rw [h0]; exact Nat.zero_le _
  · have hne : (Finset.univ.filter fun j : Fin n => s j = a ∨ s j = -a).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    rcases hne with ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have heq : coordMult s a = coordMult s (s j) := by
      unfold coordMult
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | hneg
      · rfl
      · rw [hneg, neg_neg, or_comm]
    rw [heq]
    exact Finset.le_sup (f := fun j : Fin n => coordMult s (s j)) (Finset.mem_univ j)

lemma maxMult_pos {n q : ℕ} (hn : 1 ≤ n) (s : Omega n q) : 1 ≤ maxMult s := by
  let j₀ : Fin n := ⟨0, hn⟩
  have h1 : 1 ≤ coordMult s (s j₀) := by
    unfold coordMult
    exact Finset.card_pos.mpr ⟨j₀, by simp⟩
  exact le_trans h1 (Finset.le_sup (f := fun j : Fin n => coordMult s (s j)) (Finset.mem_univ j₀))

lemma leadingLaurentCoeff_pos (n q : ℕ) [NeZero q] (hn : 1 ≤ n) (hq : 3 ≤ q) (s : Omega n q) :
    0 < leadingLaurentCoeff q s := by
  unfold leadingLaurentCoeff
  apply mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hnonempty : (Finset.univ.filter fun h : (ZMod q)ˣ => coordMult s h⁻¹ = maxMult s).Nonempty := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => coordMult s (s j)) hne
    refine ⟨(s j₀)⁻¹, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_inv]
    apply le_antisymm
    · exact coordMult_le_maxMult s (s j₀)
    · exact Finset.sup_le fun j _ => hj₀ j (Finset.mem_univ j)
  refine Finset.sum_pos (fun h _ => ?_) hnonempty
  refine Finset.prod_pos fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply inv_pos.mpr
  have ⟨hr2, hrq⟩ := zmod_unit_val_range hq (h * s i) hi.1 hi.2
  exact cos_diff_pos_of_range q ((h * s i : (ZMod q)ˣ) : ZMod q).val hq hr2 hrq

theorem lem_2_1_pole_order_proved (n q : ℕ) [NeZero q] (hn : 1 ≤ n) (hq : 3 ≤ q) (s : Omega n q) :
    Tendsto (fun z : ℂ => (z - xi q 1) ^ (maxMult s) * spectralGenFun q s z)
      (nhdsWithin (xi q 1) {xi q 1}ᶜ) (nhds (leadingLaurentComplex q s)) ∧
    leadingLaurentComplex q s ≠ 0 ∧
    0 < leadingLaurentCoeff q s := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have : Fact (1 < q) := ⟨by omega⟩
  have h1val : ((1 : ZMod q).val : ℤ) = 1 := by
    have : (1 : ZMod q).val = 1 := ZMod.val_one q
    exact_mod_cast this
  have hM : ∀ x : ZMod q, (poleHitSet q 1 x s).card ≤ maxMult s := by
    intro x
    by_cases hx : IsUnit x
    · rcases hx with ⟨u, rfl⟩
      rw [poleHitSet_one_card_unit]
      exact coordMult_le_maxMult s u⁻¹
    · rw [poleHitSet_one_eq_empty_of_not_unit s x hx]
      simp
  have hbase := tendsto_laurent_at_xi q hq s 1 (zmod_one_ne_neg_one q hq) (maxMult s) hM
  rw [h1val] at hbase
  -- Identify the limit expression with `leadingLaurentComplex q s`
  have hlim_eq :
      ((1 - (xi q 1) ^ 2) / (q : ℂ)) *
        ∑ x ∈ Finset.univ.filter (fun x : ZMod q => (poleHitSet q 1 x s).card = maxMult s),
          (((xi q 1 - xi q (-1)) ^ maxMult s)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet q 1 x s,
             (2 * xi q 1 *
               ((Real.cos (2 * Real.pi * ((1 : ZMod q).val : ℝ) / (q : ℝ)) -
                 Real.cos (2 * Real.pi * ((x * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹) =
      leadingLaurentComplex q s := by
    have hMpos : 1 ≤ maxMult s := maxMult_pos hn s
    -- Only units contribute because `maxMult s ≥ 1`
    have hsum_units :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod q => (poleHitSet q 1 x s).card = maxMult s),
          (((xi q 1 - xi q (-1)) ^ maxMult s)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet q 1 x s,
             (2 * xi q 1 *
               ((Real.cos (2 * Real.pi * ((1 : ZMod q).val : ℝ) / (q : ℝ)) -
                 Real.cos (2 * Real.pi * ((x * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹) =
        ∑ h ∈ Finset.univ.filter (fun h : (ZMod q)ˣ => coordMult s h⁻¹ = maxMult s),
          (((xi q 1 - xi q (-1)) ^ maxMult s)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet q 1 (h : ZMod q) s,
             (2 * xi q 1 *
               ((Real.cos (2 * Real.pi * ((1 : ZMod q).val : ℝ) / (q : ℝ)) -
                 Real.cos (2 * Real.pi * (((h * s i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹) := by
      refine Finset.sum_bij (fun (h : (ZMod q)ˣ) _ => (h : ZMod q)) ?_ ?_ ?_ ?_ |>.symm
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        rw [poleHitSet_one_card_unit]
        exact hh
      · intro h₁ _ h₂ _ heq
        exact Units.ext heq
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxu : IsUnit x := by
          by_contra hnu
          rw [poleHitSet_one_eq_empty_of_not_unit s x hnu] at hx
          simp at hx
          omega
        rcases hxu with ⟨u, rfl⟩
        refine ⟨u, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← poleHitSet_one_card_unit]
        exact hx
      · intro h _
        rfl
    rw [hsum_units]
    have h1valR : ((1 : ZMod q).val : ℝ) = 1 := by
      have : (1 : ZMod q).val = 1 := ZMod.val_one q
      exact_mod_cast this
    simp_rw [h1valR, mul_one]
    -- Factor out `((xi q 1 - xi q (-1))^M * (2 * xi q 1)^(n - M))⁻¹` from each summand
    have hterm_eq : ∀ h ∈ Finset.univ.filter (fun h : (ZMod q)ˣ => coordMult s h⁻¹ = maxMult s),
        (((xi q 1 - xi q (-1)) ^ maxMult s)⁻¹ *
         ∏ i ∈ Finset.univ \ poleHitSet q 1 (h : ZMod q) s,
           (2 * xi q 1 *
             ((Real.cos (2 * Real.pi / (q : ℝ)) -
               Real.cos (2 * Real.pi * (((h * s i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹) =
        (((xi q 1 - xi q (-1)) ^ maxMult s * (2 * xi q 1) ^ (n - maxMult s))⁻¹) *
        ((∏ i ∈ Finset.univ.filter (fun j : Fin n => h * s j ≠ 1 ∧ h * s j ≠ -1),
          (Real.cos (2 * Real.pi / (q : ℝ)) -
           Real.cos (2 * Real.pi * (((h * s i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹ : ℝ) : ℂ) := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      have hset : Finset.univ \ poleHitSet q 1 (h : ZMod q) s =
          Finset.univ.filter (fun j : Fin n => h * s j ≠ 1 ∧ h * s j ≠ -1) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, poleHitSet, Finset.mem_filter, true_and,
          not_or]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun heq => h1 (by simpa [Units.val_mul] using congrArg Units.val heq),
                 fun heq => h2 (by simpa [Units.val_mul] using congrArg Units.val heq)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun heq => h1 (Units.ext heq), fun heq => h2 (Units.ext heq)⟩
      have hcard : (Finset.univ \ poleHitSet q 1 (h : ZMod q) s).card = n - maxMult s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          poleHitSet_one_card_unit, hh]
      simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard, inv_pow, hset]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    unfold leadingLaurentComplex leadingLaurentCoeff
    push_cast
    ring
  rw [hlim_eq] at hbase
  have hCpos : 0 < leadingLaurentCoeff q s := leadingLaurentCoeff_pos n q hn hq s
  have hLne : leadingLaurentComplex q s ≠ 0 := by
    unfold leadingLaurentComplex
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have h1xi : 1 - (xi q 1) ^ 2 ≠ 0 := by
      intro h0
      have hsq : xi q 1 = xi q (-1) := by
        have hsq1 : (xi q 1) ^ 2 = 1 := sub_eq_zero.mp h0 |>.symm
        calc xi q 1 = (xi q 1) ^ 2 * (xi q 1)⁻¹ := by
              rw [sq, mul_assoc, mul_inv_cancel₀ (xi_ne_zero q 1), mul_one]
          _ = 1 * (xi q 1)⁻¹ := by rw [hsq1]
          _ = xi q (-1) := by rw [one_mul, xi_neg]
      have hz := (xi_eq_xi_iff q (by omega) 1 (-1)).mp hsq
      simp only [Int.cast_one, Int.cast_neg] at hz
      exact zmod_one_ne_neg_one q hq hz
    have hsub : xi q 1 - xi q (-1) ≠ 0 := by
      intro h0
      have hz := (xi_eq_xi_iff q (by omega) 1 (-1)).mp (sub_eq_zero.mp h0)
      simp only [Int.cast_one, Int.cast_neg] at hz
      exact zmod_one_ne_neg_one q hq hz
    have h2xi : 2 * xi q 1 ≠ 0 := mul_ne_zero two_ne_zero (xi_ne_zero q 1)
    have hCne : (2 : ℂ) * (leadingLaurentCoeff q s : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hCpos))
    exact mul_ne_zero
      (div_ne_zero h1xi (mul_ne_zero (mul_ne_zero hqC (pow_ne_zero _ hsub)) (pow_ne_zero _ h2xi)))
      hCne
  exact ⟨hbase, hLne, hCpos⟩

lemma offDiagonal_iff_maxMult_eq_one {n q : ℕ} (hn : 1 ≤ n) (s : Omega n q) :
    OffDiagonal s ↔ maxMult s = 1 := by
  constructor
  · intro hoff
    apply le_antisymm _ (maxMult_pos hn s)
    apply Finset.sup_le
    intro j _
    unfold coordMult
    have hsub : Finset.univ.filter (fun k : Fin n => s k = s j ∨ s k = -s j) ⊆ {j} := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_singleton]
      by_contra hkj
      rcases hk with h1 | h2
      · exact (hoff k j hkj).1 h1
      · exact (hoff k j hkj).2 h2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · intro hM i j hij
    have hle : coordMult s (s j) ≤ 1 := by
      rw [← hM]
      exact Finset.le_sup (f := fun k : Fin n => coordMult s (s k)) (Finset.mem_univ j)
    constructor <;> intro heq
    · have h2 : 2 ≤ coordMult s (s j) := by
        unfold coordMult
        have hsub : ({i, j} : Finset (Fin n)) ⊆
            Finset.univ.filter (fun k : Fin n => s k = s j ∨ s k = -s j) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl
          · exact Or.inl heq
          · exact Or.inl rfl
        calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
    · have h2 : 2 ≤ coordMult s (s j) := by
        unfold coordMult
        have hsub : ({i, j} : Finset (Fin n)) ⊆
            Finset.univ.filter (fun k : Fin n => s k = s j ∨ s k = -s j) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl
          · exact Or.inr heq
          · exact Or.inl rfl
        calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega

theorem lem_2_1_invariants_proved (n q : ℕ) [NeZero q] (hn : 1 ≤ n) (hq : 3 ≤ q)
    (s t : Omega n q) (hiso : Isospectral s t) :
    maxMult s = maxMult t ∧
    leadingLaurentCoeff q s = leadingLaurentCoeff q t ∧
    (OffDiagonal s → OffDiagonal t) := by
  have ⟨hs_lim, hs_ne, _⟩ := lem_2_1_pole_order_proved n q hn hq s
  have ⟨ht_lim, ht_ne, _⟩ := lem_2_1_pole_order_proved n q hn hq t
  have ⟨hM, hL⟩ := isospectral_pole_limit_eq (by omega) s t hiso (xi q 1)
    (maxMult s) (maxMult t) (leadingLaurentComplex q s) (leadingLaurentComplex q t)
    hs_ne ht_ne hs_lim ht_lim
  have hC : leadingLaurentCoeff q s = leadingLaurentCoeff q t := by
    unfold leadingLaurentComplex at hL
    rw [hM] at hL
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have h1xi : 1 - (xi q 1) ^ 2 ≠ 0 := by
      intro h0
      have hsq : xi q 1 = xi q (-1) := by
        have hsq1 : (xi q 1) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        calc xi q 1 = (xi q 1) ^ 2 * (xi q 1)⁻¹ := by
              rw [sq, mul_assoc, mul_inv_cancel₀ (xi_ne_zero q 1), mul_one]
          _ = 1 * (xi q 1)⁻¹ := by rw [hsq1]
          _ = xi q (-1) := by rw [one_mul, xi_neg]
      have hz := (xi_eq_xi_iff q (by omega) 1 (-1)).mp hsq
      simp only [Int.cast_one, Int.cast_neg] at hz
      exact zmod_one_ne_neg_one q hq hz
    have hsub : xi q 1 - xi q (-1) ≠ 0 := by
      intro h0
      have hz := (xi_eq_xi_iff q (by omega) 1 (-1)).mp (sub_eq_zero.mp h0)
      simp only [Int.cast_one, Int.cast_neg] at hz
      exact zmod_one_ne_neg_one q hq hz
    have h2xi : 2 * xi q 1 ≠ 0 := mul_ne_zero two_ne_zero (xi_ne_zero q 1)
    have hpref : (1 - (xi q 1) ^ 2) /
        ((q : ℂ) * (xi q 1 - xi q (-1)) ^ maxMult t * (2 * xi q 1) ^ (n - maxMult t)) ≠ 0 :=
      div_ne_zero h1xi (mul_ne_zero (mul_ne_zero hqC (pow_ne_zero _ hsub)) (pow_ne_zero _ h2xi))
    have h2C : (2 : ℂ) * (leadingLaurentCoeff q s : ℂ) =
        (2 : ℂ) * (leadingLaurentCoeff q t : ℂ) := mul_left_cancel₀ hpref hL
    have hC' : (leadingLaurentCoeff q s : ℂ) = (leadingLaurentCoeff q t : ℂ) :=
      mul_left_cancel₀ two_ne_zero h2C
    exact Complex.ofReal_injective hC'
  refine ⟨hM, hC, fun hoff => ?_⟩
  rw [offDiagonal_iff_maxMult_eq_one hn] at hoff ⊢
  rw [← hM, hoff]

/-! ### 5. Proof of Lemma 2.1(2): Simple-pole residue at `z = ξ_q^m` -/

theorem lem_2_1_simple_pole_residue_proved (n q : ℕ) (hn : 1 ≤ n) (hq : 3 ≤ q)
    (s : Omega n q) (hoff : OffDiagonal s) (m : (ZMod q)ˣ) :
    Tendsto (fun z : ℂ => (z - xi q (((m : ZMod q).val : ℕ) : ℤ)) * spectralGenFun q s z)
      (nhdsWithin (xi q (((m : ZMod q).val : ℕ) : ℤ))
        {xi q (((m : ZMod q).val : ℕ) : ℤ)}ᶜ)
      (nhds (-(1 / ((q : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 2) *
        xi q (((n : ℤ) - 2) * (((m : ZMod q).val : ℕ) : ℤ)))) * (Phi q s m : ℂ))) := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : q ≠ 0 := NeZero.ne q
  have hm_ne : (m : ZMod q) ≠ -(m : ZMod q) := by
    intro h
    apply zmod_one_ne_neg_one q hq
    calc (1 : ZMod q) = ((m⁻¹ : (ZMod q)ˣ) : ZMod q) * (m : ZMod q) := (Units.inv_mul m).symm
      _ = ((m⁻¹ : (ZMod q)ˣ) : ZMod q) * -(m : ZMod q) := congrArg (((m⁻¹ : (ZMod q)ˣ) : ZMod q) * ·) h
      _ = -(1 : ZMod q) := by rw [mul_neg, Units.inv_mul]
  -- For any `x : ZMod q`, `|poleHitSet q m x s| ≤ 1`, with `= 1` iff `x = ±m * (s j)⁻¹`
  have hhit_le : ∀ x : ZMod q, (poleHitSet q (m : ZMod q) x s).card ≤ 1 := by
    intro x
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    have hxu : IsUnit x := by
      rcases hi with h1 | h1
      · exact isUnit_iff_exists_inv.mpr ⟨(s i : ZMod q) * ((m⁻¹ : (ZMod q)ˣ) : ZMod q),
          by rw [← mul_assoc, h1, Units.mul_inv]⟩
      · exact isUnit_iff_exists_inv.mpr ⟨-((s i : ZMod q) * ((m⁻¹ : (ZMod q)ˣ) : ZMod q)),
          by rw [mul_neg, ← mul_assoc, h1, neg_mul, Units.mul_inv, neg_neg]⟩
    rcases hxu with ⟨u, rfl⟩
    rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2
    · apply (hoff i j hij).1
      apply Units.ext
      calc (s i : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (s i : ZMod q)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (s j : ZMod q)) := by rw [hi1, hj1]
        _ = (s j : ZMod q) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · apply (hoff i j hij).2
      apply Units.ext
      calc (s i : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (s i : ZMod q)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * -((u : ZMod q) * (s j : ZMod q)) := by
            rw [hi1, hj2, neg_neg]
        _ = -(s j : ZMod q) := by rw [mul_neg, ← mul_assoc, Units.inv_mul, one_mul]
    · apply (hoff i j hij).2
      apply Units.ext
      calc (s i : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (s i : ZMod q)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * -((u : ZMod q) * (s j : ZMod q)) := by rw [hi2, hj1]
        _ = -(s j : ZMod q) := by rw [mul_neg, ← mul_assoc, Units.inv_mul, one_mul]
    · apply (hoff i j hij).1
      apply Units.ext
      calc (s i : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (s i : ZMod q)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (s j : ZMod q)) := by rw [hi2, hj2]
        _ = (s j : ZMod q) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hbase := tendsto_laurent_at_xi q hq s (m : ZMod q) hm_ne 1 hhit_le
  simp only [pow_one] at hbase
  set w : ℂ := xi q (((m : ZMod q).val : ℕ) : ℤ)
  set winv : ℂ := xi q (-(((m : ZMod q).val : ℕ) : ℤ))
  -- Map `(b, j) : Bool × Fin n` bijectively to `{x : ZMod q | |poleHitSet q m x s| = 1}`
  -- via `(b, j) ↦ signUnit b * m * (s j)⁻¹`.
  have hsum_eq :
      ∑ x ∈ Finset.univ.filter (fun x : ZMod q => (poleHitSet q (m : ZMod q) x s).card = 1),
        ((w - winv)⁻¹ *
         ∏ i ∈ Finset.univ \ poleHitSet q (m : ZMod q) x s,
           (2 * w *
             ((Real.cos (2 * Real.pi * ((m : ZMod q).val : ℝ) / (q : ℝ)) -
               Real.cos (2 * Real.pi * ((x * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹) =
      (w - winv)⁻¹ * (2 * w)⁻¹ ^ (n - 1) * (2 : ℂ) * (Phi q s m : ℂ) := by
    let f : Bool × Fin n → ZMod q := fun p =>
      ((signUnit p.1 * m * (s p.2)⁻¹ : (ZMod q)ˣ) : ZMod q)
    have hhit_f : ∀ p : Bool × Fin n, poleHitSet q (m : ZMod q) (f p) s = {p.2} := by
      intro ⟨b, j⟩
      have hmem : j ∈ poleHitSet q (m : ZMod q) (f (b, j)) s := by
        simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and, f, Units.val_mul]
        cases b
        · right
          simp only [signUnit, Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one]
          calc -(1 : ZMod q) * (m : ZMod q) * ((s j)⁻¹ : (ZMod q)ˣ) * (s j : ZMod q)
              = -(m : ZMod q) * ((((s j)⁻¹ : (ZMod q)ˣ) : ZMod q) * (s j : ZMod q)) := by ring
            _ = -(m : ZMod q) := by rw [Units.inv_mul, mul_one]
        · left
          simp only [signUnit, ↓reduceIte, Units.val_one, one_mul]
          rw [mul_assoc, Units.inv_mul, mul_one]
      have hle1 := hhit_le (f (b, j))
      ext k
      simp only [Finset.mem_singleton]
      constructor
      · intro hk
        exact Finset.card_le_one.mp hle1 k hk j hmem
      · rintro rfl; exact hmem
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod q => (poleHitSet q (m : ZMod q) x s).card = 1),
          ((w - winv)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet q (m : ZMod q) x s,
             (2 * w *
               ((Real.cos (2 * Real.pi * ((m : ZMod q).val : ℝ) / (q : ℝ)) -
                 Real.cos (2 * Real.pi * ((x * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹) =
        ∑ p : Bool × Fin n,
          ((w - winv)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet q (m : ZMod q) (f p) s,
             (2 * w *
               ((Real.cos (2 * Real.pi * ((m : ZMod q).val : ℝ) / (q : ℝ)) -
                 Real.cos (2 * Real.pi * ((f p * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹) := by
      refine (Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_).symm
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_f, Finset.card_singleton]
      · rintro ⟨b₁, j₁⟩ _ ⟨b₂, j₂⟩ _ heq
        have hset : ({j₁} : Finset (Fin n)) = {j₂} := by
          rw [← hhit_f (b₁, j₁), ← hhit_f (b₂, j₂), heq]
        have hj : j₁ = j₂ := Finset.singleton_injective hset
        subst hj
        have hunit : signUnit b₁ * m * (s j₁)⁻¹ = signUnit b₂ * m * (s j₁)⁻¹ := Units.ext heq
        have hsb : (signUnit b₁ : (ZMod q)ˣ) = signUnit b₂ := by
          have h1 := mul_right_cancel hunit
          exact mul_right_cancel h1
        have hb : b₁ = b₂ := by
          cases b₁ <;> cases b₂
          · rfl
          · exfalso; exact zmod_one_ne_neg_one q hq (congrArg Units.val hsb).symm
          · exfalso; exact zmod_one_ne_neg_one q hq (congrArg Units.val hsb)
          · rfl
        rw [hb]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hx
        have hjmem : j ∈ poleHitSet q (m : ZMod q) x s := by rw [hj]; simp
        simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
        rcases hjmem with hpos | hneg
        · refine ⟨(true, j), Finset.mem_univ _, ?_⟩
          dsimp [f]; simp only [signUnit, ↓reduceIte, Units.val_one, one_mul]
          calc (m : ZMod q) * ((s j)⁻¹ : (ZMod q)ˣ)
              = x * (s j : ZMod q) * ((s j)⁻¹ : (ZMod q)ˣ) := by rw [hpos]
            _ = x * ((s j : ZMod q) * ((s j)⁻¹ : (ZMod q)ˣ)) := mul_assoc _ _ _
            _ = x := by rw [Units.mul_inv, mul_one]
        · refine ⟨(false, j), Finset.mem_univ _, ?_⟩
          dsimp [f]; simp only [signUnit, Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one]
          calc -(1 : ZMod q) * (m : ZMod q) * ((s j)⁻¹ : (ZMod q)ˣ)
              = -(m : ZMod q) * ((s j)⁻¹ : (ZMod q)ˣ) := by ring
            _ = x * (s j : ZMod q) * ((s j)⁻¹ : (ZMod q)ˣ) := by rw [hneg]
            _ = x * ((s j : ZMod q) * ((s j)⁻¹ : (ZMod q)ˣ)) := mul_assoc _ _ _
            _ = x := by rw [Units.mul_inv, mul_one]
      · intro _ _; rfl
    rw [hbij]
    -- Each `(b, j)` gives the exact same value independent of `b : Bool`
    have hcos_neg : ∀ r : ZMod q,
        Real.cos (2 * Real.pi * ((-r).val : ℝ) / (q : ℝ)) =
        Real.cos (2 * Real.pi * (r.val : ℝ) / (q : ℝ)) := by
      intro r
      have h1 := xi_add_xi_neg q (r.val : ℤ)
      have h2 := xi_add_xi_neg q ((-r).val : ℤ)
      have hxi1 : xi q ((-r).val : ℤ) = xi q (-(r.val : ℤ)) := by
        apply xi_eq_of_zmod_eq q hq0; simp
      have hxi2 : xi q (-((-r).val : ℤ)) = xi q (r.val : ℤ) := by
        apply xi_eq_of_zmod_eq q hq0; simp
      rw [hxi1, hxi2, add_comm] at h2
      have heqC : (2 : ℂ) * (Real.cos (2 * Real.pi * ((-r).val : ℝ) / (q : ℝ)) : ℂ) =
          (2 : ℂ) * (Real.cos (2 * Real.pi * (r.val : ℝ) / (q : ℝ)) : ℂ) := by
        simpa [Int.cast_natCast] using h2.symm.trans h1
      have heqR : 2 * Real.cos (2 * Real.pi * ((-r).val : ℝ) / (q : ℝ)) =
          2 * Real.cos (2 * Real.pi * (r.val : ℝ) / (q : ℝ)) := by
        exact_mod_cast heqC
      linarith
    have hpair : ∀ (b : Bool) (j : Fin n),
        ((w - winv)⁻¹ *
         ∏ i ∈ Finset.univ \ poleHitSet q (m : ZMod q) (f (b, j)) s,
           (2 * w *
             ((Real.cos (2 * Real.pi * ((m : ZMod q).val : ℝ) / (q : ℝ)) -
               Real.cos (2 * Real.pi * ((f (b, j) * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹) =
        (w - winv)⁻¹ * (2 * w)⁻¹ ^ (n - 1) * (Phi_term q s j m : ℂ) := by
      intro b j
      rw [hhit_f (b, j)]
      have hsdiff : Finset.univ \ ({j} : Finset (Fin n)) = Finset.univ.erase j := by
        ext i; simp [and_comm]
      rw [hsdiff]
      have hcos_eq : ∀ i ∈ Finset.univ.erase j,
          Real.cos (2 * Real.pi * ((f (b, j) * (s i : ZMod q)).val : ℝ) / (q : ℝ)) =
          Real.cos (2 * Real.pi * (((m * s i * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) := by
        intro i _
        have hval : f (b, j) * (s i : ZMod q) =
            ((signUnit b : (ZMod q)ˣ) : ZMod q) * ((m * s i * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q) := by
          simp only [f, Units.val_mul]; ring
        rw [hval]
        cases b
        · simp only [signUnit, Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one,
            neg_mul, one_mul]
          exact hcos_neg _
        · simp only [signUnit, ↓reduceIte, Units.val_one, one_mul]
      have hprod_eq :
          ∏ i ∈ Finset.univ.erase j,
            (2 * w *
              ((Real.cos (2 * Real.pi * ((m : ZMod q).val : ℝ) / (q : ℝ)) -
                Real.cos (2 * Real.pi * ((f (b, j) * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹ =
          (2 * w)⁻¹ ^ (n - 1) * (Phi_term q s j m : ℂ) := by
        have hcard : (Finset.univ.erase j).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        calc ∏ i ∈ Finset.univ.erase j,
              (2 * w *
                ((Real.cos (2 * Real.pi * ((m : ZMod q).val : ℝ) / (q : ℝ)) -
                  Real.cos (2 * Real.pi * ((f (b, j) * (s i : ZMod q)).val : ℝ) / (q : ℝ)) : ℝ) : ℂ))⁻¹
            = ∏ i ∈ Finset.univ.erase j,
                ((2 * w)⁻¹ *
                  ((Real.cos (2 * Real.pi * ((m : ZMod q).val : ℝ) / (q : ℝ)) -
                    Real.cos (2 * Real.pi *
                      (((m * s i * (s j)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) : ℝ) : ℂ)⁻¹) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                rw [hcos_eq i hi, mul_inv]
          _ = (2 * w)⁻¹ ^ (n - 1) * (Phi_term q s j m : ℂ) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
                unfold Phi_term
                push_cast
                rfl
      rw [hprod_eq, mul_assoc]
    rw [Fintype.sum_prod_type]
    simp_rw [hpair, Fintype.sum_bool]
    unfold Phi
    push_cast
    rw [← Finset.mul_sum]
    ring
  rw [hsum_eq] at hbase
  -- Simplify the prefactor: `((1 - w^2) / q) * (w - w⁻¹)⁻¹ * (2 * w)⁻¹^(n-1) * 2`
  have hpref :
      ((1 - w ^ 2) / (q : ℂ)) * ((w - winv)⁻¹ * (2 * w)⁻¹ ^ (n - 1) * 2 * (Phi q s m : ℂ)) =
      -(1 / ((q : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 2) *
        xi q (((n : ℤ) - 2) * (((m : ZMod q).val : ℕ) : ℤ)))) * (Phi q s m : ℂ) := by
    have hw0 : w ≠ 0 := xi_ne_zero q _
    have hwinv : winv = w⁻¹ := xi_neg q _
    have hsub0 : w - winv ≠ 0 := by
      intro h0
      have hz := (xi_eq_xi_iff q (by omega) (((m : ZMod q).val : ℕ) : ℤ)
        (-(((m : ZMod q).val : ℕ) : ℤ))).mp (sub_eq_zero.mp h0)
      simp only [Int.cast_natCast, Int.cast_neg, ZMod.natCast_zmod_val] at hz
      exact hm_ne hz
    have hquot : (1 - w ^ 2) * (w - winv)⁻¹ = -w := by
      rw [hwinv]
      have hfac : 1 - w ^ 2 = -w * (w - w⁻¹) := by
        field_simp [hw0]; ring
      rw [hfac, mul_assoc, mul_inv_cancel₀ (by rwa [← hwinv]), mul_one]
    have hxi_pow : xi q (((n : ℤ) - 2) * (((m : ZMod q).val : ℕ) : ℤ)) = w ^ ((n : ℤ) - 2) := by
      dsimp only [w]
      unfold xi
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    have hpow2 : (2 : ℂ) ^ ((n : ℤ) - 2) = (2 : ℂ) ^ (n - 1) * (2 : ℂ)⁻¹ := by
      have hcast : ((n : ℤ) - 2) = ((n - 1 : ℕ) : ℤ) + (-1 : ℤ) := by omega
      rw [hcast, zpow_add₀ two_ne_zero, zpow_natCast, zpow_neg_one]
    have hpoww : w ^ ((n : ℤ) - 2) = w ^ (n - 1) * w⁻¹ := by
      have hcast : ((n : ℤ) - 2) = ((n - 1 : ℕ) : ℤ) + (-1 : ℤ) := by omega
      rw [hcast, zpow_add₀ hw0, zpow_natCast, zpow_neg_one]
    rw [hxi_pow, hpow2, hpoww]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    calc ((1 - w ^ 2) / (q : ℂ)) * ((w - winv)⁻¹ * (2 * w)⁻¹ ^ (n - 1) * 2 * (Phi q s m : ℂ))
        = (((1 - w ^ 2) * (w - winv)⁻¹) / (q : ℂ)) * ((2 * w)⁻¹ ^ (n - 1) * 2) * (Phi q s m : ℂ) := by ring
      _ = ((-w) / (q : ℂ)) * ((2 * w)⁻¹ ^ (n - 1) * 2) * (Phi q s m : ℂ) := by rw [hquot]
      _ = -(1 / ((q : ℂ) * ((2 : ℂ) ^ (n - 1) * (2 : ℂ)⁻¹) * (w ^ (n - 1) * w⁻¹))) * (Phi q s m : ℂ) := by
            rw [mul_inv, mul_pow, inv_pow, inv_pow]
            field_simp [hqC, hw0]
  rw [hpref] at hbase
  exact hbase

theorem lem_2_1_phi_eq_proved (n q : ℕ) (hn : 1 ≤ n) (hq : 3 ≤ q)
    (s t : Omega n q) (hoff : OffDiagonal s) (hiso : Isospectral s t) (m : (ZMod q)ˣ) :
    Phi q s m = Phi q t m := by
  have : NeZero q := ⟨by omega⟩
  have hoff_t : OffDiagonal t := (lem_2_1_invariants_proved n q hn hq s t hiso).2.2 hoff
  have hs := lem_2_1_simple_pole_residue_proved n q hn hq s hoff m
  have ht := lem_2_1_simple_pole_residue_proved n q hn hq t hoff_t m
  have hev : ∀ᶠ z in nhdsWithin (xi q (((m : ZMod q).val : ℕ) : ℤ))
      {xi q (((m : ZMod q).val : ℕ) : ℤ)}ᶜ,
      (z - xi q (((m : ZMod q).val : ℕ) : ℤ)) * spectralGenFun q s z =
      (z - xi q (((m : ZMod q).val : ℕ) : ℤ)) * spectralGenFun q t z := by
    filter_upwards [eventually_pow_ne_one_nhdsWithin q (by omega) _] with z hz
    rw [hiso z hz]
  have hs' := hs.congr' hev
  have heq := tendsto_nhds_unique hs' ht
  have hpref : -(1 / ((q : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 2) *
      xi q (((n : ℤ) - 2) * (((m : ZMod q).val : ℕ) : ℤ)))) ≠ 0 := by
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact neg_ne_zero.mpr (div_ne_zero one_ne_zero
      (mul_ne_zero (mul_ne_zero hqC (zpow_ne_zero _ two_ne_zero)) (xi_ne_zero q _)))
  exact Complex.ofReal_injective (mul_left_cancel₀ hpref heq)

/-! ### 6. Elementary sine bounds and modulus identity (eq. 2.6) -/

/-- `2 ‖x‖_𝕋 ≤ |sin(π x)| ≤ π ‖x‖_𝕋` for all `x ∈ ℝ`. -/
lemma sin_pi_bounds (x : ℝ) :
    2 * distToInt x ≤ |Real.sin (Real.pi * x)| ∧ |Real.sin (Real.pi * x)| ≤ Real.pi * distToInt x := by
  set k : ℤ := round x
  set u : ℝ := x - (k : ℝ)
  have hu_abs : |u| = distToInt x := rfl
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round x
  have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |u|) := by
    have hx : Real.pi * x = Real.pi * u + (k : ℝ) * Real.pi := by
      dsimp [u]; ring
    rw [hx, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by nlinarith [Real.pi_pos, abs_of_nonneg hu0]))
    · rw [abs_of_nonpos hu0, mul_neg, Real.sin_neg]
      have hnonneg : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_nonpos hu0])
      have hnonpos : Real.sin (Real.pi * u) ≤ 0 := by
        have : Real.sin (Real.pi * (-u)) = -Real.sin (Real.pi * u) := by
          rw [mul_neg, Real.sin_neg]
        linarith
      exact abs_of_nonpos hnonpos
  rw [hsin_eq, hu_abs]
  have h0 : 0 ≤ Real.pi * distToInt x := by
    have : 0 ≤ distToInt x := abs_nonneg _
    positivity
  have hpi2 : Real.pi * distToInt x ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos, hu_le]
  constructor
  · have hlow := Real.mul_le_sin h0 hpi2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi * distToInt x) = 2 * distToInt x := by
      field_simp [hpi]
    rwa [heq] at hlow
  · exact Real.sin_le h0

lemma abs_sin_pi_zmod_eq (q : ℕ) (hq : q ≠ 0) (a b : ℤ)
    (h : (a : ZMod q) = (b : ZMod q)) :
    |Real.sin (Real.pi * ((a : ℝ) / (q : ℝ)))| =
    |Real.sin (Real.pi * ((b : ℝ) / (q : ℝ)))| := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  rcases h with ⟨m, hm⟩
  have hb : b = a + m * (q : ℤ) := by linarith
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have heq : Real.pi * ((b : ℝ) / (q : ℝ)) = Real.pi * ((a : ℝ) / (q : ℝ)) + (m : ℝ) * Real.pi := by
    rw [hb]; push_cast; field_simp [hqR]
  rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

theorem eq_2_6_modulus_identity_proved (n q : ℕ) (_hn : 1 ≤ n) (hq : 3 ≤ q)
    (t : Omega n q) (b : Fin n) (m : (ZMod q)ˣ) (k : (ZMod q)ˣ) :
    (∀ x : ℝ, 2 * distToInt x ≤ |Real.sin (Real.pi * x)| ∧
      |Real.sin (Real.pi * x)| ≤ Real.pi * distToInt x) ∧
    |Phi_term q t b (k * m)| =
      ((2 : ℝ) ^ (n - 1))⁻¹ *
        ∏ a ∈ Finset.univ.erase b,
          (|Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
            ((((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
           |Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
            ((((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ := by
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  refine ⟨sin_pi_bounds, ?_⟩
  unfold Phi_term
  rw [Finset.abs_prod]
  have hcard : (Finset.univ.erase b).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  have hfac : ∀ a ∈ Finset.univ.erase b,
      |(Real.cos (2 * Real.pi * (((k * m : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) -
        Real.cos (2 * Real.pi *
          ((((k * m) * t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹| =
      (2 : ℝ)⁻¹ *
        (|Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
          ((((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
         |Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
          ((((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ := by
    intro a _
    rw [abs_inv]
    set x_val : ℤ := ((((k * m : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ)
    set y_val : ℤ := (((((k * m) * t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ)
    have hcos_sub :
        |Real.cos (2 * Real.pi * (x_val : ℝ) / (q : ℝ)) -
         Real.cos (2 * Real.pi * (y_val : ℝ) / (q : ℝ))| =
        2 * |Real.sin (Real.pi * (((y_val - x_val : ℤ) : ℝ) / (q : ℝ)))| *
            |Real.sin (Real.pi * (((y_val + x_val : ℤ) : ℝ) / (q : ℝ)))| := by
      rw [Real.cos_sub_cos]
      have h1 : (2 * Real.pi * (x_val : ℝ) / (q : ℝ) + 2 * Real.pi * (y_val : ℝ) / (q : ℝ)) / 2 =
          Real.pi * (((y_val + x_val : ℤ) : ℝ) / (q : ℝ)) := by push_cast; ring
      have h2 : (2 * Real.pi * (x_val : ℝ) / (q : ℝ) - 2 * Real.pi * (y_val : ℝ) / (q : ℝ)) / 2 =
          -(Real.pi * (((y_val - x_val : ℤ) : ℝ) / (q : ℝ))) := by push_cast; ring
      rw [h1, h2, Real.sin_neg]
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    have hdiff_mod :
        ((y_val - x_val : ℤ) : ZMod q) =
        ((((k : ZMod q).val : ℤ) *
          (((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℤ) : ℤ) : ZMod q) := by
      simp only [x_val, y_val, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val, Units.val_mul]
      ring
    have hsum_mod :
        ((y_val + x_val : ℤ) : ZMod q) =
        ((((k : ZMod q).val : ℤ) *
          (((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℤ) : ℤ) : ZMod q) := by
      simp only [x_val, y_val, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val, Units.val_mul]
      ring
    have hsin1 := abs_sin_pi_zmod_eq q hq0 (y_val - x_val)
      (((k : ZMod q).val : ℤ) * (((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℤ))
      hdiff_mod
    have hsin2 := abs_sin_pi_zmod_eq q hq0 (y_val + x_val)
      (((k : ZMod q).val : ℤ) * (((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℤ))
      hsum_mod
    simp only [Int.cast_mul, Int.cast_natCast, mul_div_assoc] at hsin1 hsin2
    have hx_eq : (x_val : ℝ) = (((k * m : (ZMod q)ˣ) : ZMod q).val : ℝ) := by simp [x_val]
    have hy_eq : (y_val : ℝ) = ((((k * m) * t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) := by
      simp [y_val]
    rw [← hx_eq, ← hy_eq, hcos_sub, hsin1, hsin2, mul_assoc, mul_inv]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard, inv_pow]

end LauretLinowitz.Proofs
