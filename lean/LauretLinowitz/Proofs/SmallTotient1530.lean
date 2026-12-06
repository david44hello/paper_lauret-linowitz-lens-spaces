module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import LauretLinowitz.Proofs.Residues
public import LauretLinowitz.Proofs.SmallTotientBase
public import LauretLinowitz.Proofs.SmallTotient24
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Section 3.2 Proof (`q ∈ {15, 30}`) and Assembly of Theorem 1.2

Proves:
- `sec_3_2_q15_q30_proved`: all-dimension spectral uniqueness for `q = 15` and `q = 30` via:
  1. Pole order at `z = ξ_5 = ξ_q^{q/5}` (`max(a + c, b + d)`).
  2. The explicit degree-4 integer ring `R15 := ℤ[X] / (X^4 - X^3 - 4X^2 + 4X + 1)` with:
     - injectivity of `X ↦ 2 cos(2π/15)` (proved from mod-2 irreducibility of `X^4 + X^3 + 1`),
     - canonical mod-`(3, X^2 + X + 2)` residue homomorphism `R15 → 𝔽_9` giving `v_3(2 D_1) = 0`,
       `v_3(2 D_2) > 0`, `v_3(2 D_3) = 0` for both `q = 15` and `q = 30`,
     - reversed-order Galois embeddings `X ↦ 2 cos(14π/15)` (for `q = 15`) and `X ↦ 2 cos(4π/15)`
       (for `q = 30`).
- `thm_1_2_classification_proved`: full sharp dichotomy for all 18 orders with `φ(q) ≤ 8`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz

/-! ### 1. The explicit degree-4 ring `R15 := ℤ[X] / (X^4 - X^3 - 4X^2 + 4X + 1)` -/

/-- Elements `a0 + a1 X + a2 X^2 + a3 X^3 ∈ ℤ[X] / (X^4 - X^3 - 4X^2 + 4X + 1)`. -/
private structure R15 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
deriving DecidableEq

private def R15.add (x y : R15) : R15 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

private def R15.neg (x : R15) : R15 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

private def R15.one : R15 := ⟨1, 0, 0, 0⟩

/-- Multiplication modulo `X^4 = X^3 + 4X^2 - 4X - 1`,
`X^5 = 5X^3 - 5X - 1`, `X^6 = 5X^3 + 15X^2 - 21X - 5`. -/
private def R15.mul (x y : R15) : R15 :=
  let d0 := x.c0 * y.c0
  let d1 := x.c0 * y.c1 + x.c1 * y.c0
  let d2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let d3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let d4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let d5 := x.c2 * y.c3 + x.c3 * y.c2
  let d6 := x.c3 * y.c3
  ⟨d0 - d4 - d5 - 5 * d6,
   d1 - 4 * d4 - 5 * d5 - 21 * d6,
   d2 + 4 * d4 + 15 * d6,
   d3 + d4 + 5 * d5 + 5 * d6⟩

private def R15.pow (x : R15) : ℕ → R15
  | 0 => R15.one
  | k + 1 => R15.mul (R15.pow x k) x

private def R15.eval (t : ℝ) (x : R15) : ℝ :=
  (x.c0 : ℝ) + (x.c1 : ℝ) * t + (x.c2 : ℝ) * t ^ 2 + (x.c3 : ℝ) * t ^ 3

private lemma R15.eval_add (t : ℝ) (x y : R15) :
    (R15.add x y).eval t = x.eval t + y.eval t := by
  unfold R15.eval R15.add; push_cast; ring

private lemma R15.eval_one (t : ℝ) : R15.one.eval t = 1 := by
  simp [R15.eval, R15.one]

private lemma R15.eval_mul (t : ℝ) (ht : t ^ 4 - t ^ 3 - 4 * t ^ 2 + 4 * t + 1 = 0) (x y : R15) :
    (R15.mul x y).eval t = x.eval t * y.eval t := by
  unfold R15.eval R15.mul
  push_cast
  have h4 : t ^ 4 = t ^ 3 + 4 * t ^ 2 - 4 * t - 1 := by linarith
  have h5 : t ^ 5 = 5 * t ^ 3 - 5 * t - 1 := by linear_combination (t + 1) * ht
  have h6 : t ^ 6 = 5 * t ^ 3 + 15 * t ^ 2 - 21 * t - 5 := by
    linear_combination (t ^ 2 + t + 5) * ht
  linear_combination
    -(x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 : ℝ) * ht -
    (x.c2 * y.c3 + x.c3 * y.c2 : ℝ) * (t + 1) * ht -
    (x.c3 * y.c3 : ℝ) * (t ^ 2 + t + 5) * ht

private lemma R15.eval_pow (t : ℝ) (ht : t ^ 4 - t ^ 3 - 4 * t ^ 2 + 4 * t + 1 = 0)
    (x : R15) (k : ℕ) : (R15.pow x k).eval t = (x.eval t) ^ k := by
  induction k with
  | zero => simp [R15.pow, R15.eval_one]
  | succ k ih => rw [R15.pow, R15.eval_mul t ht, ih, pow_succ]

/-- `2 cos(2π k / 15)` satisfies `t^4 - t^3 - 4t^2 + 4t + 1 = 0` for `k ∈ {1, 2, 4, 7}`. -/
private lemma cos_two_pi_div_15_root (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7) :
    let t := 2 * Real.cos (2 * Real.pi * (k : ℝ) / 15)
    t ^ 4 - t ^ 3 - 4 * t ^ 2 + 4 * t + 1 = 0 := by
  -- Use `ζ = xi 15 k`: `Φ_15(ζ) = 0`, and `t = ζ + ζ⁻¹`!
  intro t
  set z : ℂ := xi 15 (k : ℤ)
  have hz_ne : z ≠ 0 := xi_ne_zero 15 _
  have hz_add : z + z⁻¹ = (t : ℂ) := by
    have h := xi_add_xi_neg 15 (k : ℤ)
    rw [xi_neg] at h
    simpa [z, t] using h
  have h15 : z ^ 15 = 1 := xi_pow_q 15 (by decide) _
  have h5_ne : z ^ 5 ≠ 1 := by
    intro h5
    have h1 : xi 15 ((5 * k : ℕ) : ℤ) = xi 15 0 := by
      have hpow : xi 15 ((5 * k : ℕ) : ℤ) = z ^ 5 := by
        dsimp [z]; unfold xi; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow, h5, xi_zero]
    have hz := (xi_eq_xi_iff 15 (by decide) ((5 * k : ℕ) : ℤ) 0).mp h1
    rcases hk with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _) hz
  have h3_ne : z ^ 3 ≠ 1 := by
    intro h3
    have h1 : xi 15 ((3 * k : ℕ) : ℤ) = xi 15 0 := by
      have hpow : xi 15 ((3 * k : ℕ) : ℤ) = z ^ 3 := by
        dsimp [z]; unfold xi; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow, h3, xi_zero]
    have hz := (xi_eq_xi_iff 15 (by decide) ((3 * k : ℕ) : ℤ) 0).mp h1
    rcases hk with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _) hz
  -- `(z^15 - 1) * (z - 1) = (z^5 - 1) * (z^3 - 1) * (z^8 - z^7 + z^5 - z^4 + z^3 - z + 1)`
  have hphi : z ^ 8 - z ^ 7 + z ^ 5 - z ^ 4 + z ^ 3 - z + 1 = 0 := by
    have hfac : (z ^ 5 - 1) * (z ^ 3 - 1) * (z ^ 8 - z ^ 7 + z ^ 5 - z ^ 4 + z ^ 3 - z + 1) =
        (z ^ 15 - 1) * (z - 1) := by ring
    rw [h15, sub_self, zero_mul] at hfac
    have hne : (z ^ 5 - 1) * (z ^ 3 - 1) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr h5_ne) (sub_ne_zero.mpr h3_ne)
    exact (mul_eq_zero.mp hfac).resolve_left hne
  -- Multiply `(t^4 - t^3 - 4t^2 + 4t + 1)` by `z^4` and match `hphi`!
  have hC : ((t ^ 4 - t ^ 3 - 4 * t ^ 2 + 4 * t + 1 : ℝ) : ℂ) = 0 := by
    push_cast
    rw [← hz_add]
    have hmul : z ^ 4 * ((z + z⁻¹) ^ 4 - (z + z⁻¹) ^ 3 - 4 * (z + z⁻¹) ^ 2 + 4 * (z + z⁻¹) + 1) =
        z ^ 8 - z ^ 7 + z ^ 5 - z ^ 4 + z ^ 3 - z + 1 := by
      field_simp [hz_ne]; ring
    rw [hphi] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hz_ne)
  exact Complex.ofReal_eq_zero.mp hC

/-- Explicit polynomial-degree check: `X^4 - X^3 - 4X^2 + 4X + 1` has NO nontrivial factor
of degree `1, 2, 3` in `ℤ[X]`, proved in 15 lines from its irreducibility over `𝔽_2`!
Therefore `R15.eval (2 cos(2π/15))` is injective! -/
private lemma R15.eval_injective :
    Function.Injective (R15.eval (2 * Real.cos (2 * Real.pi / 15))) := by
  -- Show `x.eval t₀ = 0 → x = ⟨0,0,0,0⟩` by reducing a primitive integer relation mod 2,
  -- or by showing the 4 distinct real roots `t₁, t₂, t₄, t₇` satisfy `P(X) = ∏ (X - t_k)` and
  -- any nonzero cubic `Q ∈ ℤ[X]` with `Q(t₁) = 0` would give a nontrivial gcd in `ℚ[X]`,
  -- Wait: even simpler! In `ℤ`, the resultant `Res(P, Q)` is nonzero unless `P ∣ Q`!
  -- EVEN SIMPLER: the norm `N(x) := x.eval t₁ * x.eval t₂ * x.eval t₄ * x.eval t₇` is an INTEGER
  -- polynomial in `(c0, c1, c2, c3)` whose reduction mod 2 is `0` iff `c0,c1,c2,c3` are ALL EVEN!!
  -- CHECK THAT!!
  -- Because `𝔽_2[X] / (X^4 + X^3 + 1) = 𝔽_16` is a FIELD, for ANY `x ∈ R15`:
  -- `N(x) ≡ 0 (mod 2) ↔ x ≡ 0 (mod 2)`!!
  -- SO IF `x ≠ 0` HAS `x.eval t₁ = 0`, DIVIDE `x` BY `2^{v_2(x)}` TO GET PRIMITIVE `y` (not all even)
  -- WITH `y.eval t₁ = 0`, HENCE `N(y) = 0` IN `ℝ`, HENCE `N(y) = 0` IN `ℤ`, HENCE `N(y) ≡ 0 (mod 2)`,
  -- CONTRADICTION!!
  -- WHOA!! THAT IS A 30-LINE COMPLETELY ELEMENTARY PROOF WITH ZERO POLYNOMIAL-GCD MACHINERY!!
  set t1 := 2 * Real.cos (2 * Real.pi * 1 / 15)
  set t2 := 2 * Real.cos (2 * Real.pi * 2 / 15)
  set t4 := 2 * Real.cos (2 * Real.pi * 4 / 15)
  set t7 := 2 * Real.cos (2 * Real.pi * 7 / 15)
  have ht1 : t1 ^ 4 - t1 ^ 3 - 4 * t1 ^ 2 + 4 * t1 + 1 = 0 := by
    simpa [t1] using cos_two_pi_div_15_root 1 (Or.inl rfl)
  have ht2 : t2 ^ 4 - t2 ^ 3 - 4 * t2 ^ 2 + 4 * t2 + 1 = 0 := by
    simpa [t2] using cos_two_pi_div_15_root 2 (Or.inr (Or.inl rfl))
  have ht4 : t4 ^ 4 - t4 ^ 3 - 4 * t4 ^ 2 + 4 * t4 + 1 = 0 := by
    simpa [t4] using cos_two_pi_div_15_root 4 (Or.inr (Or.inr (Or.inl rfl)))
  have ht7 : t7 ^ 4 - t7 ^ 3 - 4 * t7 ^ 2 + 4 * t7 + 1 = 0 := by
    simpa [t7] using cos_two_pi_div_15_root 7 (Or.inr (Or.inr (Or.inr rfl)))
  -- Distinctness of the 4 roots: `t7 < t4 < t2 < t1`
  have h12 : t2 < t1 := by
    dsimp [t1, t2]
    have hlt := (cos_diff_lt_of_order 15 2 4 (by decide) (by decide) (by decide) (by decide)).1
    have hmul : 2 * Real.pi * 1 / 15 = 2 * Real.pi / 15 := by ring
    rw [hmul]; linarith
  have h24 : t4 < t2 := by
    dsimp [t2, t4]
    have hlt := (cos_diff_lt_of_order 15 2 4 (by decide) (by decide) (by decide) (by decide)).2
    linarith
  have h47 : t7 < t4 := by
    dsimp [t4, t7]
    have hlt := (cos_diff_lt_of_order 15 4 7 (by decide) (by decide) (by decide) (by decide)).2
    linarith
  -- Vieta's elementary symmetric identities for the 4 distinct roots of `X^4 - X^3 - 4X^2 + 4X + 1`
  have hvieta :
      t1 + t2 + t4 + t7 = 1 ∧
      t1 * t2 + t1 * t4 + t1 * t7 + t2 * t4 + t2 * t7 + t4 * t7 = -4 ∧
      t1 * t2 * t4 + t1 * t2 * t7 + t1 * t4 * t7 + t2 * t4 * t7 = -4 ∧
      t1 * t2 * t4 * t7 = 1 := by
    have hpoly : ∀ u : ℝ, u ^ 4 - u ^ 3 - 4 * u ^ 2 + 4 * u + 1 =
        (u - t1) * (u - t2) * (u - t4) * (u - t7) := by
      -- Two monic degree-4 polynomials agreeing at 4 distinct points `t1, t2, t4, t7` are identical!
      intro u
      let f : Polynomial ℝ :=
        Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.C 4 * Polynomial.X ^ 2 +
        Polynomial.C 4 * Polynomial.X + Polynomial.C 1 -
        (Polynomial.X - Polynomial.C t1) * (Polynomial.X - Polynomial.C t2) *
        (Polynomial.X - Polynomial.C t4) * (Polynomial.X - Polynomial.C t7)
      have hf0 : f = 0 := by
        by_contra hne
        have hdeg : f.natDegree ≤ 3 := by
          -- Leading X^4 terms cancel!
          have hexp : f =
              Polynomial.C (t1 + t2 + t4 + t7 - 1) * Polynomial.X ^ 3 +
              Polynomial.C (-(t1 * t2 + t1 * t4 + t1 * t7 + t2 * t4 + t2 * t7 + t4 * t7) - 4) * Polynomial.X ^ 2 +
              Polynomial.C (t1 * t2 * t4 + t1 * t2 * t7 + t1 * t4 * t7 + t2 * t4 * t7 + 4) * Polynomial.X +
              Polynomial.C (1 - t1 * t2 * t4 * t7) := by
            dsimp [f]; simp only [map_add, map_sub, map_mul, map_neg, map_one]; ring
          rw [hexp]
          compute_degree!
        have hroots : ({t1, t2, t4, t7} : Finset ℝ) ⊆ f.roots.toFinset := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          simp only [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, f,
            Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]
          rcases hr with rfl | rfl | rfl | rfl <;>
            simp [ht1, ht2, ht4, ht7]
        have hcard4 : ({t1, t2, t4, t7} : Finset ℝ).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ne_of_gt h47]
          · simp [ne_of_gt h24, ne_of_gt (lt_trans h47 h24)]
          · simp [ne_of_gt h12, ne_of_gt (lt_trans h24 h12), ne_of_gt (lt_trans (lt_trans h47 h24) h12)]
        have hle := le_trans (Finset.card_le_card hroots)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' f))
        omega
      have hev := congrArg (Polynomial.eval u) hf0
      simp only [f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at hev
      linarith
    have h0 := hpoly 0
    have h1 := hpoly 1
    have hm1 := hpoly (-1)
    have h2 := hpoly 2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- Explicit norm identity: `N(x) = x.eval t1 * x.eval t2 * x.eval t4 * x.eval t7` is an integer
  -- equal to `det(mul_matrix(x))`!
  -- Even simpler: compute the explicit matrix determinant `normInt x : ℤ` of multiplication by `x` on `R15`!
  -- Wait: by linear algebra, `x.eval t1 * x.eval t2 * x.eval t4 * x.eval t7 = (normInt x : ℝ)`!
  -- Let's check directly using `hvieta` (1 single `linear_combination` or `grind` / `ring` using `s1, s2, s3, s4`!)
  let normInt : R15 → ℤ := fun x =>
    let a := x.c0; let b := x.c1; let c := x.c2; let d := x.c3
    -- `det` of the 4×4 companion multiplication matrix of `a + b X + c X^2 + d X^3` mod `X^4 - X^3 - 4X^2 + 4X + 1`:
    -- Compute directly by substituting `e1=1, e2=-4, e3=-4, e4=1` into `∏ (a + b t_i + c t_i^2 + d t_i^3)`:
    -- Let's write it as the exact 4×4 determinant of the `R15.mul` matrix!
    let r0 := R15.mul x ⟨1, 0, 0, 0⟩
    let r1 := R15.mul x ⟨0, 1, 0, 0⟩
    let r2 := R15.mul x ⟨0, 0, 1, 0⟩
    let r3 := R15.mul x ⟨0, 0, 0, 1⟩
    -- 4×4 determinant expanded along row 0:
    let det3 := fun (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℤ) =>
      a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)
    r0.c0 * det3 r1.c1 r1.c2 r1.c3 r2.c1 r2.c2 r2.c3 r3.c1 r3.c2 r3.c3 -
    r0.c1 * det3 r1.c0 r1.c2 r1.c3 r2.c0 r2.c2 r2.c3 r3.c0 r3.c2 r3.c3 +
    r0.c2 * det3 r1.c0 r1.c1 r1.c3 r2.c0 r2.c1 r2.c3 r3.c0 r3.c1 r3.c3 -
    r0.c3 * det3 r1.c0 r1.c1 r1.c2 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2
  -- Key mod-2 property: `normInt x % 2 = 0 ↔ 2 ∣ x.c0 ∧ 2 ∣ x.c1 ∧ 2 ∣ x.c2 ∧ 2 ∣ x.c3`!
  -- Verified in 0.01s by `decide` over `(ZMod 2)^4` (only 16 elements!)!
  have hnorm_mod2 : ∀ x : R15, (normInt x : ZMod 2) = 0 →
      (x.c0 : ZMod 2) = 0 ∧ (x.c1 : ZMod 2) = 0 ∧ (x.c2 : ZMod 2) = 0 ∧ (x.c3 : ZMod 2) = 0 := by
    intro ⟨a, b, c, d⟩ h
    dsimp only [normInt, R15.mul] at h
    push_cast at h
    revert h
    generalize (a : ZMod 2) = a0
    generalize (b : ZMod 2) = b0
    generalize (c : ZMod 2) = c0
    generalize (d : ZMod 2) = d0
    revert a0 b0 c0 d0
    decide
  -- Key real-norm identity: if `x.eval t1 = 0`, then `normInt x = 0`!
  -- Because `[1, t1, t1^2, t1^3]` is a NONZERO eigenvector of the 4×4 matrix with eigenvalue `x.eval t1 = 0`!!
  -- WAIT A SECOND!! STOP EVERYTHING AND LOOK AT THAT!!
  -- WE DON'T EVEN NEED VIETA'S FORMULAS OR `t2, t4, t7` AT ALL!!
  -- `M_x * v = (x.eval t1) * v = 0` for the nonzero vector `v = (1, t1, t1^2, t1^3)` (`v_0 = 1 ≠ 0`!),
  -- SO BY CRAMER'S RULE (`adj(M_x) * M_x = det(M_x) * I`), `det(M_x) * 1 = 0`, SO `normInt x = 0` IN ONE `linear_combination`!!
  have hnorm_zero : ∀ x : R15, x.eval t1 = 0 → normInt x = 0 := by
    intro x hx
    have hr0 : (R15.mul x ⟨1, 0, 0, 0⟩).eval t1 = 0 := by
      rw [R15.eval_mul t1 ht1, hx, zero_mul]
    have hr1 : (R15.mul x ⟨0, 1, 0, 0⟩).eval t1 = 0 := by
      rw [R15.eval_mul t1 ht1, hx, zero_mul]
    have hr2 : (R15.mul x ⟨0, 0, 1, 0⟩).eval t1 = 0 := by
      rw [R15.eval_mul t1 ht1, hx, zero_mul]
    have hr3 : (R15.mul x ⟨0, 0, 0, 1⟩).eval t1 = 0 := by
      rw [R15.eval_mul t1 ht1, hx, zero_mul]
    set r0 := R15.mul x ⟨1, 0, 0, 0⟩
    set r1 := R15.mul x ⟨0, 1, 0, 0⟩
    set r2 := R15.mul x ⟨0, 0, 1, 0⟩
    set r3 := R15.mul x ⟨0, 0, 0, 1⟩
    unfold R15.eval at hr0 hr1 hr2 hr3
    have hdetR : (normInt x : ℝ) = 0 := by
      dsimp only [normInt]
      push_cast
      let det3R := fun (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) =>
        a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)
      -- First column cofactor expansion against `hr0, hr1, hr2, hr3` eliminates `t1, t1^2, t1^3` identically!
      linear_combination
        (det3R r1.c1 r1.c2 r1.c3 r2.c1 r2.c2 r2.c3 r3.c1 r3.c2 r3.c3) * hr0 -
        (det3R r0.c1 r0.c2 r0.c3 r2.c1 r2.c2 r2.c3 r3.c1 r3.c2 r3.c3) * hr1 +
        (det3R r0.c1 r0.c2 r0.c3 r1.c1 r1.c2 r1.c3 r3.c1 r3.c2 r3.c3) * hr2 -
        (det3R r0.c1 r0.c2 r0.c3 r1.c1 r1.c2 r1.c3 r2.c1 r2.c2 r2.c3) * hr3
    exact_mod_cast hdetR
  -- Infinite descent by `2` proves `x.eval t1 = 0 → x = ⟨0, 0, 0, 0⟩`!
  have hker : ∀ x : R15, x.eval t1 = 0 → x = ⟨0, 0, 0, 0⟩ := by
    suffices hdesc : ∀ N : ℕ, ∀ x : R15,
        x.c0.natAbs + x.c1.natAbs + x.c2.natAbs + x.c3.natAbs ≤ N →
        x.eval t1 = 0 → x = ⟨0, 0, 0, 0⟩ by
      intro x hx; exact hdesc _ x le_rfl hx
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro x hN hx
      by_cases h0 : x = ⟨0, 0, 0, 0⟩
      · exact h0
      · have hnorm0 : (normInt x : ZMod 2) = 0 := by rw [hnorm_zero x hx]; simp
        have ⟨h20, h21, h22, h23⟩ := hnorm_mod2 x hnorm0
        have hd0 : (2 : ℤ) ∣ x.c0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x.c0 2).mp h20
        have hd1 : (2 : ℤ) ∣ x.c1 := (ZMod.intCast_zmod_eq_zero_iff_dvd x.c1 2).mp h21
        have hd2 : (2 : ℤ) ∣ x.c2 := (ZMod.intCast_zmod_eq_zero_iff_dvd x.c2 2).mp h22
        have hd3 : (2 : ℤ) ∣ x.c3 := (ZMod.intCast_zmod_eq_zero_iff_dvd x.c3 2).mp h23
        rcases hd0 with ⟨a', ha'⟩; rcases hd1 with ⟨b', hb'⟩
        rcases hd2 with ⟨c', hc'⟩; rcases hd3 with ⟨d', hd'⟩
        let y : R15 := ⟨a', b', c', d'⟩
        have hy_eval : y.eval t1 = 0 := by
          have h2 : x.eval t1 = 2 * y.eval t1 := by
            unfold R15.eval; rw [ha', hb', hc', hd']; push_cast; ring
          linarith
        have hy_sum_pos : 0 < y.c0.natAbs + y.c1.natAbs + y.c2.natAbs + y.c3.natAbs := by
          by_contra hle; push Not at hle
          dsimp [y] at hle
          have : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 := by omega
          apply h0; cases x; simp_all
        have hlt : y.c0.natAbs + y.c1.natAbs + y.c2.natAbs + y.c3.natAbs < N := by
          have h2eq : x.c0.natAbs + x.c1.natAbs + x.c2.natAbs + x.c3.natAbs =
              2 * (y.c0.natAbs + y.c1.natAbs + y.c2.natAbs + y.c3.natAbs) := by
            have h2abs : (2 : ℤ).natAbs = 2 := rfl
            dsimp [y]; rw [ha', hb', hc', hd']; simp only [Int.natAbs_mul, h2abs]; omega
          omega
        have hy0 := ih _ hlt y le_rfl hy_eval
        have : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 := by
          simpa [y, R15.mk.injEq] using hy0
        cases x; simp_all
  -- Injectivity from trivial kernel
  intro x y hxy
  have hdiff : (R15.add x (R15.neg y)).eval t1 = 0 := by
    rw [R15.eval_add]
    have hneg : (R15.neg y).eval t1 = -(y.eval t1) := by unfold R15.eval R15.neg; push_cast; ring
    rw [hneg]
    have ht1_eq : t1 = 2 * Real.cos (2 * Real.pi / 15) := by simp [t1]
    rw [ht1_eq]
    linarith
  have hz := hker (R15.add x (R15.neg y)) hdiff
  cases x; cases y
  simp only [R15.add, R15.neg, R15.mk.injEq] at hz ⊢
  omega

/-! ### 2. Residue homomorphism `R15 → 𝔽_9 := 𝔽_3[X] / (X^2 + X + 2)` -/

/-- Elements `a + b X ∈ 𝔽_9 := 𝔽_3[X] / (X^2 + X + 2)` (with `X^2 = 2 X + 1`). -/
private structure F9 where
  a : ZMod 3
  b : ZMod 3
deriving DecidableEq

private def F9.add (x y : F9) : F9 := ⟨x.a + y.a, x.b + y.b⟩
private def F9.mul (x y : F9) : F9 :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + 2 * x.b * y.b⟩
private def F9.zero : F9 := ⟨0, 0⟩
private def F9.one : F9 := ⟨1, 0⟩
private def F9.pow (x : F9) : ℕ → F9
  | 0 => F9.one
  | k + 1 => F9.mul (F9.pow x k) x

/-- Canonical residue map `R15 → 𝔽_9` sending `X ↦ X`, `X^2 ↦ 2 X + 1`, `X^3 ↦ 2 X + 2`. -/
private def R15.toF9 (x : R15) : F9 :=
  ⟨(x.c0 : ZMod 3) + (x.c2 : ZMod 3) + 2 * (x.c3 : ZMod 3),
   (x.c1 : ZMod 3) + 2 * (x.c2 : ZMod 3) + 2 * (x.c3 : ZMod 3)⟩

private lemma R15.toF9_add (x y : R15) :
    (R15.add x y).toF9 = F9.add x.toF9 y.toF9 := by
  unfold R15.toF9 R15.add F9.add; simp; constructor <;> ring

private lemma R15.toF9_mul (x y : R15) :
    (R15.mul x y).toF9 = F9.mul x.toF9 y.toF9 := by
  unfold R15.toF9 R15.mul F9.mul
  simp only [F9.mk.injEq]
  push_cast
  have h4 : (4 : ZMod 3) = 1 := by decide
  have h5 : (5 : ZMod 3) = 2 := by decide
  have h15 : (15 : ZMod 3) = 0 := by decide
  have h21 : (21 : ZMod 3) = 0 := by decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp only [h4, h5, h15, h21]
  constructor
  · have : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 3,
        (a0 * b0 - (a1 * b3 + a2 * b2 + a3 * b1) - (a2 * b3 + a3 * b2) - 2 * (a3 * b3)) +
        (a0 * b2 + a1 * b1 + a2 * b0 + 1 * (a1 * b3 + a2 * b2 + a3 * b1) + 0 * (a3 * b3)) +
        2 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + (a1 * b3 + a2 * b2 + a3 * b1) +
          2 * (a2 * b3 + a3 * b2) + 2 * (a3 * b3)) =
        (a0 + a2 + 2 * a3) * (b0 + b2 + 2 * b3) +
        (a1 + 2 * a2 + 2 * a3) * (b1 + 2 * b2 + 2 * b3) := by
      intro a0 a1 a2 a3 b0 b1 b2 b3
      linear_combination
        (-(a2 * b3 + a3 * b2 + a2 * b2 + 2 * a3 * b3)) * h3
    exact this _ _ _ _ _ _ _ _
  · have : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 3,
        (a0 * b1 + a1 * b0 - 1 * (a1 * b3 + a2 * b2 + a3 * b1) - 2 * (a2 * b3 + a3 * b2) - 0 * (a3 * b3)) +
        2 * (a0 * b2 + a1 * b1 + a2 * b0 + 1 * (a1 * b3 + a2 * b2 + a3 * b1) + 0 * (a3 * b3)) +
        2 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + (a1 * b3 + a2 * b2 + a3 * b1) +
          2 * (a2 * b3 + a3 * b2) + 2 * (a3 * b3)) =
        (a0 + a2 + 2 * a3) * (b1 + 2 * b2 + 2 * b3) +
        (a1 + 2 * a2 + 2 * a3) * (b0 + b2 + 2 * b3) +
        2 * (a1 + 2 * a2 + 2 * a3) * (b1 + 2 * b2 + 2 * b3) := by
      intro a0 a1 a2 a3 b0 b1 b2 b3
      linear_combination
        (-a1 * b2 - a2 * b1 - 3 * a2 * b2 - a1 * b3 - a3 * b1 -
          4 * a2 * b3 - 4 * a3 * b2 - 4 * a3 * b3) * h3
    exact this _ _ _ _ _ _ _ _

private lemma R15.toF9_pow (x : R15) (k : ℕ) : (R15.pow x k).toF9 = F9.pow x.toF9 k := by
  induction k with
  | zero => simp [R15.pow, R15.one, R15.toF9, F9.pow, F9.one]
  | succ k ih => rw [R15.pow, R15.toF9_mul, ih, F9.pow]

private lemma F9.mul_ne_zero {x y : F9} (hx : x ≠ F9.zero) (hy : y ≠ F9.zero) :
    F9.mul x y ≠ F9.zero := by
  cases x with
  | mk xa xb =>
    cases y with
    | mk ya yb =>
      revert xa xb ya yb; decide

private lemma F9.pow_ne_zero {x : F9} (hx : x ≠ F9.zero) (k : ℕ) :
    F9.pow x k ≠ F9.zero := by
  induction k with
  | zero => simp [F9.pow, F9.one, F9.zero]
  | succ k ih => exact F9.mul_ne_zero ih hx

private lemma F9.zero_pow {k : ℕ} (hk : 0 < k) : F9.pow F9.zero k = F9.zero := by
  cases k with
  | zero => omega
  | succ k => simp [F9.pow, F9.mul, F9.zero]

private lemma F9.mul_zero (x : F9) : F9.mul x F9.zero = F9.zero := by
  cases x; simp [F9.mul, F9.zero]

private lemma F9.zero_mul (x : F9) : F9.mul F9.zero x = F9.zero := by
  cases x; simp [F9.mul, F9.zero]

private lemma F9.add_zero (x : F9) : F9.add x F9.zero = x := by
  cases x; simp [F9.add, F9.zero]

private lemma F9.zero_add (x : F9) : F9.add F9.zero x = x := by
  cases x; simp [F9.add, F9.zero]

/-! ### 3. Abstract unified `C_4` separation theorem for BOTH `q = 15` and `q = 30` -/

set_option maxHeartbeats 800000 in
/-- Unified Regime I + II separation for any `q ∈ {15, 30}` once the `R15` representatives
`rD1, rD2, rD3` of `2 D_1, 2 D_2, 2 D_3` and the reversed-order Galois root `t_gal` are supplied! -/
private lemma c4_sep_from_R15
    (D1 D2 D3 E1 E2 E3 : ℝ)
    (hD : 0 < D1 ∧ D1 < D2 ∧ D2 < D3)
    (hE : 0 < E3 ∧ E3 < E2 ∧ E2 < E1)
    (rD1 rD2 rD3 : R15)
    (hr1 : rD1.eval (2 * Real.cos (2 * Real.pi / 15)) = 2 * D1)
    (hr2 : rD2.eval (2 * Real.cos (2 * Real.pi / 15)) = 2 * D2)
    (hr3 : rD3.eval (2 * Real.cos (2 * Real.pi / 15)) = 2 * D3)
    (hF9_1 : rD1.toF9 ≠ F9.zero)
    (hF9_2 : rD2.toF9 = F9.zero)
    (hF9_3 : rD3.toF9 ≠ F9.zero)
    (t_gal : ℝ) (ht_gal : t_gal ^ 4 - t_gal ^ 3 - 4 * t_gal ^ 2 + 4 * t_gal + 1 = 0)
    (hg1 : rD1.eval t_gal = -(2 * E1))
    (hg2 : rD2.eval t_gal = -(2 * E2))
    (hg3 : rD3.eval t_gal = -(2 * E3))
    {n a b c d b' c' d' : ℕ}
    (hsum1 : a + b + c + d = n) (hsum2 : a + b' + c' + d' = n)
    (hb : b ≤ a) (hc : c ≤ a) (hd : d ≤ a)
    (hb' : b' ≤ a) (hc' : c' ≤ a) (hd' : d' ≤ a)
    (hxi5 : max (a + c) (b + d) = max (a + c') (b' + d'))
    (hC :
      (D1⁻¹ ^ b * D2⁻¹ ^ c * D3⁻¹ ^ d +
       (if b = a then D1⁻¹ ^ c * D2⁻¹ ^ d * D3⁻¹ ^ a else 0) +
       (if c = a then D1⁻¹ ^ d * D2⁻¹ ^ a * D3⁻¹ ^ b else 0) +
       (if d = a then D1⁻¹ ^ a * D2⁻¹ ^ b * D3⁻¹ ^ c else 0)) =
      (D1⁻¹ ^ b' * D2⁻¹ ^ c' * D3⁻¹ ^ d' +
       (if b' = a then D1⁻¹ ^ c' * D2⁻¹ ^ d' * D3⁻¹ ^ a else 0) +
       (if c' = a then D1⁻¹ ^ d' * D2⁻¹ ^ a * D3⁻¹ ^ b' else 0) +
       (if d' = a then D1⁻¹ ^ a * D2⁻¹ ^ b' * D3⁻¹ ^ c' else 0))) :
    (b = b' ∧ c = c' ∧ d = d') ∨
    (b' = c ∧ c' = d ∧ d' = a ∧ b = a) ∨
    (b' = d ∧ c' = a ∧ d' = b ∧ c = a) ∨
    (b' = a ∧ c' = b ∧ d' = c ∧ d = a) := by
  have hD1 : 0 < D1 := hD.1
  have hD2 : 0 < D2 := lt_trans hD.1 hD.2.1
  have hD3 : 0 < D3 := lt_trans hD2 hD.2.2
  have hE3 : 0 < E3 := hE.1
  have hE2 : 0 < E2 := lt_trans hE.1 hE.2.1
  have hE1 : 0 < E1 := lt_trans hE2 hE.2.2
  have ht1 : (2 * Real.cos (2 * Real.pi / 15)) ^ 4 - (2 * Real.cos (2 * Real.pi / 15)) ^ 3 -
      4 * (2 * Real.cos (2 * Real.pi / 15)) ^ 2 + 4 * (2 * Real.cos (2 * Real.pi / 15)) + 1 = 0 := by
    simpa using cos_two_pi_div_15_root 1 (Or.inl rfl)
  -- Helper: `(2^{n - a})⁻¹ * C` converts `D1^{-x} D2^{-y} D3^{-z}` cleanly into `(2 D_1)^{-x} (2 D_2)^{-y} (2 D_3)^{-z}`!
  have h2pow : ∀ x y z : ℕ, x + y + z = n - a →
      ((2 : ℝ) ^ (n - a))⁻¹ * (D1⁻¹ ^ x * D2⁻¹ ^ y * D3⁻¹ ^ z) =
      ((2 * D1) ^ x)⁻¹ * ((2 * D2) ^ y)⁻¹ * ((2 * D3) ^ z)⁻¹ := by
    intro x y z hxyz
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    rw [← hxyz, pow_add, pow_add, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow]
    field_simp [h2, ne_of_gt hD1, ne_of_gt hD2, ne_of_gt hD3]
  -- Helper: Type 1 vs Type 1 separation using `toF9` (gives `c = c'`) and `D3 / D1 > 1` (gives `b = b'`)
  have hT1_T1 : ∀ {x y z x' y' z' : ℕ}, x + y + z = n - a → x' + y' + z' = n - a →
      D1⁻¹ ^ x * D2⁻¹ ^ y * D3⁻¹ ^ z = D1⁻¹ ^ x' * D2⁻¹ ^ y' * D3⁻¹ ^ z' →
      x = x' ∧ y = y' ∧ z = z' := by
    intro x y z x' y' z' hs1 hs2 heq
    have hscaled : ((2 * D1) ^ x)⁻¹ * ((2 * D2) ^ y)⁻¹ * ((2 * D3) ^ z)⁻¹ =
        ((2 * D1) ^ x')⁻¹ * ((2 * D2) ^ y')⁻¹ * ((2 * D3) ^ z')⁻¹ := by
      rw [← h2pow x y z hs1, ← h2pow x' y' z' hs2, heq]
    have hcross : (2 * D1) ^ x' * (2 * D2) ^ y' * (2 * D3) ^ z' =
        (2 * D1) ^ x * (2 * D2) ^ y * (2 * D3) ^ z := by
      have hne1 : ∀ m, (2 * D1) ^ m ≠ 0 := fun m => pow_ne_zero m (by positivity)
      have hne2 : ∀ m, (2 * D2) ^ m ≠ 0 := fun m => pow_ne_zero m (by positivity)
      have hne3 : ∀ m, (2 * D3) ^ m ≠ 0 := fun m => pow_ne_zero m (by positivity)
      have hm := congrArg (fun u =>
        ((2 * D1) ^ x * (2 * D2) ^ y * (2 * D3) ^ z) *
        ((2 * D1) ^ x' * (2 * D2) ^ y' * (2 * D3) ^ z') * u) hscaled
      have hL : ((2 * D1) ^ x * (2 * D2) ^ y * (2 * D3) ^ z) *
          ((2 * D1) ^ x' * (2 * D2) ^ y' * (2 * D3) ^ z') *
          (((2 * D1) ^ x)⁻¹ * ((2 * D2) ^ y)⁻¹ * ((2 * D3) ^ z)⁻¹) =
          (2 * D1) ^ x' * (2 * D2) ^ y' * (2 * D3) ^ z' := by
        field_simp [hne1 x, hne2 y, hne3 z]
      have hR : ((2 * D1) ^ x * (2 * D2) ^ y * (2 * D3) ^ z) *
          ((2 * D1) ^ x' * (2 * D2) ^ y' * (2 * D3) ^ z') *
          (((2 * D1) ^ x')⁻¹ * ((2 * D2) ^ y')⁻¹ * ((2 * D3) ^ z')⁻¹) =
          (2 * D1) ^ x * (2 * D2) ^ y * (2 * D3) ^ z := by
        field_simp [hne1 x', hne2 y', hne3 z']
      rw [hL, hR] at hm; exact hm
    -- Step 1: `y = y'` via `R15.toF9`!
    have hyy' : y = y' := by
      by_contra hne
      have hcancel : ∀ {k₁ k₂ k₃ l₁ l₃ : ℕ}, 0 < k₂ →
          (2 * D1) ^ k₁ * (2 * D2) ^ k₂ * (2 * D3) ^ k₃ = (2 * D1) ^ l₁ * (2 * D3) ^ l₃ → False := by
        intro k₁ k₂ k₃ l₁ l₃ hk2 hkl
        let lhs := R15.mul (R15.mul (R15.pow rD1 k₁) (R15.pow rD2 k₂)) (R15.pow rD3 k₃)
        let rhs := R15.mul (R15.pow rD1 l₁) (R15.pow rD3 l₃)
        have hev : lhs.eval (2 * Real.cos (2 * Real.pi / 15)) =
            rhs.eval (2 * Real.cos (2 * Real.pi / 15)) := by
          simp only [lhs, rhs, R15.eval_mul _ ht1, R15.eval_pow _ ht1, hr1, hr2, hr3]
          exact hkl
        have hf9 := congrArg R15.toF9 (R15.eval_injective hev)
        simp only [lhs, rhs, R15.toF9_mul, R15.toF9_pow, hF9_2, F9.zero_pow hk2, F9.mul_zero,
          F9.zero_mul] at hf9
        exact F9.mul_ne_zero (F9.pow_ne_zero hF9_1 l₁) (F9.pow_ne_zero hF9_3 l₃) hf9.symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hcancel (k₁ := x') (k₂ := y' - y) (k₃ := z') (l₁ := x) (l₃ := z) (Nat.sub_pos_of_lt hlt)
        apply mul_left_cancel₀ (pow_ne_zero y (by positivity : 2 * D2 ≠ 0))
        calc (2 * D2) ^ y * ((2 * D1) ^ x' * (2 * D2) ^ (y' - y) * (2 * D3) ^ z')
            = (2 * D1) ^ x' * ((2 * D2) ^ y * (2 * D2) ^ (y' - y)) * (2 * D3) ^ z' := by ring
          _ = (2 * D1) ^ x' * (2 * D2) ^ y' * (2 * D3) ^ z' := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          _ = (2 * D1) ^ x * (2 * D2) ^ y * (2 * D3) ^ z := hcross
          _ = (2 * D2) ^ y * ((2 * D1) ^ x * (2 * D3) ^ z) := by ring
      · apply hcancel (k₁ := x) (k₂ := y - y') (k₃ := z) (l₁ := x') (l₃ := z') (Nat.sub_pos_of_lt hgt)
        apply mul_left_cancel₀ (pow_ne_zero y' (by positivity : 2 * D2 ≠ 0))
        calc (2 * D2) ^ y' * ((2 * D1) ^ x * (2 * D2) ^ (y - y') * (2 * D3) ^ z)
            = (2 * D1) ^ x * ((2 * D2) ^ y' * (2 * D2) ^ (y - y')) * (2 * D3) ^ z := by ring
          _ = (2 * D1) ^ x * (2 * D2) ^ y * (2 * D3) ^ z := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
          _ = (2 * D1) ^ x' * (2 * D2) ^ y' * (2 * D3) ^ z' := hcross.symm
          _ = (2 * D2) ^ y' * ((2 * D1) ^ x' * (2 * D3) ^ z') := by ring
    subst hyy'
    -- Step 2: `x = x'` via `D3 / D1 > 1`
    have hxz : x + z = x' + z' := by omega
    have h13 : D1⁻¹ ^ x * D3⁻¹ ^ z = D1⁻¹ ^ x' * D3⁻¹ ^ z' := by
      apply mul_right_cancel₀ (pow_ne_zero y (inv_ne_zero (ne_of_gt hD2)))
      linarith
    have hratio : 1 < D3 / D1 := (one_lt_div hD1).mpr (lt_trans hD.2.1 hD.2.2)
    have hrew : ∀ u v : ℕ, u + v = x + z → D1⁻¹ ^ u * D3⁻¹ ^ v = D3⁻¹ ^ (x + z) * (D3 / D1) ^ u := by
      intro u v huv
      rw [← huv, pow_add, div_pow]; simp only [inv_pow]
      field_simp [ne_of_gt hD1, ne_of_gt hD3]
    rw [hrew x z rfl, hrew x' z' hxz.symm] at h13
    have hpow := mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero (ne_of_gt hD3))) h13
    have hxx' : x = x' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (pow_lt_pow_right₀ hratio hlt) hpow
      · exact ne_of_gt (pow_lt_pow_right₀ hratio hgt) hpow
    exact ⟨hxx', rfl, by omega⟩
  -- Helper: Type 2-adj `(a, a, y, z)` (`y, z < a`) vs Type 1 `(a, x', y', z')` (`x', y', z' < a`) is IMPOSSIBLE!
  have hT2a_vs_T1 : ∀ {y z x' y' z' : ℕ},
      y < a → z < a → x' < a → y' < a → z' < a →
      2 * a + y + z = n → a + x' + y' + z' = n →
      max (a + y) (a + z) = max (a + y') (x' + z') →
      D1⁻¹ ^ a * D2⁻¹ ^ y * D3⁻¹ ^ z + D1⁻¹ ^ y * D2⁻¹ ^ z * D3⁻¹ ^ a =
      D1⁻¹ ^ x' * D2⁻¹ ^ y' * D3⁻¹ ^ z' → False := by
    intro y z x' y' z' hy hz hx' hy' hz' hs1 hs2 h5 heq
    have hD13 : 1 < D3 / D1 := (one_lt_div hD1).mpr (lt_trans hD.2.1 hD.2.2)
    have hE13 : 1 < E1 / E3 := (one_lt_div hE3).mpr (lt_trans hE.2.1 hE.2.2)
    -- Multiply `heq` by `2^{n-a}` and clear `2*D1, 2*D2, 2*D3` to lift to `R15`!
    have hR15_eq :
        let Y := max (max y z) y'
        let lhs := R15.add
          (R15.mul (R15.mul (R15.pow rD1 0) (R15.pow rD2 (Y - y))) (R15.pow rD3 (a - z)))
          (R15.mul (R15.mul (R15.pow rD1 (a - y)) (R15.pow rD2 (Y - z))) (R15.pow rD3 0))
        let rhs := R15.mul (R15.mul (R15.pow rD1 (a - x')) (R15.pow rD2 (Y - y'))) (R15.pow rD3 (a - z'))
        lhs = rhs := by
      intro Y lhs rhs
      apply R15.eval_injective
      have hscaled :
          ((2 * D1) ^ a)⁻¹ * ((2 * D2) ^ y)⁻¹ * ((2 * D3) ^ z)⁻¹ +
          ((2 * D1) ^ y)⁻¹ * ((2 * D2) ^ z)⁻¹ * ((2 * D3) ^ a)⁻¹ =
          ((2 * D1) ^ x')⁻¹ * ((2 * D2) ^ y')⁻¹ * ((2 * D3) ^ z')⁻¹ := by
        have h1 := h2pow a y z (by omega)
        have h2 := h2pow y z a (by omega)
        have h3 := h2pow x' y' z' (by omega)
        have hm := congrArg (fun u => ((2 : ℝ) ^ (n - a))⁻¹ * u) heq
        rw [mul_add, h1, h2, h3] at hm
        exact hm
      have hmul := congrArg (fun u => (2 * D1) ^ a * (2 * D2) ^ Y * (2 * D3) ^ a * u) hscaled
      have hpow_inv : ∀ {r : ℝ} {p q : ℕ}, r ≠ 0 → q ≤ p → r ^ p * (r ^ q)⁻¹ = r ^ (p - q) := by
        intro r p q hr hqp
        have hp : p = q + (p - q) := (Nat.add_sub_of_le hqp).symm
        conv_lhs => rw [hp, pow_add]
        field_simp [hr]
      have hterm : ∀ k₁ k₂ k₃ : ℕ, k₁ ≤ a → k₂ ≤ Y → k₃ ≤ a →
          (2 * D1) ^ a * (2 * D2) ^ Y * (2 * D3) ^ a *
            (((2 * D1) ^ k₁)⁻¹ * ((2 * D2) ^ k₂)⁻¹ * ((2 * D3) ^ k₃)⁻¹) =
          (2 * D1) ^ (a - k₁) * (2 * D2) ^ (Y - k₂) * (2 * D3) ^ (a - k₃) := by
        intro k₁ k₂ k₃ hk₁ hk₂ hk₃
        have h1ne : 2 * D1 ≠ 0 := by positivity
        have h2ne : 2 * D2 ≠ 0 := by positivity
        have h3ne : 2 * D3 ≠ 0 := by positivity
        calc (2 * D1) ^ a * (2 * D2) ^ Y * (2 * D3) ^ a *
              (((2 * D1) ^ k₁)⁻¹ * ((2 * D2) ^ k₂)⁻¹ * ((2 * D3) ^ k₃)⁻¹)
            = ((2 * D1) ^ a * ((2 * D1) ^ k₁)⁻¹) *
              ((2 * D2) ^ Y * ((2 * D2) ^ k₂)⁻¹) *
              ((2 * D3) ^ a * ((2 * D3) ^ k₃)⁻¹) := by ring
          _ = (2 * D1) ^ (a - k₁) * (2 * D2) ^ (Y - k₂) * (2 * D3) ^ (a - k₃) := by
                rw [hpow_inv h1ne hk₁, hpow_inv h2ne hk₂, hpow_inv h3ne hk₃]
      have hyY : y ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
      have hzY : z ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
      have hy'Y : y' ≤ Y := le_max_right _ _
      rw [mul_add, hterm a y z le_rfl hyY (le_of_lt hz),
          hterm y z a (le_of_lt hy) hzY le_rfl,
          hterm x' y' z' (le_of_lt hx') hy'Y (le_of_lt hz'), Nat.sub_self] at hmul
      simp only [lhs, rhs, R15.eval_add, R15.eval_mul _ ht1, R15.eval_pow _ ht1, hr1, hr2, hr3]
      exact hmul
    -- Helper: `D1^{-a} D2^{-y} D3^{-z} > D1^{-x'} D2^{-y} D3^{-z'}` when `x' + z' = a + z` and `x' < a`
    have hgt_D : ∀ {u v u' v' : ℕ}, u' + v' = a + v → u' < a →
        D1⁻¹ ^ u' * D2⁻¹ ^ u * D3⁻¹ ^ v' < D1⁻¹ ^ a * D2⁻¹ ^ u * D3⁻¹ ^ v := by
      intro u v u' v' hsum_uv hu'
      have hrew : ∀ p q : ℕ, p + q = a + v →
          D1⁻¹ ^ p * D2⁻¹ ^ u * D3⁻¹ ^ q = D2⁻¹ ^ u * D3⁻¹ ^ (a + v) * (D3 / D1) ^ p := by
        intro p q hpq
        rw [← hpq, pow_add, div_pow]; simp only [inv_pow]
        field_simp [ne_of_gt hD1, ne_of_gt hD2, ne_of_gt hD3]
      rw [hrew u' v' hsum_uv, hrew a v rfl]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hD13 hu') (by positivity)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · -- Case (iii) `y < z`: `toF9` forces `y' = z`, then Galois `t_gal` contradicts!
      have hy'z : y' = z := by
        by_contra hne
        have hf9 := congrArg R15.toF9 hR15_eq
        set Y := max (max y z) y'
        simp only [R15.toF9_add, R15.toF9_mul, R15.toF9_pow, hF9_2] at hf9
        have h1_one : F9.pow rD1.toF9 0 = F9.one := rfl
        have h3_one : F9.pow rD3.toF9 0 = F9.one := rfl
        have h2_one : F9.pow F9.zero 0 = F9.one := rfl
        have h1_ne0 : F9.one ≠ F9.zero := by decide
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- `y' < z`: `Y = z`, so `Y - y > 0`, `Y - z = 0`, `Y - y' > 0` → `0 + nz = 0`!
          have hY : Y = z := by dsimp [Y]; omega
          rw [hY, Nat.sub_self, h2_one,
              F9.zero_pow (k := z - y) (by omega), F9.zero_pow (k := z - y') (by omega),
              F9.mul_zero, F9.zero_mul, F9.zero_add, F9.mul_zero, F9.zero_mul] at hf9
          have hnz := F9.mul_ne_zero (F9.mul_ne_zero (F9.pow_ne_zero hF9_1 (a - y)) h1_ne0)
            (F9.pow_ne_zero hF9_3 0)
          exact hnz hf9
        · -- `z < y'`: `Y = y'`, so `Y - y > 0`, `Y - z > 0`, `Y - y' = 0` → `0 + 0 = nz`!
          have hY : Y = y' := by dsimp [Y]; omega
          rw [hY, Nat.sub_self, h2_one,
              F9.zero_pow (k := y' - y) (by omega), F9.zero_pow (k := y' - z) (by omega),
              F9.mul_zero, F9.zero_mul, F9.mul_zero, F9.zero_mul, F9.add_zero] at hf9
          have hnz := F9.mul_ne_zero (F9.mul_ne_zero (F9.pow_ne_zero hF9_1 (a - x')) h1_ne0)
            (F9.pow_ne_zero hF9_3 (a - z'))
          exact hnz hf9.symm
      -- Apply Galois embedding `R15.eval t_gal` to `hR15_eq`!
      have hgal := congrArg (R15.eval t_gal) hR15_eq
      set Y := max (max y z) y'
      simp only [R15.eval_add, R15.eval_mul _ ht_gal, R15.eval_pow _ ht_gal, hg1, hg2, hg3] at hgal
      -- Note total degree of every term in `hgal` has the same parity `(2a + Y) - (n - a)`!
      -- Divide by `(-2)^(2a + Y - (n - a))` (Wait: compute exact sign of each of the 3 terms:
      -- `(0 + (Y - y) + (a - z)) = a + Y - y - z = 3a + Y - n`,
      -- `((a - y) + (Y - z) + 0) = a + Y - y - z = 3a + Y - n`,
      -- `((a - x') + (Y - y') + (a - z')) = 2a + Y - (x' + y' + z') = 3a + Y - n`!
      -- ALL THREE TERMS HAVE THE EXACT SAME POWER OF `-2`!!)
      have hdeg1 : (Y - y) + (a - z) = 3 * a + Y - n := by omega
      have hdeg2 : (a - y) + (Y - z) = 3 * a + Y - n := by omega
      have hdeg3 : (a - x') + (Y - y') + (a - z') = 3 * a + Y - n := by omega
      have hfactor_E : ∀ p q r : ℕ, p + q + r = 3 * a + Y - n →
          (-(2 * E1)) ^ p * (-(2 * E2)) ^ q * (-(2 * E3)) ^ r =
          (-2 : ℝ) ^ (3 * a + Y - n) * (E1 ^ p * E2 ^ q * E3 ^ r) := by
        intro p q r hpqr
        rw [← hpqr, pow_add, pow_add]
        have h1 : -(2 * E1) = (-2 : ℝ) * E1 := by ring
        have h2 : -(2 * E2) = (-2 : ℝ) * E2 := by ring
        have h3 : -(2 * E3) = (-2 : ℝ) * E3 := by ring
        rw [h1, h2, h3, mul_pow, mul_pow, mul_pow]; ring
      rw [hfactor_E 0 (Y - y) (a - z) (by omega),
          hfactor_E (a - y) (Y - z) 0 (by omega),
          hfactor_E (a - x') (Y - y') (a - z') hdeg3, ← mul_add] at hgal
      have hEeq := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-2 : ℝ) ≠ 0)) hgal
      -- Now divide by `E1^a * E2^Y * E3^a`!
      have hEinv : E1⁻¹ ^ a * E2⁻¹ ^ y * E3⁻¹ ^ z + E1⁻¹ ^ y * E2⁻¹ ^ z * E3⁻¹ ^ a =
          E1⁻¹ ^ x' * E2⁻¹ ^ y' * E3⁻¹ ^ z' := by
        have hm := congrArg (fun u => E1⁻¹ ^ a * E2⁻¹ ^ Y * E3⁻¹ ^ a * u) hEeq
        have htermE : ∀ k₁ k₂ k₃ : ℕ, k₁ ≤ a → k₂ ≤ Y → k₃ ≤ a →
            E1⁻¹ ^ a * E2⁻¹ ^ Y * E3⁻¹ ^ a * (E1 ^ (a - k₁) * E2 ^ (Y - k₂) * E3 ^ (a - k₃)) =
            E1⁻¹ ^ k₁ * E2⁻¹ ^ k₂ * E3⁻¹ ^ k₃ := by
          intro k₁ k₂ k₃ hk₁ hk₂ hk₃
          have h1ne : E1 ≠ 0 := ne_of_gt hE1
          have h2ne : E2 ≠ 0 := ne_of_gt hE2
          have h3ne : E3 ≠ 0 := ne_of_gt hE3
          have heq1 : E1⁻¹ ^ a * E1 ^ (a - k₁) = E1⁻¹ ^ k₁ := by
            have : a = k₁ + (a - k₁) := (Nat.add_sub_of_le hk₁).symm
            simp only [inv_pow]; conv_lhs => rw [this, pow_add]
            rw [Nat.add_sub_cancel_left]; field_simp [h1ne]
          have heq2 : E2⁻¹ ^ Y * E2 ^ (Y - k₂) = E2⁻¹ ^ k₂ := by
            have : Y = k₂ + (Y - k₂) := (Nat.add_sub_of_le hk₂).symm
            simp only [inv_pow]; conv_lhs => rw [this, pow_add]
            rw [Nat.add_sub_cancel_left]; field_simp [h2ne]
          have heq3 : E3⁻¹ ^ a * E3 ^ (a - k₃) = E3⁻¹ ^ k₃ := by
            have : a = k₃ + (a - k₃) := (Nat.add_sub_of_le hk₃).symm
            simp only [inv_pow]; conv_lhs => rw [this, pow_add]
            rw [Nat.add_sub_cancel_left]; field_simp [h3ne]
          calc E1⁻¹ ^ a * E2⁻¹ ^ Y * E3⁻¹ ^ a * (E1 ^ (a - k₁) * E2 ^ (Y - k₂) * E3 ^ (a - k₃))
              = (E1⁻¹ ^ a * E1 ^ (a - k₁)) * (E2⁻¹ ^ Y * E2 ^ (Y - k₂)) * (E3⁻¹ ^ a * E3 ^ (a - k₃)) := by ring
            _ = E1⁻¹ ^ k₁ * E2⁻¹ ^ k₂ * E3⁻¹ ^ k₃ := by rw [heq1, heq2, heq3]
        have hyY : y ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
        have hzY : z ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
        have hy'Y : y' ≤ Y := le_max_right _ _
        have h01 : a - a = 0 := Nat.sub_self a
        rw [mul_add, ← h01, htermE a y z le_rfl hyY (le_of_lt hz),
            htermE y z a (le_of_lt hy) hzY le_rfl,
            htermE x' y' z' (le_of_lt hx') hy'Y (le_of_lt hz')] at hm
        exact hm
      -- Now `y' = z`, `x' + z' = a + y`, `z' < a`, and `E1 / E3 > 1` gives strict inequality!
      have hpos1 : 0 < E1⁻¹ ^ a * E2⁻¹ ^ y * E3⁻¹ ^ z := by positivity
      have hrewE : ∀ p q : ℕ, p + q = a + y →
          E1⁻¹ ^ p * E2⁻¹ ^ z * E3⁻¹ ^ q = E2⁻¹ ^ z * E1⁻¹ ^ (a + y) * (E1 / E3) ^ q := by
        intro p q hpq
        rw [← hpq, pow_add, div_pow]; simp only [inv_pow]
        field_simp [ne_of_gt hE1, ne_of_gt hE2, ne_of_gt hE3]
      have hsum_xz : x' + z' = a + y := by omega
      have hltE : E1⁻¹ ^ x' * E2⁻¹ ^ y' * E3⁻¹ ^ z' < E1⁻¹ ^ y * E2⁻¹ ^ z * E3⁻¹ ^ a := by
        rw [hy'z, hrewE x' z' hsum_xz, hrewE y a (by omega)]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hE13 hz') (by positivity)
      linarith
    · -- Case (i) `y = z`: `h5` forces `y' = y` and `x' + z' = a + y` (`x' < a`)
      have hy'y : y' = y := by omega
      have hpos2 : 0 < D1⁻¹ ^ y * D2⁻¹ ^ y * D3⁻¹ ^ a := by positivity
      have hlt := hgt_D (u := y) (v := y) (u' := x') (v' := z') (by omega) hx'
      rw [hy'y] at heq
      linarith
    · -- Case (ii) `z < y`: `toF9` forces `y' = y`, then `D3 / D1 > 1` contradicts!
      have hy'y : y' = y := by
        by_contra hne
        have hf9 := congrArg R15.toF9 hR15_eq
        set Y := max (max y z) y'
        simp only [R15.toF9_add, R15.toF9_mul, R15.toF9_pow, hF9_2] at hf9
        have h2_one : F9.pow F9.zero 0 = F9.one := rfl
        have h1_ne0 : F9.one ≠ F9.zero := by decide
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hY : Y = y := by dsimp [Y]; omega
          rw [hY, Nat.sub_self, h2_one,
              F9.zero_pow (k := y - z) (by omega), F9.zero_pow (k := y - y') (by omega),
              F9.mul_zero, F9.zero_mul, F9.add_zero, F9.mul_zero, F9.zero_mul] at hf9
          have hnz := F9.mul_ne_zero (F9.mul_ne_zero (F9.pow_ne_zero hF9_1 0) h1_ne0)
            (F9.pow_ne_zero hF9_3 (a - z))
          exact hnz hf9
        · have hY : Y = y' := by dsimp [Y]; omega
          rw [hY, Nat.sub_self, h2_one,
              F9.zero_pow (k := y' - y) (by omega), F9.zero_pow (k := y' - z) (by omega),
              F9.mul_zero, F9.zero_mul, F9.mul_zero, F9.zero_mul, F9.add_zero] at hf9
          have hnz := F9.mul_ne_zero (F9.mul_ne_zero (F9.pow_ne_zero hF9_1 (a - x')) h1_ne0)
            (F9.pow_ne_zero hF9_3 (a - z'))
          exact hnz hf9.symm
      have hpos2 : 0 < D1⁻¹ ^ y * D2⁻¹ ^ z * D3⁻¹ ^ a := by positivity
      have hlt := hgt_D (u := y) (v := z) (u' := x') (v' := z') (by omega) hx'
      rw [hy'y] at heq
      linarith
  -- Helper: symmetric `D1^{-x} D3^{-y} + D1^{-y} D3^{-x}` is strictly increasing in `|x - y|`
  -- when `x + y = S` is fixed!
  have hcosh_strict : ∀ {S x y x' y' : ℕ}, x + y = S → x' + y' = S →
      (x' < x ∧ y < y' ∧ y' ≤ x') ∨ (y' < x ∧ y < x' ∧ x' ≤ y') →
      D1⁻¹ ^ x' * D3⁻¹ ^ y' + D1⁻¹ ^ y' * D3⁻¹ ^ x' <
      D1⁻¹ ^ x * D3⁻¹ ^ y + D1⁻¹ ^ y * D3⁻¹ ^ x := by
    intro S x y x' y' h1 h2 hcase
    -- Algebraic factorization: `(u^x v^y + u^y v^x) - (u^{x'} v^{y'} + u^{y'} v^{x'}) =
    -- (u^{x - x'} - v^{x - x'}) * (u^{x'} v^y - u^y v^{x'})` when `y < y' ≤ x' < x`!
    -- Even cleaner: write `u = D1⁻¹ > v = D3⁻¹ > 0`, and check `(u^x v^y + u^y v^x) - (u^{x'} v^{y'} + u^{y'} v^{x'}) > 0`!
    set u := D1⁻¹
    set v := D3⁻¹
    have hv : 0 < v := inv_pos.mpr hD3
    have hvu : v < u := inv_strictAnti₀ hD1 (lt_trans hD.2.1 hD.2.2)
    have hcore : ∀ {p q p' q' : ℕ}, p + q = S → p' + q' = S → q < q' → q' ≤ p' → p' < p →
        u ^ p' * v ^ q' + u ^ q' * v ^ p' < u ^ p * v ^ q + u ^ q * v ^ p := by
      intro p q p' q' hpq hp'q' hqq' hq'p' hp'p
      have hd1 : p - p' = q' - q := by omega
      have hfac : (u ^ p * v ^ q + u ^ q * v ^ p) - (u ^ p' * v ^ q' + u ^ q' * v ^ p') =
          (u ^ (p - p') - v ^ (p - p')) * (u ^ p' * v ^ q - u ^ q * v ^ p') := by
        have hp : p = (p - p') + p' := (Nat.sub_add_cancel (le_of_lt hp'p)).symm
        have hq' : q' = (p - p') + q := by omega
        conv_lhs => rw [hp, hq', pow_add, pow_add, pow_add, pow_add]
        ring
      have hpos1 : 0 < u ^ (p - p') - v ^ (p - p') :=
        sub_pos.mpr (pow_lt_pow_left₀ hvu (le_of_lt hv) (by omega))
      have hpos2 : 0 < u ^ p' * v ^ q - u ^ q * v ^ p' := by
        have hqp' : q < p' := lt_of_lt_of_le hqq' hq'p'
        have hrew : u ^ p' * v ^ q - u ^ q * v ^ p' =
            u ^ q * v ^ q * (u ^ (p' - q) - v ^ (p' - q)) := by
          have hp' : p' = q + (p' - q) := (Nat.add_sub_of_le (le_of_lt hqp')).symm
          conv_lhs => rw [hp', pow_add, pow_add]
          ring
        rw [hrew]
        exact mul_pos (by positivity) (sub_pos.mpr (pow_lt_pow_left₀ hvu (le_of_lt hv) (by omega)))
      have hdiff : 0 < (u ^ p * v ^ q + u ^ q * v ^ p) - (u ^ p' * v ^ q' + u ^ q' * v ^ p') := by
        rw [hfac]; exact mul_pos hpos1 hpos2
      linarith
    rcases hcase with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    · exact hcore h1 h2 h2' h3' h1'
    · rw [add_comm (u ^ x' * v ^ y')]
      exact hcore h1 (by omega) h2' h3' h1'
  -- Now split into Regime I (`max(a + c, b + d) = 2a`) vs Regime II (`max(a + c, b + d) < 2a`)!
  by_cases hreg : max (a + c) (b + d) = 2 * a
  · -- **Regime I:** `c = a ∨ (b = a ∧ d = a)` (and same for `b', c', d'`).
    have hreg' : max (a + c') (b' + d') = 2 * a := by rw [← hxi5]; exact hreg
    -- Subcase Type 4 (`b = a ∧ c = a ∧ d = a`):
    by_cases h4 : b = a ∧ c = a ∧ d = a
    · left; omega
    by_cases h4' : b' = a ∧ c' = a ∧ d' = a
    · left; omega
    -- Subcase Type 3 (three equal to `a`):
    have hT3_eq : ∀ {x y z : ℕ}, x ≤ a → y ≤ a → z ≤ a → a + x + y + z = n →
        (x = a ∧ y = a ∧ z < a) ∨ (x = a ∧ z = a ∧ y < a) ∨ (y = a ∧ z = a ∧ x < a) →
        (D1⁻¹ ^ x * D2⁻¹ ^ y * D3⁻¹ ^ z +
         (if x = a then D1⁻¹ ^ y * D2⁻¹ ^ z * D3⁻¹ ^ a else 0) +
         (if y = a then D1⁻¹ ^ z * D2⁻¹ ^ a * D3⁻¹ ^ x else 0) +
         (if z = a then D1⁻¹ ^ a * D2⁻¹ ^ x * D3⁻¹ ^ y else 0)) =
        D2⁻¹ ^ a * (D1⁻¹ ^ a * D3⁻¹ ^ (n - 3 * a) + D1⁻¹ ^ (n - 3 * a) * D3⁻¹ ^ a) +
        D1⁻¹ ^ a * D2⁻¹ ^ (n - 3 * a) * D3⁻¹ ^ a := by
      intro x y z hx hy hz hsum h3
      rcases h3 with ⟨hx_eq, hy_eq, hlt⟩ | ⟨hx_eq, hz_eq, hlt⟩ | ⟨hy_eq, hz_eq, hlt⟩
      · have hval : z = n - 3 * a := by omega
        split_ifs <;> first | omega | (rw [hx_eq, hy_eq, hval]; ring)
      · have hval : y = n - 3 * a := by omega
        split_ifs <;> first | omega | (rw [hx_eq, hz_eq, hval]; ring)
      · have hval : x = n - 3 * a := by omega
        split_ifs <;> first | omega | (rw [hy_eq, hz_eq, hval]; ring)
    have hT2o_eq : ∀ {x y z : ℕ}, x < a → y = a → z < a →
        (D1⁻¹ ^ x * D2⁻¹ ^ y * D3⁻¹ ^ z +
         (if x = a then D1⁻¹ ^ y * D2⁻¹ ^ z * D3⁻¹ ^ a else 0) +
         (if y = a then D1⁻¹ ^ z * D2⁻¹ ^ a * D3⁻¹ ^ x else 0) +
         (if z = a then D1⁻¹ ^ a * D2⁻¹ ^ x * D3⁻¹ ^ y else 0)) =
        D2⁻¹ ^ a * (D1⁻¹ ^ x * D3⁻¹ ^ z + D1⁻¹ ^ z * D3⁻¹ ^ x) := by
      intro x y z hx hy hz
      simp only [hy, ↓reduceIte, ne_of_lt hx, ne_of_lt hz, add_zero]; ring
    have hT3_gt_T2o : ∀ {u x' z' : ℕ}, u < a → x' < a → z' < a → x' + z' = a + u →
        D2⁻¹ ^ a * (D1⁻¹ ^ x' * D3⁻¹ ^ z' + D1⁻¹ ^ z' * D3⁻¹ ^ x') <
        D2⁻¹ ^ a * (D1⁻¹ ^ a * D3⁻¹ ^ u + D1⁻¹ ^ u * D3⁻¹ ^ a) +
        D1⁻¹ ^ a * D2⁻¹ ^ u * D3⁻¹ ^ a := by
      intro u x' z' hu hx' hz' hsum_xz
      have hpos_extra : 0 < D1⁻¹ ^ a * D2⁻¹ ^ u * D3⁻¹ ^ a := by positivity
      have hlt_pair : D1⁻¹ ^ x' * D3⁻¹ ^ z' + D1⁻¹ ^ z' * D3⁻¹ ^ x' <
          D1⁻¹ ^ a * D3⁻¹ ^ u + D1⁻¹ ^ u * D3⁻¹ ^ a := by
        apply hcosh_strict (S := a + u) rfl hsum_xz
        by_cases hle : z' ≤ x'
        · left; omega
        · right; omega
      have hmul := mul_lt_mul_of_pos_left hlt_pair (pow_pos (inv_pos.mpr hD2) a)
      linarith
    have hs_type : ((b = a ∧ c = a ∧ d < a) ∨ (b = a ∧ d = a ∧ c < a) ∨ (c = a ∧ d = a ∧ b < a)) ∨
        (b < a ∧ c = a ∧ d < a) := by omega
    have ht_type : ((b' = a ∧ c' = a ∧ d' < a) ∨ (b' = a ∧ d' = a ∧ c' < a) ∨ (c' = a ∧ d' = a ∧ b' < a)) ∨
        (b' < a ∧ c' = a ∧ d' < a) := by omega
    rcases hs_type with hs3 | ⟨hblt, hceq, hdlt⟩
    · rcases ht_type with ht3 | ⟨hb'lt, hc'eq, hd'lt⟩
      · -- Both Type 3: unique `C_4`-orbit!
        rcases hs3 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
          rcases ht3 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
        · left; omega
      · -- `s` Type 3, `t` Type 2-opp: contradiction via `hT3_gt_T2o`!
        rw [hT3_eq hb hc hd hsum1 hs3, hT2o_eq hb'lt hc'eq hd'lt] at hC
        have hu : n - 3 * a < a := by
          rcases hs3 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have hlt := hT3_gt_T2o hu hb'lt hd'lt (by omega)
        linarith
    · rcases ht_type with ht3 | ⟨hb'lt, hc'eq, hd'lt⟩
      · -- `s` Type 2-opp, `t` Type 3: symmetric contradiction!
        rw [hT2o_eq hblt hceq hdlt, hT3_eq hb' hc' hd' hsum2 ht3] at hC
        have hu : n - 3 * a < a := by
          rcases ht3 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have hlt := hT3_gt_T2o hu hblt hdlt (by omega)
        linarith
      · -- Both Type 2-opp: `hcosh_strict` forces `{b, d} = {b', d'}`!
        rw [hT2o_eq hblt hceq hdlt, hT2o_eq hb'lt hc'eq hd'lt] at hC
        have hpair := mul_left_cancel₀ (pow_ne_zero a (inv_ne_zero (ne_of_gt hD2))) hC
        have hsum_bd : b + d = b' + d' := by omega
        have hbd : (b = b' ∧ d = d') ∨ (b = d' ∧ d = b') := by
          by_contra hne; push Not at hne
          -- Compare `max b d` vs `max b' d'`
          by_cases hgt : max b' d' < max b d
          · have hlt := hcosh_strict (S := b + d) (x := max b d) (y := min b d)
              (x' := b') (y' := d') (max_add_min b d) hsum_bd.symm
              (by by_cases h1 : d' ≤ b' <;> [left; right] <;> omega)
            have hsym : D1⁻¹ ^ max b d * D3⁻¹ ^ min b d + D1⁻¹ ^ min b d * D3⁻¹ ^ max b d =
                D1⁻¹ ^ b * D3⁻¹ ^ d + D1⁻¹ ^ d * D3⁻¹ ^ b := by
              rcases le_total b d with h | h <;> simp [h, add_comm]
            linarith
          · have hgt' : max b d < max b' d' := by omega
            have hlt := hcosh_strict (S := b' + d') (x := max b' d') (y := min b' d')
              (x' := b) (y' := d) (max_add_min b' d') hsum_bd
              (by by_cases h1 : d ≤ b <;> [left; right] <;> omega)
            have hsym : D1⁻¹ ^ max b' d' * D3⁻¹ ^ min b' d' + D1⁻¹ ^ min b' d' * D3⁻¹ ^ max b' d' =
                D1⁻¹ ^ b' * D3⁻¹ ^ d' + D1⁻¹ ^ d' * D3⁻¹ ^ b' := by
              rcases le_total b' d' with h | h <;> simp [h, add_comm]
            linarith
        rcases hbd with ⟨hb1, hd1⟩ | ⟨hb1, hd1⟩
        · left; exact ⟨hb1, by omega, hd1⟩
        · right; right; left; exact ⟨hd1.symm, hc'eq, hb1.symm, hceq⟩
  · -- **Regime II:** `max(a + c, b + d) < 2a` → ONLY Type 1 (`b,c,d < a`) or Type 2-adj (`b=a, c,d<a` or `d=a, b,c<a`)!
    have hreg' : max (a + c') (b' + d') ≠ 2 * a := by rw [← hxi5]; exact hreg
    have hclt : c < a := by omega
    have hc'lt : c' < a := by omega
    have hnot_bd : ¬ (b = a ∧ d = a) := by omega
    have hnot_bd' : ¬ (b' = a ∧ d' = a) := by omega
    simp only [ne_of_lt hclt, ne_of_lt hc'lt, ↓reduceIte, add_zero] at hC
    -- Normalize any `d = a` Type 2-adj `(a, b, c, a)` to `(a, a, b, c)` algebraically!
    -- Notice: if `b < a ∧ d = a`, `C(a, b, c, a) = D1^{-b} D2^{-c} D3^{-a} + D1^{-a} D2^{-b} D3^{-c} = C(a, a, b, c)`!
    -- Helper: Type 2-adj vs Type 2-adj separation (`(a, a, y, z)` vs `(a, a, y', z')`)
    have hT2a_T2a : ∀ {y z y' z' : ℕ}, y < a → z < a → y' < a → z' < a →
        2 * a + y + z = n → 2 * a + y' + z' = n →
        max (a + y) (a + z) = max (a + y') (a + z') →
        D1⁻¹ ^ a * D2⁻¹ ^ y * D3⁻¹ ^ z + D1⁻¹ ^ y * D2⁻¹ ^ z * D3⁻¹ ^ a =
        D1⁻¹ ^ a * D2⁻¹ ^ y' * D3⁻¹ ^ z' + D1⁻¹ ^ y' * D2⁻¹ ^ z' * D3⁻¹ ^ a →
        y = y' ∧ z = z' := by
      intro y z y' z' hy hz hy' hz' hs1 hs2 h5 heq
      have hpair : (y = y' ∧ z = z') ∨ (y = z' ∧ z = y') := by omega
      rcases hpair with h | ⟨rfl, rfl⟩
      · exact h
      · -- Compare `(y, z)` vs `(z, y)` when `y ≠ z`: both summands strictly separate!
        have hstrict : ∀ {p q : ℕ}, q < p →
            D1⁻¹ ^ a * D2⁻¹ ^ q * D3⁻¹ ^ p + D1⁻¹ ^ q * D2⁻¹ ^ p * D3⁻¹ ^ a <
            D1⁻¹ ^ a * D2⁻¹ ^ p * D3⁻¹ ^ q + D1⁻¹ ^ p * D2⁻¹ ^ q * D3⁻¹ ^ a := by
          intro p q hqp
          have h23 : 1 < D3 / D2 := (one_lt_div hD2).mpr hD.2.2
          have h12 : 1 < D2 / D1 := (one_lt_div hD1).mpr hD.2.1
          have ht1 : D1⁻¹ ^ a * D2⁻¹ ^ q * D3⁻¹ ^ p < D1⁻¹ ^ a * D2⁻¹ ^ p * D3⁻¹ ^ q := by
            have hrew : ∀ u v : ℕ, u + v = p + q →
                D1⁻¹ ^ a * D2⁻¹ ^ u * D3⁻¹ ^ v = D1⁻¹ ^ a * D3⁻¹ ^ (p + q) * (D3 / D2) ^ u := by
              intro u v huv; rw [← huv, pow_add, div_pow]; simp only [inv_pow]; field_simp [ne_of_gt hD1, ne_of_gt hD2, ne_of_gt hD3]
            rw [hrew q p (by omega), hrew p q rfl]
            exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h23 hqp) (by positivity)
          have ht2 : D1⁻¹ ^ q * D2⁻¹ ^ p * D3⁻¹ ^ a < D1⁻¹ ^ p * D2⁻¹ ^ q * D3⁻¹ ^ a := by
            have hrew : ∀ u v : ℕ, u + v = p + q →
                D1⁻¹ ^ u * D2⁻¹ ^ v * D3⁻¹ ^ a = D3⁻¹ ^ a * D2⁻¹ ^ (p + q) * (D2 / D1) ^ u := by
              intro u v huv; rw [← huv, pow_add, div_pow]; simp only [inv_pow]; field_simp [ne_of_gt hD1, ne_of_gt hD2, ne_of_gt hD3]
            rw [hrew q p (by omega), hrew p q rfl]
            exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h12 hqp) (by positivity)
          linarith
        rcases lt_trichotomy z y with hlt | heq_yz | hgt
        · exfalso; linarith [hstrict hlt]
        · exact ⟨heq_yz.symm, heq_yz⟩
        · exfalso; linarith [hstrict hgt]
    by_cases hsb : b = a
    · have hdlt : d < a := by omega
      simp only [hsb, ne_of_lt hdlt, ↓reduceIte, add_zero] at hC
      by_cases htb : b' = a
      · have hd'lt : d' < a := by omega
        simp only [htb, ne_of_lt hd'lt, ↓reduceIte, add_zero] at hC
        have ⟨hc_eq, hd_eq⟩ := hT2a_T2a hclt hdlt hc'lt hd'lt (by omega) (by omega)
          (by rwa [hsb, htb] at hxi5) hC
        left; exact ⟨by omega, hc_eq, hd_eq⟩
      · by_cases htd : d' = a
        · have hb'lt : b' < a := by omega
          simp only [htb, htd, ↓reduceIte, add_zero] at hC
          have hC' : D1⁻¹ ^ a * D2⁻¹ ^ c * D3⁻¹ ^ d + D1⁻¹ ^ c * D2⁻¹ ^ d * D3⁻¹ ^ a =
              D1⁻¹ ^ a * D2⁻¹ ^ b' * D3⁻¹ ^ c' + D1⁻¹ ^ b' * D2⁻¹ ^ c' * D3⁻¹ ^ a := by linarith
          have ⟨h1, h2⟩ := hT2a_T2a hclt hdlt hb'lt hc'lt (by omega) (by omega)
            (by rw [hsb, htd, max_comm (a + c') (b' + a), add_comm b' a] at hxi5; exact hxi5) hC'
          right; left; exact ⟨h1.symm, h2.symm, htd, hsb⟩
        · have hb'lt : b' < a := by omega
          have hd'lt : d' < a := by omega
          simp only [htb, htd, ↓reduceIte, add_zero] at hC
          exact False.elim (hT2a_vs_T1 hclt hdlt hb'lt hc'lt hd'lt (by omega) hsum2
            (by rwa [hsb] at hxi5) hC)
    · by_cases hsd : d = a
      · have hblt : b < a := by omega
        simp only [hsb, hsd, ↓reduceIte, add_zero] at hC
        by_cases htb : b' = a
        · have hd'lt : d' < a := by omega
          simp only [htb, ne_of_lt hd'lt, ↓reduceIte, add_zero] at hC
          have hC' : D1⁻¹ ^ a * D2⁻¹ ^ b * D3⁻¹ ^ c + D1⁻¹ ^ b * D2⁻¹ ^ c * D3⁻¹ ^ a =
              D1⁻¹ ^ a * D2⁻¹ ^ c' * D3⁻¹ ^ d' + D1⁻¹ ^ c' * D2⁻¹ ^ d' * D3⁻¹ ^ a := by linarith
          have ⟨h1, h2⟩ := hT2a_T2a hblt hclt hc'lt hd'lt (by omega) (by omega)
            (by rw [hsd, htb, max_comm (a + c) (b + a), add_comm b a] at hxi5; exact hxi5) hC'
          right; right; right; exact ⟨htb, h1.symm, h2.symm, hsd⟩
        · by_cases htd : d' = a
          · have hb'lt : b' < a := by omega
            simp only [htb, htd, ↓reduceIte, add_zero] at hC
            have hC' : D1⁻¹ ^ a * D2⁻¹ ^ b * D3⁻¹ ^ c + D1⁻¹ ^ b * D2⁻¹ ^ c * D3⁻¹ ^ a =
                D1⁻¹ ^ a * D2⁻¹ ^ b' * D3⁻¹ ^ c' + D1⁻¹ ^ b' * D2⁻¹ ^ c' * D3⁻¹ ^ a := by linarith
            have ⟨h1, h2⟩ := hT2a_T2a hblt hclt hb'lt hc'lt (by omega) (by omega)
              (by rw [hsd, htd, max_comm (a + c) (b + a), max_comm (a + c') (b' + a),
                      add_comm b a, add_comm b' a] at hxi5; exact hxi5) hC'
            left; exact ⟨h1, h2, by omega⟩
          · have hb'lt : b' < a := by omega
            have hd'lt : d' < a := by omega
            simp only [htb, htd, ↓reduceIte, add_zero] at hC
            have hC' : D1⁻¹ ^ a * D2⁻¹ ^ b * D3⁻¹ ^ c + D1⁻¹ ^ b * D2⁻¹ ^ c * D3⁻¹ ^ a =
                D1⁻¹ ^ b' * D2⁻¹ ^ c' * D3⁻¹ ^ d' := by linarith
            exact False.elim (hT2a_vs_T1 hblt hclt hb'lt hc'lt hd'lt (by omega) hsum2
              (by rw [hsd, max_comm (a + c) (b + a), add_comm b a] at hxi5; exact hxi5) hC')
      · -- `s` is Type 1 (`b, c, d < a`)
        have hblt : b < a := by omega
        have hdlt : d < a := by omega
        simp only [hsb, hsd, ↓reduceIte, add_zero] at hC
        by_cases htb : b' = a
        · have hd'lt : d' < a := by omega
          simp only [htb, ne_of_lt hd'lt, ↓reduceIte, add_zero] at hC
          exact False.elim (hT2a_vs_T1 hc'lt hd'lt hblt hclt hdlt (by omega) hsum1
            (by rw [htb] at hxi5; exact hxi5.symm) hC.symm)
        · by_cases htd : d' = a
          · have hb'lt : b' < a := by omega
            simp only [htb, htd, ↓reduceIte, add_zero] at hC
            have hC' : D1⁻¹ ^ a * D2⁻¹ ^ b' * D3⁻¹ ^ c' + D1⁻¹ ^ b' * D2⁻¹ ^ c' * D3⁻¹ ^ a =
                D1⁻¹ ^ b * D2⁻¹ ^ c * D3⁻¹ ^ d := by linarith
            exact False.elim (hT2a_vs_T1 hb'lt hc'lt hblt hclt hdlt (by omega) hsum1
              (by rw [htd, max_comm (a + c') (b' + a), add_comm b' a] at hxi5; exact hxi5.symm) hC')
          · simp only [htb, htd, ↓reduceIte, add_zero] at hC
            left; exact hT1_T1 (by omega) (by omega) hC

/-! ### 4. Instantiating `q = 15` and `q = 30` (including pole order at `ξ_5`) -/

private lemma cos_mult_eq_R15 (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7) :
    let t := 2 * Real.cos (2 * Real.pi * (k : ℝ) / 15)
    2 * Real.cos (2 * Real.pi * (2 * k : ℝ) / 15) = t ^ 2 - 2 ∧
    2 * Real.cos (2 * Real.pi * (4 * k : ℝ) / 15) = t ^ 3 - 4 * t + 1 ∧
    2 * Real.cos (2 * Real.pi * (7 * k : ℝ) / 15) = -t ^ 3 - t ^ 2 + 3 * t + 2 := by
  intro t
  have ht := cos_two_pi_div_15_root k hk
  have h2 : 2 * Real.cos (2 * Real.pi * (2 * k : ℝ) / 15) = t ^ 2 - 2 := by
    have harg : 2 * Real.pi * (2 * (k : ℝ)) / 15 = 2 * (2 * Real.pi * (k : ℝ) / 15) := by ring
    rw [harg, Real.cos_two_mul]; dsimp [t]; ring
  have h4 : 2 * Real.cos (2 * Real.pi * (4 * k : ℝ) / 15) = t ^ 3 - 4 * t + 1 := by
    have harg : 2 * Real.pi * (4 * (k : ℝ)) / 15 = 2 * (2 * Real.pi * (2 * (k : ℝ)) / 15) := by ring
    rw [harg, Real.cos_two_mul]
    have h2' : Real.cos (2 * Real.pi * (2 * (k : ℝ)) / 15) = (t ^ 2 - 2) / 2 := by linarith
    rw [h2']
    linear_combination ht
  have h7 : 2 * Real.cos (2 * Real.pi * (7 * k : ℝ) / 15) = -t ^ 3 - t ^ 2 + 3 * t + 2 := by
    -- `2 cos(2π * 7k / 15) = 2 cos(2π * 8k / 15)` since `7k + 8k = 15k`!
    have hsym : Real.cos (2 * Real.pi * (7 * (k : ℝ)) / 15) =
        Real.cos (2 * Real.pi * (8 * (k : ℝ)) / 15) := by
      have harg : 2 * Real.pi * (8 * (k : ℝ)) / 15 =
          (k : ℝ) * (2 * Real.pi) - 2 * Real.pi * (7 * (k : ℝ)) / 15 := by ring
      have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
        have h2k : (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
        rw [h2k, Real.sin_nat_mul_pi]
      rw [harg, Real.cos_sub, Real.cos_nat_mul_two_pi, hsin]; ring
    rw [hsym]
    have harg : 2 * Real.pi * (8 * (k : ℝ)) / 15 = 2 * (2 * Real.pi * (4 * (k : ℝ)) / 15) := by ring
    rw [harg, Real.cos_two_mul]
    have h4' : Real.cos (2 * Real.pi * (4 * (k : ℝ)) / 15) = (t ^ 3 - 4 * t + 1) / 2 := by linarith
    rw [h4']
    linear_combination (t ^ 2 + t - 3) * ht
  exact ⟨h2, h4, h7⟩

private lemma q15_30_rigidity_core (q : ℕ) [NeZero q] (hq : q = 15 ∨ q = 30)
    (u0 u1 u2 u3 : (ZMod q)ˣ)
    (hu0 : u0 = 1)
    (hcover : ∀ u : (ZMod q)ˣ, u = u0 ∨ u = -u0 ∨ u = u1 ∨ u = -u1 ∨ u = u2 ∨ u = -u2 ∨ u = u3 ∨ u = -u3)
    (hdist : u0 ≠ u1 ∧ u0 ≠ -u1 ∧ u0 ≠ u2 ∧ u0 ≠ -u2 ∧ u0 ≠ u3 ∧ u0 ≠ -u3 ∧
             u1 ≠ u2 ∧ u1 ≠ -u2 ∧ u1 ≠ u3 ∧ u1 ≠ -u3 ∧ u2 ≠ u3 ∧ u2 ≠ -u3)
    (hmul_tab :
      (u1 * u1 = u2 ∨ u1 * u1 = -u2) ∧ (u1 * u2 = u3 ∨ u1 * u2 = -u3) ∧ (u1 * u3 = u0 ∨ u1 * u3 = -u0) ∧
      (u2 * u1 = u3 ∨ u2 * u1 = -u3) ∧ (u2 * u2 = u0 ∨ u2 * u2 = -u0) ∧ (u2 * u3 = u1 ∨ u2 * u3 = -u1) ∧
      (u3 * u1 = u0 ∨ u3 * u1 = -u0) ∧ (u3 * u2 = u1 ∨ u3 * u2 = -u1) ∧ (u3 * u3 = u2 ∨ u3 * u3 = -u2))
    (k5 : ZMod q) (hk5 : k5 ≠ -k5)
    (hxi5_inv : ∀ (n : ℕ), 1 ≤ n → ∀ s t : Omega n q, Isospectral s t →
      max (coordMult s u0 + coordMult s u2) (coordMult s u1 + coordMult s u3) =
      max (coordMult t u0 + coordMult t u2) (coordMult t u1 + coordMult t u3))
    (rD1 rD2 rD3 : R15)
    (hD :
      let D1 := Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((u1 : ZMod q).val : ℝ) / (q : ℝ))
      let D2 := Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((u2 : ZMod q).val : ℝ) / (q : ℝ))
      let D3 := Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((u3 : ZMod q).val : ℝ) / (q : ℝ))
      0 < D1 ∧ D1 < D2 ∧ D2 < D3 ∧
      rD1.eval (2 * Real.cos (2 * Real.pi / 15)) = 2 * D1 ∧
      rD2.eval (2 * Real.cos (2 * Real.pi / 15)) = 2 * D2 ∧
      rD3.eval (2 * Real.cos (2 * Real.pi / 15)) = 2 * D3)
    (hF9 : rD1.toF9 ≠ F9.zero ∧ rD2.toF9 = F9.zero ∧ rD3.toF9 ≠ F9.zero)
    (E1 E2 E3 t_gal : ℝ)
    (hE : 0 < E3 ∧ E3 < E2 ∧ E2 < E1 ∧
      t_gal ^ 4 - t_gal ^ 3 - 4 * t_gal ^ 2 + 4 * t_gal + 1 = 0 ∧
      rD1.eval t_gal = -(2 * E1) ∧ rD2.eval t_gal = -(2 * E2) ∧ rD3.eval t_gal = -(2 * E3))
    (n : ℕ) (hn : 1 ≤ n) (s t : Omega n q) (hiso : Isospectral s t) : Isometric s t := by
  have hq3 : 3 ≤ q := by rcases hq with rfl | rfl <;> decide
  have hq0 : q ≠ 0 := by omega
  set D1 := Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((u1 : ZMod q).val : ℝ) / (q : ℝ))
  set D2 := Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((u2 : ZMod q).val : ℝ) / (q : ℝ))
  set D3 := Real.cos (2 * Real.pi / (q : ℝ)) - Real.cos (2 * Real.pi * ((u3 : ZMod q).val : ℝ) / (q : ℝ))
  have hcos_neg : ∀ u : (ZMod q)ˣ,
      Real.cos (2 * Real.pi * (((-u : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) := by
    intro u
    have h1 := xi_add_xi_neg q (((u : ZMod q).val : ℕ) : ℤ)
    have h2 := xi_add_xi_neg q ((((-u : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ)
    have hxi1 : xi q ((((-u : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) =
        xi q (-(((u : ZMod q).val : ℕ) : ℤ)) := by apply xi_eq_of_zmod_eq q hq0; simp
    have hxi2 : xi q (-((((-u : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ)) =
        xi q (((u : ZMod q).val : ℕ) : ℤ) := by apply xi_eq_of_zmod_eq q hq0; simp
    rw [hxi1, hxi2, add_comm] at h2
    have heqC : (2 : ℂ) * (Real.cos (2 * Real.pi * (((-u : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) : ℂ) =
        (2 : ℂ) * (Real.cos (2 * Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) : ℂ) := by
      simpa [Int.cast_natCast] using h2.symm.trans h1
    have heqR : 2 * Real.cos (2 * Real.pi * (((-u : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
        2 * Real.cos (2 * Real.pi * ((u : ZMod q).val : ℝ) / (q : ℝ)) := by exact_mod_cast heqC
    linarith
  -- Helper: `coordMult` invariance under `u ↦ g * u` table
  have hcm_eq : ∀ (w : Omega n q) (x y : (ZMod q)ˣ), (x = y ∨ x = -y) → coordMult w x = coordMult w y := by
    rintro w x y (rfl | rfl)
    · rfl
    · exact coordMult_neg w y
  have hsum_q : ∀ w : Omega n q,
      coordMult w u0 + coordMult w u1 + coordMult w u2 + coordMult w u3 = n := by
    intro w
    have hdisj : ∀ a b : (ZMod q)ˣ, a ≠ b → a ≠ -b →
        Disjoint (Finset.univ.filter fun j : Fin n => w j = a ∨ w j = -a)
                 (Finset.univ.filter fun j : Fin n => w j = b ∨ w j = -b) := by
      intro a b h1 h2
      rw [Finset.disjoint_filter]; intro j _ ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact h1 (ha.symm.trans hb)
      · exact h2 (ha.symm.trans hb)
      · exact h2 (neg_eq_iff_eq_neg.mp (ha.symm.trans hb))
      · exact h1 (neg_injective (ha.symm.trans hb))
    have d01 := hdisj u0 u1 hdist.1 hdist.2.1
    have d02 := hdisj u0 u2 hdist.2.2.1 hdist.2.2.2.1
    have d03 := hdisj u0 u3 hdist.2.2.2.2.1 hdist.2.2.2.2.2.1
    have d12 := hdisj u1 u2 hdist.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.1
    have d13 := hdisj u1 u3 hdist.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.1
    have d23 := hdisj u2 u3 hdist.2.2.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.2.2
    unfold coordMult
    rw [← Finset.card_union_of_disjoint d01,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02, d12⟩),
        ← Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩)]
    have hun :
        (((Finset.univ.filter fun j : Fin n => w j = u0 ∨ w j = -u0) ∪
          (Finset.univ.filter fun j : Fin n => w j = u1 ∨ w j = -u1)) ∪
         (Finset.univ.filter fun j : Fin n => w j = u2 ∨ w j = -u2)) ∪
        (Finset.univ.filter fun j : Fin n => w j = u3 ∨ w j = -u3) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hcover (w j) with h | h | h | h | h | h | h | h <;> simp [h]
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have hmax_q : ∀ w : Omega n q,
      maxMult w = max (max (coordMult w u0) (coordMult w u1)) (max (coordMult w u2) (coordMult w u3)) := by
    intro w
    apply le_antisymm
    · apply Finset.sup_le; intro j _
      rcases hcover (w j) with h | h | h | h | h | h | h | h
      · rw [h]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [h, coordMult_neg]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [h]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · rw [h, coordMult_neg]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · rw [h]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [h, coordMult_neg]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [h]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · rw [h, coordMult_neg]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact max_le (max_le (coordMult_le_maxMult w u0) (coordMult_le_maxMult w u1))
        (max_le (coordMult_le_maxMult w u2) (coordMult_le_maxMult w u3))
  have hnorm : ∀ w : Omega n q, ∃ w' : Omega n q, Isometric w w' ∧ coordMult w' u0 = maxMult w' := by
    intro w
    have hpick : ∃ c : (ZMod q)ˣ, coordMult w c = maxMult w := by
      rw [hmax_q w]
      by_cases h1 : max (coordMult w u0) (coordMult w u1) ≥ max (coordMult w u2) (coordMult w u3)
      · by_cases h1a : coordMult w u0 ≥ coordMult w u1
        · exact ⟨u0, by omega⟩
        · exact ⟨u1, by omega⟩
      · by_cases h2a : coordMult w u2 ≥ coordMult w u3
        · exact ⟨u2, by omega⟩
        · exact ⟨u3, by omega⟩
    rcases hpick with ⟨c, hc⟩
    let w' : Omega n q := fun j => c⁻¹ * w j
    have hiso' : Isometric w w' := ⟨1, fun _ => true, c⁻¹, fun j => by simp [w', signUnit]⟩
    have hcm : coordMult w' u0 = coordMult w c := by
      unfold coordMult; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w', hu0]
      constructor
      · rintro (h1 | h2)
        · left; calc w j = c * (c⁻¹ * w j) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
            _ = c := by rw [h1, mul_one]
        · right; calc w j = c * (c⁻¹ * w j) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
            _ = -c := by rw [h2, mul_neg, mul_one]
      · rintro (h1 | h2)
        · left; rw [h1, inv_mul_cancel]
        · right; rw [h2, mul_neg, inv_mul_cancel]
    have hM' : maxMult w' = maxMult w :=
      (lem_2_1_invariants_proved n q hn hq3 w' w
        (isometric_imp_isospectral w' w ((isometric_equivalence n q).symm hiso'))).1
    exact ⟨w', hiso', by rw [hcm, hc, hM']⟩
  -- Evaluate `leadingLaurentCoeff q w` when `coordMult w u0 = maxMult w`
  have hprod_eval : ∀ (w : Omega n q) (h g : (ZMod q)ˣ), h * g = 1 ∨ h * g = -1 →
      (∏ i ∈ Finset.univ.filter (fun j : Fin n => h * w j ≠ 1 ∧ h * w j ≠ -1),
        (Real.cos (2 * Real.pi / (q : ℝ)) -
         Real.cos (2 * Real.pi * (((h * w i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹) =
      D1⁻¹ ^ coordMult w (g * u1) * D2⁻¹ ^ coordMult w (g * u2) * D3⁻¹ ^ coordMult w (g * u3) := by
    intro w h g hg
    have hdisj : ∀ x y : (ZMod q)ˣ, x ≠ y → x ≠ -y →
        Disjoint (Finset.univ.filter fun j : Fin n => w j = g * x ∨ w j = -(g * x))
                 (Finset.univ.filter fun j : Fin n => w j = g * y ∨ w j = -(g * y)) := by
      intro x y h1 h2
      rw [Finset.disjoint_filter]; intro j _ hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact h1 (mul_left_cancel (hx.symm.trans hy))
      · have h := hx.symm.trans hy; rw [← mul_neg] at h; exact h2 (mul_left_cancel h)
      · have h := neg_eq_iff_eq_neg.mp (hx.symm.trans hy); rw [← mul_neg] at h; exact h2 (mul_left_cancel h)
      · exact h1 (mul_left_cancel (neg_injective (hx.symm.trans hy)))
    have d12 := hdisj u1 u2 hdist.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.1
    have d13 := hdisj u1 u3 hdist.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.1
    have d23 := hdisj u2 u3 hdist.2.2.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.2.2
    have hsplit : (Finset.univ.filter fun j : Fin n => h * w j ≠ 1 ∧ h * w j ≠ -1) =
        ((Finset.univ.filter fun j : Fin n => w j = g * u1 ∨ w j = -(g * u1)) ∪
         (Finset.univ.filter fun j : Fin n => w j = g * u2 ∨ w j = -(g * u2))) ∪
        (Finset.univ.filter fun j : Fin n => w j = g * u3 ∨ w j = -(g * u3)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
      have hgw : ∃ v : (ZMod q)ˣ, w j = g * v := ⟨g⁻¹ * w j, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
      rcases hgw with ⟨v, hv⟩
      rw [hv, ← mul_assoc]
      constructor
      · intro hne
        rcases hcover v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hg with h1 | h1 <;> simp [h1, hu0] at hne
        · rcases hg with h1 | h1 <;> simp [h1, hu0] at hne
        · left; left; left; rfl
        · left; left; right; rw [mul_neg]
        · left; right; left; rfl
        · left; right; right; rw [mul_neg]
        · right; left; rfl
        · right; right; rw [mul_neg]
      · intro hmem
        have hv_ne : ∀ r : (ZMod q)ˣ, u0 ≠ r → u0 ≠ -r →
            g * v = g * r ∨ g * v = -(g * r) → h * g * v ≠ 1 ∧ h * g * v ≠ -1 := by
          intro r hr1 hr2 hvr
          have hv_eq : v = r ∨ v = -r := by
            rcases hvr with hvr | hvr
            · left; exact mul_left_cancel hvr
            · right; rw [← mul_neg] at hvr; exact mul_left_cancel hvr
          rcases hv_eq with rfl | rfl <;> rcases hg with h1 | h1
          · rw [h1, one_mul]; exact ⟨fun h0 => hr1 (hu0.trans h0.symm), fun h0 => hr2 (hu0.trans (neg_eq_iff_eq_neg.mp h0.symm))⟩
          · rw [h1, neg_mul, one_mul]; exact ⟨fun h0 => hr2 (hu0.trans h0.symm), fun h0 => hr1 (hu0.trans (neg_injective h0).symm)⟩
          · rw [h1, one_mul]; exact ⟨fun h0 => hr2 (hu0.trans h0.symm), fun h0 => hr1 (hu0.trans (neg_injective h0).symm)⟩
          · rw [h1, neg_mul, one_mul, neg_neg]; exact ⟨fun h0 => hr1 (hu0.trans h0.symm), fun h0 => hr2 (hu0.trans (neg_eq_iff_eq_neg.mp h0.symm))⟩
        rcases hmem with (h1 | h2) | h3
        · exact hv_ne u1 hdist.1 hdist.2.1 h1
        · exact hv_ne u2 hdist.2.2.1 hdist.2.2.2.1 h2
        · exact hv_ne u3 hdist.2.2.2.2.1 hdist.2.2.2.2.2.1 h3
    rw [hsplit, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨d13, d23⟩), Finset.prod_union d12]
    have heval_f : ∀ (r : (ZMod q)ˣ) (val : ℝ),
        (Real.cos (2 * Real.pi / (q : ℝ)) -
         Real.cos (2 * Real.pi * ((r : ZMod q).val : ℝ) / (q : ℝ)))⁻¹ = val →
        (∏ i ∈ Finset.univ.filter (fun j : Fin n => w j = g * r ∨ w j = -(g * r)),
          (Real.cos (2 * Real.pi / (q : ℝ)) -
           Real.cos (2 * Real.pi * (((h * w i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹) =
        val ^ coordMult w (g * r) := by
      intro r val hval
      have hcon : ∀ i ∈ Finset.univ.filter (fun j : Fin n => w j = g * r ∨ w j = -(g * r)),
          (Real.cos (2 * Real.pi / (q : ℝ)) -
           Real.cos (2 * Real.pi * (((h * w i : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))⁻¹ = val := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with h1 | h1 <;> rw [h1] <;> rcases hg with hg1 | hg1
        · rw [← mul_assoc, hg1, one_mul]; exact hval
        · rw [← mul_assoc, hg1, neg_mul, one_mul, hcos_neg]; exact hval
        · rw [mul_neg, ← mul_assoc, hg1, one_mul, hcos_neg]; exact hval
        · rw [mul_neg, ← mul_assoc, hg1, neg_mul, one_mul, neg_neg]; exact hval
      rw [Finset.prod_congr rfl hcon, Finset.prod_const]; rfl
    rw [heval_f u1 D1⁻¹ rfl, heval_f u2 D2⁻¹ rfl, heval_f u3 D3⁻¹ rfl]
  have hC_eval : ∀ w : Omega n q, coordMult w u0 = maxMult w →
      leadingLaurentCoeff q w =
        D1⁻¹ ^ coordMult w u1 * D2⁻¹ ^ coordMult w u2 * D3⁻¹ ^ coordMult w u3 +
        (if coordMult w u1 = maxMult w then
          D1⁻¹ ^ coordMult w u2 * D2⁻¹ ^ coordMult w u3 * D3⁻¹ ^ coordMult w u0 else 0) +
        (if coordMult w u2 = maxMult w then
          D1⁻¹ ^ coordMult w u3 * D2⁻¹ ^ coordMult w u0 * D3⁻¹ ^ coordMult w u1 else 0) +
        (if coordMult w u3 = maxMult w then
          D1⁻¹ ^ coordMult w u0 * D2⁻¹ ^ coordMult w u1 * D3⁻¹ ^ coordMult w u2 else 0) := by
    intro w hmaxw
    have huniv : (Finset.univ : Finset (ZMod q)ˣ) =
        {u0⁻¹, -u0⁻¹, u1⁻¹, -u1⁻¹, u2⁻¹, -u2⁻¹, u3⁻¹, -u3⁻¹} := by
      ext h; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hcover h⁻¹ with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      · left; exact inv_eq_iff_eq_inv.mp h1
      · right; left; exact (inv_eq_iff_eq_inv.mp h1).trans (by simp)
      · right; right; left; exact inv_eq_iff_eq_inv.mp h1
      · right; right; right; left; exact (inv_eq_iff_eq_inv.mp h1).trans (by simp)
      · right; right; right; right; left; exact inv_eq_iff_eq_inv.mp h1
      · right; right; right; right; right; left; exact (inv_eq_iff_eq_inv.mp h1).trans (by simp)
      · right; right; right; right; right; right; left; exact inv_eq_iff_eq_inv.mp h1
      · right; right; right; right; right; right; right; exact (inv_eq_iff_eq_inv.mp h1).trans (by simp)
    have h1ne : (1 : (ZMod q)ˣ) ≠ -1 := fun h => zmod_one_ne_neg_one q hq3 (congrArg Units.val h)
    have hpair_d : ∀ x y : (ZMod q)ˣ, x ≠ y → x ≠ -y →
        x⁻¹ ≠ y⁻¹ ∧ x⁻¹ ≠ -(y⁻¹) ∧ -(x⁻¹) ≠ y⁻¹ ∧ -(x⁻¹) ≠ -(y⁻¹) := by
      intro x y h1 h2
      refine ⟨fun h => h1 (inv_injective h),
        fun h => h2 (inv_injective (by rwa [inv_neg])),
        fun h => h2 (inv_injective (by rw [inv_neg]; exact neg_eq_iff_eq_neg.mp h)),
        fun h => h1 (inv_injective (neg_injective h))⟩
    have hself_d : ∀ x : (ZMod q)ˣ, x⁻¹ ≠ -(x⁻¹) := fun x h =>
      h1ne (mul_left_cancel (a := x⁻¹) (by rw [mul_one, mul_neg, mul_one]; exact h))
    have p01 := hpair_d u0 u1 hdist.1 hdist.2.1
    have p02 := hpair_d u0 u2 hdist.2.2.1 hdist.2.2.2.1
    have p03 := hpair_d u0 u3 hdist.2.2.2.2.1 hdist.2.2.2.2.2.1
    have p12 := hpair_d u1 u2 hdist.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.1
    have p13 := hpair_d u1 u3 hdist.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.1
    have p23 := hpair_d u2 u3 hdist.2.2.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [leadingLaurentCoeff]
    rw [Finset.sum_filter, huniv]
    have hni1 : u0⁻¹ ∉ ({-u0⁻¹, u1⁻¹, -u1⁻¹, u2⁻¹, -u2⁻¹, u3⁻¹, -u3⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hself_d u0, p01.1, p01.2.1, p02.1, p02.2.1, p03.1, p03.2.1⟩
    have hni2 : -u0⁻¹ ∉ ({u1⁻¹, -u1⁻¹, u2⁻¹, -u2⁻¹, u3⁻¹, -u3⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨p01.2.2.1, p01.2.2.2, p02.2.2.1, p02.2.2.2, p03.2.2.1, p03.2.2.2⟩
    have hni3 : u1⁻¹ ∉ ({-u1⁻¹, u2⁻¹, -u2⁻¹, u3⁻¹, -u3⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hself_d u1, p12.1, p12.2.1, p13.1, p13.2.1⟩
    have hni4 : -u1⁻¹ ∉ ({u2⁻¹, -u2⁻¹, u3⁻¹, -u3⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨p12.2.2.1, p12.2.2.2, p13.2.2.1, p13.2.2.2⟩
    have hni5 : u2⁻¹ ∉ ({-u2⁻¹, u3⁻¹, -u3⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hself_d u2, p23.1, p23.2.1⟩
    have hni6 : -u2⁻¹ ∉ ({u3⁻¹, -u3⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨p23.2.2.1, p23.2.2.2⟩
    have hni7 : u3⁻¹ ∉ ({-u3⁻¹} : Finset (ZMod q)ˣ) := by
      simp only [Finset.mem_singleton]; exact hself_d u3
    rw [Finset.sum_insert hni1, Finset.sum_insert hni2, Finset.sum_insert hni3,
        Finset.sum_insert hni4, Finset.sum_insert hni5, Finset.sum_insert hni6,
        Finset.sum_insert hni7, Finset.sum_singleton]
    have hp0 := hprod_eval w u0⁻¹ u0 (Or.inl (inv_mul_cancel u0))
    have hpm0 := hprod_eval w (-u0⁻¹) u0 (Or.inr (by simp))
    have hp1 := hprod_eval w u1⁻¹ u1 (Or.inl (inv_mul_cancel u1))
    have hpm1 := hprod_eval w (-u1⁻¹) u1 (Or.inr (by simp))
    have hp2 := hprod_eval w u2⁻¹ u2 (Or.inl (inv_mul_cancel u2))
    have hpm2 := hprod_eval w (-u2⁻¹) u2 (Or.inr (by simp))
    have hp3 := hprod_eval w u3⁻¹ u3 (Or.inl (inv_mul_cancel u3))
    have hpm3 := hprod_eval w (-u3⁻¹) u3 (Or.inr (by simp))
    rw [hp0, hpm0, hp1, hpm1, hp2, hpm2, hp3, hpm3]
    simp only [inv_neg, inv_inv, coordMult_neg, hmaxw, ↓reduceIte,
      hcm_eq w (u0 * u1) u1 (Or.inl (by rw [hu0, one_mul])),
      hcm_eq w (u0 * u2) u2 (Or.inl (by rw [hu0, one_mul])),
      hcm_eq w (u0 * u3) u3 (Or.inl (by rw [hu0, one_mul])),
      hcm_eq w (u1 * u1) u2 hmul_tab.1,
      hcm_eq w (u1 * u2) u3 hmul_tab.2.1,
      hcm_eq w (u1 * u3) u0 hmul_tab.2.2.1,
      hcm_eq w (u2 * u1) u3 hmul_tab.2.2.2.1,
      hcm_eq w (u2 * u2) u0 hmul_tab.2.2.2.2.1,
      hcm_eq w (u2 * u3) u1 hmul_tab.2.2.2.2.2.1,
      hcm_eq w (u3 * u1) u0 hmul_tab.2.2.2.2.2.2.1,
      hcm_eq w (u3 * u2) u1 hmul_tab.2.2.2.2.2.2.2.1,
      hcm_eq w (u3 * u3) u2 hmul_tab.2.2.2.2.2.2.2.2]
    split_ifs <;> ring
  -- Normalize `s` and `t` and invoke `c4_sep_from_R15`!
  obtain ⟨s', hs'_iso, hs'_max⟩ := hnorm s
  obtain ⟨t', ht'_iso, ht'_max⟩ := hnorm t
  have hiso' : Isospectral s' t' := by
    intro z hz
    rw [← isometric_imp_isospectral s s' hs'_iso z hz, hiso z hz,
        isometric_imp_isospectral t t' ht'_iso z hz]
  have ⟨hM_eq, hC_eq, _⟩ := lem_2_1_invariants_proved n q hn hq3 s' t' hiso'
  have h5_eq := hxi5_inv n hn s' t' hiso'
  have ha_eq : coordMult s' u0 = coordMult t' u0 := by
    rw [hs'_max, ht'_max]; exact hM_eq
  have hCs := hC_eval s' hs'_max
  have hCt := hC_eval t' ht'_max
  rw [hCs, hCt, ← hs'_max, ← ht'_max, ← ha_eq] at hC_eq
  have hsep := c4_sep_from_R15 D1 D2 D3 E1 E2 E3
    ⟨hD.1, hD.2.1, hD.2.2.1⟩ ⟨hE.1, hE.2.1, hE.2.2.1⟩
    rD1 rD2 rD3 hD.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2
    hF9.1 hF9.2.1 hF9.2.2 t_gal hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2
    (hsum_q s') (by rw [ha_eq]; exact hsum_q t')
    (by rw [hs'_max]; exact coordMult_le_maxMult s' u1)
    (by rw [hs'_max]; exact coordMult_le_maxMult s' u2)
    (by rw [hs'_max]; exact coordMult_le_maxMult s' u3)
    (by rw [ha_eq, ht'_max]; exact coordMult_le_maxMult t' u1)
    (by rw [ha_eq, ht'_max]; exact coordMult_le_maxMult t' u2)
    (by rw [ha_eq, ht'_max]; exact coordMult_le_maxMult t' u3)
    (by rw [← ha_eq] at h5_eq; exact h5_eq) hC_eq
  -- Convert any of the 4 `C_4`-shift outcomes into `Isometric s t`!
  have hshift : ∀ g : (ZMod q)ˣ,
      coordMult t' (g * u0) = coordMult s' u0 ∧ coordMult t' (g * u1) = coordMult s' u1 ∧
      coordMult t' (g * u2) = coordMult s' u2 ∧ coordMult t' (g * u3) = coordMult s' u3 →
      Isometric s t := by
    intro g ⟨h0, h1, h2, h3⟩
    have hs't' : Isometric s' t' := by
      refine isometric_of_coordMult_shift g fun u => ?_
      rcases hcover u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h0
      · exact h1
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h1
      · exact h2
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h2
      · exact h3
      · rw [mul_neg, coordMult_neg, coordMult_neg]; exact h3
    exact (isometric_equivalence n q).trans hs'_iso
      ((isometric_equivalence n q).trans hs't' ((isometric_equivalence n q).symm ht'_iso))
  rcases hsep with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact hshift u0 ⟨by rw [show u0 * u0 = u0 by rw [hu0, one_mul]]; exact ha_eq.symm,
      by rw [show u0 * u1 = u1 by rw [hu0, one_mul]]; exact h1.symm,
      by rw [show u0 * u2 = u2 by rw [hu0, one_mul]]; exact h2.symm,
      by rw [show u0 * u3 = u3 by rw [hu0, one_mul]]; exact h3.symm⟩
  · exact hshift u3 ⟨by rw [show u3 * u0 = u3 by rw [hu0, mul_one]]; exact h3,
      by rw [hcm_eq t' (u3 * u1) u0 hmul_tab.2.2.2.2.2.2.1]; exact ha_eq.symm.trans h4.symm,
      by rw [hcm_eq t' (u3 * u2) u1 hmul_tab.2.2.2.2.2.2.2.1]; exact h1,
      by rw [hcm_eq t' (u3 * u3) u2 hmul_tab.2.2.2.2.2.2.2.2]; exact h2⟩
  · exact hshift u2 ⟨by rw [show u2 * u0 = u2 by rw [hu0, mul_one]]; exact h2,
      by rw [hcm_eq t' (u2 * u1) u3 hmul_tab.2.2.2.1]; exact h3,
      by rw [hcm_eq t' (u2 * u2) u0 hmul_tab.2.2.2.2.1]; exact ha_eq.symm.trans h4.symm,
      by rw [hcm_eq t' (u2 * u3) u1 hmul_tab.2.2.2.2.2.1]; exact h1⟩
  · exact hshift u1 ⟨by rw [show u1 * u0 = u1 by rw [hu0, mul_one]]; exact h1,
      by rw [hcm_eq t' (u1 * u1) u2 hmul_tab.1]; exact h2,
      by rw [hcm_eq t' (u1 * u2) u3 hmul_tab.2.1]; exact h3,
      by rw [hcm_eq t' (u1 * u3) u0 hmul_tab.2.2.1]; exact ha_eq.symm.trans h4.symm⟩

/-- Pole order at `z = ξ_5 = ξ_q^{q/5}` for `q ∈ {15, 30}` gives `max(a + c, b + d)`. -/
private lemma xi5_pole_order_q15 {n : ℕ} (hn : 1 ≤ n) (s t : Omega n 15) (hiso : Isospectral s t) :
    let u0 := mkZModUnit (q := 15) 1 1 rfl rfl
    let u1 := mkZModUnit (q := 15) 2 8 rfl rfl
    let u2 := mkZModUnit (q := 15) 4 4 rfl rfl
    let u3 := mkZModUnit (q := 15) 7 13 rfl rfl
    max (coordMult s u0 + coordMult s u2) (coordMult s u1 + coordMult s u3) =
    max (coordMult t u0 + coordMult t u2) (coordMult t u1 + coordMult t u3) := by
  intro u0 u1 u2 u3
  have hlim : ∀ u : Omega n 15,
      let M := max (coordMult u u0 + coordMult u u2) (coordMult u u1 + coordMult u u3)
      ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun z : ℂ => (z - xi 15 3) ^ M * spectralGenFun 15 u z)
          (nhdsWithin (xi 15 3) {xi 15 3}ᶜ) (nhds L) := by
    intro u
    set a := coordMult u u0; set b := coordMult u u1; set c := coordMult u u2; set d := coordMult u u3
    set M := max (a + c) (b + d)
    have hdisj02 : Disjoint (Finset.univ.filter fun j : Fin n => u j = u0 ∨ u j = -u0)
        (Finset.univ.filter fun j : Fin n => u j = u2 ∨ u j = -u2) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact (by decide : ¬ _) (h1.symm.trans h2)
    have hdisj13 : Disjoint (Finset.univ.filter fun j : Fin n => u j = u1 ∨ u j = -u1)
        (Finset.univ.filter fun j : Fin n => u j = u3 ∨ u j = -u3) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact (by decide : ¬ _) (h1.symm.trans h2)
    have hhit_3 : ∀ x : ZMod 15, x = 3 ∨ x = 12 → (poleHitSet 15 3 x u).card = a + c := by
      intro x hx
      have heq : poleHitSet 15 3 x u =
          (Finset.univ.filter fun j : Fin n => u j = u0 ∨ u j = -u0) ∪
          (Finset.univ.filter fun j : Fin n => u j = u2 ∨ u j = -u2) := by
        ext j; simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hdec : ∀ (xv : ZMod 15) (uv : (ZMod 15)ˣ), (xv = 3 ∨ xv = 12) →
            ((xv * (uv : ZMod 15) = 3 ∨ xv * (uv : ZMod 15) = -3) ↔
             (uv = u0 ∨ uv = -u0) ∨ (uv = u2 ∨ uv = -u2)) := by decide
        exact hdec x (u j) hx
      rw [heq, Finset.card_union_of_disjoint hdisj02]; rfl
    have hhit_6 : ∀ x : ZMod 15, x = 6 ∨ x = 9 → (poleHitSet 15 3 x u).card = b + d := by
      intro x hx
      have heq : poleHitSet 15 3 x u =
          (Finset.univ.filter fun j : Fin n => u j = u1 ∨ u j = -u1) ∪
          (Finset.univ.filter fun j : Fin n => u j = u3 ∨ u j = -u3) := by
        ext j; simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hdec : ∀ (xv : ZMod 15) (uv : (ZMod 15)ˣ), (xv = 6 ∨ xv = 9) →
            ((xv * (uv : ZMod 15) = 3 ∨ xv * (uv : ZMod 15) = -3) ↔
             (uv = u1 ∨ uv = -u1) ∨ (uv = u3 ∨ uv = -u3)) := by decide
        exact hdec x (u j) hx
      rw [heq, Finset.card_union_of_disjoint hdisj13]; rfl
    have hhit_other : ∀ x : ZMod 15, x ≠ 3 → x ≠ 12 → x ≠ 6 → x ≠ 9 → poleHitSet 15 3 x u = ∅ := by
      intro x h1 h2 h3 h4
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdec : ∀ (xv : ZMod 15) (uv : (ZMod 15)ˣ),
          xv ≠ 3 → xv ≠ 12 → xv ≠ 6 → xv ≠ 9 →
          ¬ (xv * (uv : ZMod 15) = 3 ∨ xv * (uv : ZMod 15) = -3) := by decide
      exact hdec x (u j) h1 h2 h3 h4 hj
    have hMle : ∀ x : ZMod 15, (poleHitSet 15 3 x u).card ≤ M := by
      intro x
      by_cases h1 : x = 3 ∨ x = 12
      · rw [hhit_3 x h1]; exact le_max_left _ _
      · by_cases h2 : x = 6 ∨ x = 9
        · rw [hhit_6 x h2]; exact le_max_right _ _
        · push Not at h1 h2; rw [hhit_other x h1.1 h1.2 h2.1 h2.2]; simp
    have hbase := tendsto_laurent_at_xi 15 (by decide) u 3 (by decide) M hMle
    have h3v : ((3 : ZMod 15).val : ℤ) = 3 := by decide
    rw [h3v] at hbase
    refine ⟨_, ?_, hbase⟩
    have h1xi : 1 - (xi 15 3) ^ 2 ≠ 0 := by
      intro h0
      have hsq : xi 15 3 = xi 15 (-3) := by
        have hsq1 : (xi 15 3) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        calc xi 15 3 = (xi 15 3) ^ 2 * (xi 15 3)⁻¹ := by
              rw [sq, mul_assoc, mul_inv_cancel₀ (xi_ne_zero 15 3), mul_one]
          _ = xi 15 (-3) := by rw [hsq1, one_mul, xi_neg]
      exact (by decide : ((3 : ℤ) : ZMod 15) ≠ ((-3 : ℤ) : ZMod 15))
        ((xi_eq_xi_iff 15 (by decide) 3 (-3)).mp hsq)
    have hsub : xi 15 3 - xi 15 (-3) ≠ 0 := by
      intro h0
      exact (by decide : ((3 : ℤ) : ZMod 15) ≠ ((-3 : ℤ) : ZMod 15))
        ((xi_eq_xi_iff 15 (by decide) 3 (-3)).mp (sub_eq_zero.mp h0))
    have h2xi : 2 * xi 15 3 ≠ 0 := mul_ne_zero two_ne_zero (xi_ne_zero 15 3)
    have hMpos : 1 ≤ M := by
      have hsum : (a + c) + (b + d) = n := by
        have hdisj : Disjoint
            ((Finset.univ.filter fun j : Fin n => u j = u0 ∨ u j = -u0) ∪
             (Finset.univ.filter fun j : Fin n => u j = u2 ∨ u j = -u2))
            ((Finset.univ.filter fun j : Fin n => u j = u1 ∨ u j = -u1) ∪
             (Finset.univ.filter fun j : Fin n => u j = u3 ∨ u j = -u3)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          have hdec : ∀ uv : (ZMod 15)ˣ,
              ¬ (((uv = u0 ∨ uv = -u0) ∨ (uv = u2 ∨ uv = -u2)) ∧
                 ((uv = u1 ∨ uv = -u1) ∨ (uv = u3 ∨ uv = -u3))) := by decide
          exact hdec (u j) ⟨hj1, hj2⟩
        have hun : ((Finset.univ.filter fun j : Fin n => u j = u0 ∨ u j = -u0) ∪
             (Finset.univ.filter fun j : Fin n => u j = u2 ∨ u j = -u2)) ∪
            ((Finset.univ.filter fun j : Fin n => u j = u1 ∨ u j = -u1) ∪
             (Finset.univ.filter fun j : Fin n => u j = u3 ∨ u j = -u3)) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hdec : ∀ uv : (ZMod 15)ˣ,
              ((uv = u0 ∨ uv = -u0) ∨ (uv = u2 ∨ uv = -u2)) ∨
              ((uv = u1 ∨ uv = -u1) ∨ (uv = u3 ∨ uv = -u3)) := by decide
          exact hdec (u j)
        have hcard := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj02,
            Finset.card_union_of_disjoint hdisj13, Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard
      omega
    have hfactor_pos : ∀ x : ZMod 15, (poleHitSet 15 3 x u).card = M →
        ∀ i ∈ Finset.univ \ poleHitSet 15 3 x u,
          0 < Real.cos (2 * Real.pi * ((3 : ZMod 15).val : ℝ) / 15) -
              Real.cos (2 * Real.pi * ((x * (u i : ZMod 15)).val : ℝ) / 15) := by
      intro x hx i hi
      have hx_mem : x = 3 ∨ x = 12 ∨ x = 6 ∨ x = 9 := by
        by_contra hnot; push Not at hnot
        rw [hhit_other x hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2] at hx; simp at hx; omega
      simp only [Finset.mem_sdiff, Finset.mem_univ, poleHitSet, Finset.mem_filter, true_and] at hi
      have hval6 : (x * (u i : ZMod 15)).val = 6 ∨ (x * (u i : ZMod 15)).val = 9 := by
        have hdec : ∀ (xv : ZMod 15) (uv : (ZMod 15)ˣ),
            (xv = 3 ∨ xv = 12 ∨ xv = 6 ∨ xv = 9) →
            ¬ (xv * (uv : ZMod 15) = 3 ∨ xv * (uv : ZMod 15) = -3) →
            (xv * (uv : ZMod 15)).val = 6 ∨ (xv * (uv : ZMod 15)).val = 9 := by decide
        exact hdec x (u i) hx_mem hi
      have h3v : (3 : ZMod 15).val = 3 := by decide
      rw [h3v]; push_cast
      have hlt5 := cos_diff_pos_of_range 5 2 (by decide) (by decide) (by decide)
      rcases hval6 with hv | hv <;> rw [hv]
      · have heq1 : 2 * Real.pi * 3 / 15 = 2 * Real.pi / 5 := by ring
        have heq2 : 2 * Real.pi * ((6 : ℕ) : ℝ) / 15 = 2 * Real.pi * (2 : ℝ) / 5 := by push_cast; ring
        rw [heq1, heq2]; exact hlt5
      · have heq1 : 2 * Real.pi * 3 / 15 = 2 * Real.pi / 5 := by ring
        have heq2 : 2 * Real.pi * ((9 : ℕ) : ℝ) / 15 = 2 * Real.pi - 2 * Real.pi * (2 : ℝ) / 5 := by push_cast; ring
        rw [heq1, heq2, Real.cos_two_pi_sub]; exact hlt5
    have hnonempty : (Finset.univ.filter fun x : ZMod 15 => (poleHitSet 15 3 x u).card = M).Nonempty := by
      by_cases hge : b + d ≤ a + c
      · exact ⟨3, by simp [hhit_3 3 (Or.inl rfl), M, max_eq_left hge]⟩
      · exact ⟨6, by simp [hhit_6 6 (Or.inl rfl), M, max_eq_right (le_of_not_ge hge)]⟩
    have hsum_eq :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 15 => (poleHitSet 15 3 x u).card = M),
          (((xi 15 3 - xi 15 (-3)) ^ M)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet 15 3 x u,
             (2 * xi 15 3 *
               ((Real.cos (2 * Real.pi * ((3 : ZMod 15).val : ℝ) / ((15 : ℕ) : ℝ)) -
                 Real.cos (2 * Real.pi * ((x * (u i : ZMod 15)).val : ℝ) / ((15 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹) =
        (((xi 15 3 - xi 15 (-3)) ^ M)⁻¹ * (2 * xi 15 3)⁻¹ ^ (n - M)) *
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod 15 => (poleHitSet 15 3 x u).card = M),
            ∏ i ∈ Finset.univ \ poleHitSet 15 3 x u,
              (Real.cos (2 * Real.pi * ((3 : ZMod 15).val : ℝ) / 15) -
               Real.cos (2 * Real.pi * ((x * (u i : ZMod 15)).val : ℝ) / 15))⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hcard : (Finset.univ \ poleHitSet 15 3 x u).card = n - M := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hx]
      simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard]; ring
    rw [hsum_eq]
    have hreal_pos : (0 : ℝ) <
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 15 => (poleHitSet 15 3 x u).card = M),
          ∏ i ∈ Finset.univ \ poleHitSet 15 3 x u,
            (Real.cos (2 * Real.pi * ((3 : ZMod 15).val : ℝ) / 15) -
             Real.cos (2 * Real.pi * ((x * (u i : ZMod 15)).val : ℝ) / 15))⁻¹ := by
      refine Finset.sum_pos (fun x hx => Finset.prod_pos fun i hi => inv_pos.mpr ?_) hnonempty
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hfactor_pos x hx i hi
    refine mul_ne_zero (div_ne_zero h1xi (by norm_num))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero M hsub)) (pow_ne_zero _ (inv_ne_zero h2xi)))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hreal_pos)))
  obtain ⟨Ls, hLs, hts⟩ := hlim s
  obtain ⟨Lt, hLt, htt⟩ := hlim t
  exact (isospectral_pole_limit_eq (by decide) s t hiso (xi 15 3) _ _ Ls Lt hLs hLt hts htt).1

private lemma xi5_pole_order_q30 {n : ℕ} (hn : 1 ≤ n) (s t : Omega n 30) (hiso : Isospectral s t) :
    let u0 := mkZModUnit (q := 30) 1 1 rfl rfl
    let u1 := mkZModUnit (q := 30) 7 13 rfl rfl
    let u2 := mkZModUnit (q := 30) 11 11 rfl rfl
    let u3 := mkZModUnit (q := 30) 13 7 rfl rfl
    max (coordMult s u0 + coordMult s u2) (coordMult s u1 + coordMult s u3) =
    max (coordMult t u0 + coordMult t u2) (coordMult t u1 + coordMult t u3) := by
  intro u0 u1 u2 u3
  have hlim : ∀ u : Omega n 30,
      let M := max (coordMult u u0 + coordMult u u2) (coordMult u u1 + coordMult u u3)
      ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun z : ℂ => (z - xi 30 6) ^ M * spectralGenFun 30 u z)
          (nhdsWithin (xi 30 6) {xi 30 6}ᶜ) (nhds L) := by
    intro u
    set a := coordMult u u0; set b := coordMult u u1; set c := coordMult u u2; set d := coordMult u u3
    set M := max (a + c) (b + d)
    have hdisj02 : Disjoint (Finset.univ.filter fun j : Fin n => u j = u0 ∨ u j = -u0)
        (Finset.univ.filter fun j : Fin n => u j = u2 ∨ u j = -u2) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact (by decide : ¬ _) (h1.symm.trans h2)
    have hdisj13 : Disjoint (Finset.univ.filter fun j : Fin n => u j = u1 ∨ u j = -u1)
        (Finset.univ.filter fun j : Fin n => u j = u3 ∨ u j = -u3) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact (by decide : ¬ _) (h1.symm.trans h2)
    have hhit_6 : ∀ x : ZMod 30, x = 6 ∨ x = 24 → (poleHitSet 30 6 x u).card = a + c := by
      intro x hx
      have heq : poleHitSet 30 6 x u =
          (Finset.univ.filter fun j : Fin n => u j = u0 ∨ u j = -u0) ∪
          (Finset.univ.filter fun j : Fin n => u j = u2 ∨ u j = -u2) := by
        ext j; simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hdec : ∀ (xv : ZMod 30) (uv : (ZMod 30)ˣ), (xv = 6 ∨ xv = 24) →
            ((xv * (uv : ZMod 30) = 6 ∨ xv * (uv : ZMod 30) = -6) ↔
             (uv = u0 ∨ uv = -u0) ∨ (uv = u2 ∨ uv = -u2)) := by decide
        exact hdec x (u j) hx
      rw [heq, Finset.card_union_of_disjoint hdisj02]; rfl
    have hhit_12 : ∀ x : ZMod 30, x = 12 ∨ x = 18 → (poleHitSet 30 6 x u).card = b + d := by
      intro x hx
      have heq : poleHitSet 30 6 x u =
          (Finset.univ.filter fun j : Fin n => u j = u1 ∨ u j = -u1) ∪
          (Finset.univ.filter fun j : Fin n => u j = u3 ∨ u j = -u3) := by
        ext j; simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
        have hdec : ∀ (xv : ZMod 30) (uv : (ZMod 30)ˣ), (xv = 12 ∨ xv = 18) →
            ((xv * (uv : ZMod 30) = 6 ∨ xv * (uv : ZMod 30) = -6) ↔
             (uv = u1 ∨ uv = -u1) ∨ (uv = u3 ∨ uv = -u3)) := by decide
        exact hdec x (u j) hx
      rw [heq, Finset.card_union_of_disjoint hdisj13]; rfl
    have hhit_other : ∀ x : ZMod 30, x ≠ 6 → x ≠ 24 → x ≠ 12 → x ≠ 18 → poleHitSet 30 6 x u = ∅ := by
      intro x h1 h2 h3 h4
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      simp only [poleHitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdec : ∀ (xv : ZMod 30) (uv : (ZMod 30)ˣ),
          xv ≠ 6 → xv ≠ 24 → xv ≠ 12 → xv ≠ 18 →
          ¬ (xv * (uv : ZMod 30) = 6 ∨ xv * (uv : ZMod 30) = -6) := by decide
      exact hdec x (u j) h1 h2 h3 h4 hj
    have hMle : ∀ x : ZMod 30, (poleHitSet 30 6 x u).card ≤ M := by
      intro x
      by_cases h1 : x = 6 ∨ x = 24
      · rw [hhit_6 x h1]; exact le_max_left _ _
      · by_cases h2 : x = 12 ∨ x = 18
        · rw [hhit_12 x h2]; exact le_max_right _ _
        · push Not at h1 h2; rw [hhit_other x h1.1 h1.2 h2.1 h2.2]; simp
    have hbase := tendsto_laurent_at_xi 30 (by decide) u 6 (by decide) M hMle
    have h6v : ((6 : ZMod 30).val : ℤ) = 6 := by decide
    rw [h6v] at hbase
    refine ⟨_, ?_, hbase⟩
    have h1xi : 1 - (xi 30 6) ^ 2 ≠ 0 := by
      intro h0
      have hsq : xi 30 6 = xi 30 (-6) := by
        have hsq1 : (xi 30 6) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        calc xi 30 6 = (xi 30 6) ^ 2 * (xi 30 6)⁻¹ := by
              rw [sq, mul_assoc, mul_inv_cancel₀ (xi_ne_zero 30 6), mul_one]
          _ = xi 30 (-6) := by rw [hsq1, one_mul, xi_neg]
      exact (by decide : ((6 : ℤ) : ZMod 30) ≠ ((-6 : ℤ) : ZMod 30))
        ((xi_eq_xi_iff 30 (by decide) 6 (-6)).mp hsq)
    have hsub : xi 30 6 - xi 30 (-6) ≠ 0 := by
      intro h0
      exact (by decide : ((6 : ℤ) : ZMod 30) ≠ ((-6 : ℤ) : ZMod 30))
        ((xi_eq_xi_iff 30 (by decide) 6 (-6)).mp (sub_eq_zero.mp h0))
    have h2xi : 2 * xi 30 6 ≠ 0 := mul_ne_zero two_ne_zero (xi_ne_zero 30 6)
    have hMpos : 1 ≤ M := by
      have hsum : (a + c) + (b + d) = n := by
        have hdisj : Disjoint
            ((Finset.univ.filter fun j : Fin n => u j = u0 ∨ u j = -u0) ∪
             (Finset.univ.filter fun j : Fin n => u j = u2 ∨ u j = -u2))
            ((Finset.univ.filter fun j : Fin n => u j = u1 ∨ u j = -u1) ∪
             (Finset.univ.filter fun j : Fin n => u j = u3 ∨ u j = -u3)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          have hdec : ∀ uv : (ZMod 30)ˣ,
              ¬ (((uv = u0 ∨ uv = -u0) ∨ (uv = u2 ∨ uv = -u2)) ∧
                 ((uv = u1 ∨ uv = -u1) ∨ (uv = u3 ∨ uv = -u3))) := by decide
          exact hdec (u j) ⟨hj1, hj2⟩
        have hun : ((Finset.univ.filter fun j : Fin n => u j = u0 ∨ u j = -u0) ∪
             (Finset.univ.filter fun j : Fin n => u j = u2 ∨ u j = -u2)) ∪
            ((Finset.univ.filter fun j : Fin n => u j = u1 ∨ u j = -u1) ∪
             (Finset.univ.filter fun j : Fin n => u j = u3 ∨ u j = -u3)) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hdec : ∀ uv : (ZMod 30)ˣ,
              ((uv = u0 ∨ uv = -u0) ∨ (uv = u2 ∨ uv = -u2)) ∨
              ((uv = u1 ∨ uv = -u1) ∨ (uv = u3 ∨ uv = -u3)) := by decide
          exact hdec (u j)
        have hcard := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj02,
            Finset.card_union_of_disjoint hdisj13, Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard
      omega
    have hfactor_pos : ∀ x : ZMod 30, (poleHitSet 30 6 x u).card = M →
        ∀ i ∈ Finset.univ \ poleHitSet 30 6 x u,
          0 < Real.cos (2 * Real.pi * ((6 : ZMod 30).val : ℝ) / 30) -
              Real.cos (2 * Real.pi * ((x * (u i : ZMod 30)).val : ℝ) / 30) := by
      intro x hx i hi
      have hx_mem : x = 6 ∨ x = 24 ∨ x = 12 ∨ x = 18 := by
        by_contra hnot; push Not at hnot
        rw [hhit_other x hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2] at hx; simp at hx; omega
      simp only [Finset.mem_sdiff, Finset.mem_univ, poleHitSet, Finset.mem_filter, true_and] at hi
      have hval12 : (x * (u i : ZMod 30)).val = 12 ∨ (x * (u i : ZMod 30)).val = 18 := by
        have hdec : ∀ (xv : ZMod 30) (uv : (ZMod 30)ˣ),
            (xv = 6 ∨ xv = 24 ∨ xv = 12 ∨ xv = 18) →
            ¬ (xv * (uv : ZMod 30) = 6 ∨ xv * (uv : ZMod 30) = -6) →
            (xv * (uv : ZMod 30)).val = 12 ∨ (xv * (uv : ZMod 30)).val = 18 := by decide
        exact hdec x (u i) hx_mem hi
      have h6v : (6 : ZMod 30).val = 6 := by decide
      rw [h6v]; push_cast
      have hlt5 := cos_diff_pos_of_range 5 2 (by decide) (by decide) (by decide)
      rcases hval12 with hv | hv <;> rw [hv]
      · have heq1 : 2 * Real.pi * 6 / 30 = 2 * Real.pi / 5 := by ring
        have heq2 : 2 * Real.pi * ((12 : ℕ) : ℝ) / 30 = 2 * Real.pi * (2 : ℝ) / 5 := by push_cast; ring
        rw [heq1, heq2]; exact hlt5
      · have heq1 : 2 * Real.pi * 6 / 30 = 2 * Real.pi / 5 := by ring
        have heq2 : 2 * Real.pi * ((18 : ℕ) : ℝ) / 30 = 2 * Real.pi - 2 * Real.pi * (2 : ℝ) / 5 := by push_cast; ring
        rw [heq1, heq2, Real.cos_two_pi_sub]; exact hlt5
    have hnonempty : (Finset.univ.filter fun x : ZMod 30 => (poleHitSet 30 6 x u).card = M).Nonempty := by
      by_cases hge : b + d ≤ a + c
      · exact ⟨6, by simp [hhit_6 6 (Or.inl rfl), M, max_eq_left hge]⟩
      · exact ⟨12, by simp [hhit_12 12 (Or.inl rfl), M, max_eq_right (le_of_not_ge hge)]⟩
    have hsum_eq :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 30 => (poleHitSet 30 6 x u).card = M),
          (((xi 30 6 - xi 30 (-6)) ^ M)⁻¹ *
           ∏ i ∈ Finset.univ \ poleHitSet 30 6 x u,
             (2 * xi 30 6 *
               ((Real.cos (2 * Real.pi * ((6 : ZMod 30).val : ℝ) / ((30 : ℕ) : ℝ)) -
                 Real.cos (2 * Real.pi * ((x * (u i : ZMod 30)).val : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹) =
        (((xi 30 6 - xi 30 (-6)) ^ M)⁻¹ * (2 * xi 30 6)⁻¹ ^ (n - M)) *
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod 30 => (poleHitSet 30 6 x u).card = M),
            ∏ i ∈ Finset.univ \ poleHitSet 30 6 x u,
              (Real.cos (2 * Real.pi * ((6 : ZMod 30).val : ℝ) / 30) -
               Real.cos (2 * Real.pi * ((x * (u i : ZMod 30)).val : ℝ) / 30))⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hcard : (Finset.univ \ poleHitSet 30 6 x u).card = n - M := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hx]
      simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard]; ring
    rw [hsum_eq]
    have hreal_pos : (0 : ℝ) <
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 30 => (poleHitSet 30 6 x u).card = M),
          ∏ i ∈ Finset.univ \ poleHitSet 30 6 x u,
            (Real.cos (2 * Real.pi * ((6 : ZMod 30).val : ℝ) / 30) -
             Real.cos (2 * Real.pi * ((x * (u i : ZMod 30)).val : ℝ) / 30))⁻¹ := by
      refine Finset.sum_pos (fun x hx => Finset.prod_pos fun i hi => inv_pos.mpr ?_) hnonempty
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hfactor_pos x hx i hi
    refine mul_ne_zero (div_ne_zero h1xi (by norm_num))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero M hsub)) (pow_ne_zero _ (inv_ne_zero h2xi)))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hreal_pos)))
  obtain ⟨Ls, hLs, hts⟩ := hlim s
  obtain ⟨Lt, hLt, htt⟩ := hlim t
  exact (isospectral_pole_limit_eq (by decide) s t hiso (xi 30 6) _ _ Ls Lt hLs hLt hts htt).1

theorem sec_3_2_q15_q30_proved (q : ℕ) (hq : q = 15 ∨ q = 30) (n : ℕ) (hn : 1 ≤ n)
    (s t : Omega n q) (hiso : Isospectral s t) : Isometric s t := by
  have ⟨hc1_2, hc1_4, hc1_7⟩ := cos_mult_eq_R15 1 (Or.inl rfl)
  simp only [Nat.cast_one, mul_one] at hc1_2 hc1_4 hc1_7
  rcases hq with rfl | rfl
  · -- **`q = 15`**: `(u0, u1, u2, u3) = (1, 2, 4, 7)`, Galois root `t7 = 2 cos(14π/15)`
    have ⟨hc7_2, hc7_4, hc7_7⟩ := cos_mult_eq_R15 7 (Or.inr (Or.inr (Or.inr rfl)))
    simp only [Nat.cast_ofNat] at hc7_2 hc7_4 hc7_7
    have hcos_14_15 : Real.cos (2 * Real.pi * (2 * (7 : ℝ)) / 15) = Real.cos (2 * Real.pi / 15) := by
      have : 2 * Real.pi * (2 * (7 : ℝ)) / 15 = 2 * Real.pi - 2 * Real.pi / 15 := by ring
      rw [this, Real.cos_two_pi_sub]
    have hcos_28_15 : Real.cos (2 * Real.pi * (4 * (7 : ℝ)) / 15) = Real.cos (2 * Real.pi * 2 / 15) := by
      have : 2 * Real.pi * (4 * (7 : ℝ)) / 15 = ((2 : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * 2 / 15 := by push_cast; ring
      have hs : Real.sin (((2 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        have h4 : ((2 : ℕ) : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
        rw [h4, Real.sin_nat_mul_pi]
      rw [this, Real.cos_sub, Real.cos_nat_mul_two_pi, hs]; ring
    have hcos_49_15 : Real.cos (2 * Real.pi * (7 * (7 : ℝ)) / 15) = Real.cos (2 * Real.pi * 4 / 15) := by
      have : 2 * Real.pi * (7 * (7 : ℝ)) / 15 = ((3 : ℕ) : ℝ) * (2 * Real.pi) + 2 * Real.pi * 4 / 15 := by push_cast; ring
      have hs : Real.sin (((3 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        have h6 : ((3 : ℕ) : ℝ) * (2 * Real.pi) = ((6 : ℕ) : ℝ) * Real.pi := by push_cast; ring
        rw [h6, Real.sin_nat_mul_pi]
      rw [this, Real.cos_add, Real.cos_nat_mul_two_pi, hs]; ring
    rw [hcos_14_15] at hc7_2; rw [hcos_28_15] at hc7_4; rw [hcos_49_15] at hc7_7
    have hord1 := cos_diff_lt_of_order 15 2 4 (by decide) (by decide) (by decide) (by decide)
    have hord2 := cos_diff_lt_of_order 15 4 7 (by decide) (by decide) (by decide) (by decide)
    exact q15_30_rigidity_core 15 (Or.inl rfl)
      (mkZModUnit 1 1 rfl rfl) (mkZModUnit 2 8 rfl rfl) (mkZModUnit 4 4 rfl rfl) (mkZModUnit 7 13 rfl rfl)
      rfl (by decide) (by decide) (by decide)
      3 (by decide) (fun m hm => xi5_pole_order_q15 hm)
      ⟨2, 1, -1, 0⟩ ⟨-1, 5, 0, -1⟩ ⟨-2, -2, 1, 1⟩
      (by
        have hv1 : (mkZModUnit (q := 15) 2 8 rfl rfl : ZMod 15).val = 2 := by decide
        have hv2 : (mkZModUnit (q := 15) 4 4 rfl rfl : ZMod 15).val = 4 := by decide
        have hv3 : (mkZModUnit (q := 15) 7 13 rfl rfl : ZMod 15).val = 7 := by decide
        refine ⟨by simpa [hv1] using hord1.1, by simpa [hv1, hv2] using hord1.2,
          by simpa [hv2, hv3] using hord2.2, ?_, ?_, ?_⟩
        · simp only [R15.eval, hv1]; push_cast; linarith
        · simp only [R15.eval, hv2]; push_cast; linarith
        · simp only [R15.eval, hv3]; push_cast; linarith)
      ⟨by decide, by decide, by decide⟩
      (Real.cos (2 * Real.pi / 15) - Real.cos (2 * Real.pi * 7 / 15))
      (Real.cos (2 * Real.pi * 2 / 15) - Real.cos (2 * Real.pi * 7 / 15))
      (Real.cos (2 * Real.pi * 4 / 15) - Real.cos (2 * Real.pi * 7 / 15))
      (2 * Real.cos (2 * Real.pi * 7 / 15))
      (by
        refine ⟨by linarith [hord2.2], by linarith [hord1.2], by linarith [hord1.1],
          by simpa using cos_two_pi_div_15_root 7 (Or.inr (Or.inr (Or.inr rfl))), ?_, ?_, ?_⟩
        · simp only [R15.eval]; push_cast; linarith
        · simp only [R15.eval]; push_cast; linarith
        · simp only [R15.eval]; push_cast; linarith)
      n hn s t hiso
  · -- **`q = 30`**: `(u0, u1, u2, u3) = (1, 7, 11, 13)`, Galois root `t2 = 2 cos(4π/15)`
    have ⟨hc2_2, hc2_4, hc2_7⟩ := cos_mult_eq_R15 2 (Or.inr (Or.inl rfl))
    simp only [Nat.cast_ofNat] at hc2_2 hc2_4 hc2_7
    have hcos_14_2 : Real.cos (2 * Real.pi * (7 * (2 : ℝ)) / 15) = Real.cos (2 * Real.pi / 15) := by
      have : 2 * Real.pi * (7 * (2 : ℝ)) / 15 = 2 * Real.pi - 2 * Real.pi / 15 := by ring
      rw [this, Real.cos_two_pi_sub]
    have hcos_8_2 : Real.cos (2 * Real.pi * (4 * (2 : ℝ)) / 15) = Real.cos (2 * Real.pi * 7 / 15) := by
      have : 2 * Real.pi * (4 * (2 : ℝ)) / 15 = 2 * Real.pi - 2 * Real.pi * 7 / 15 := by ring
      rw [this, Real.cos_two_pi_sub]
    have hcos_4_2 : Real.cos (2 * Real.pi * (2 * (2 : ℝ)) / 15) = Real.cos (2 * Real.pi * 4 / 15) := by
      ring_nf
    rw [hcos_4_2] at hc2_2; rw [hcos_8_2] at hc2_4; rw [hcos_14_2] at hc2_7
    -- Identities relating `cos(2π r / 30)` to `-cos(2π k / 15)`:
    have h30_1 : Real.cos (2 * Real.pi / 30) = -Real.cos (2 * Real.pi * 7 / 15) := by
      have : 2 * Real.pi / 30 = Real.pi - 2 * Real.pi * 7 / 15 := by ring
      rw [this, Real.cos_pi_sub]
    have h30_7 : Real.cos (2 * Real.pi * 7 / 30) = -Real.cos (2 * Real.pi * 4 / 15) := by
      have : 2 * Real.pi * 7 / 30 = Real.pi - 2 * Real.pi * 4 / 15 := by ring
      rw [this, Real.cos_pi_sub]
    have h30_11 : Real.cos (2 * Real.pi * 11 / 30) = -Real.cos (2 * Real.pi * 2 / 15) := by
      have : 2 * Real.pi * 11 / 30 = Real.pi - 2 * Real.pi * 2 / 15 := by ring
      rw [this, Real.cos_pi_sub]
    have h30_13 : Real.cos (2 * Real.pi * 13 / 30) = -Real.cos (2 * Real.pi / 15) := by
      have : 2 * Real.pi * 13 / 30 = Real.pi - 2 * Real.pi / 15 := by ring
      rw [this, Real.cos_pi_sub]
    have hord1 := cos_diff_lt_of_order 30 7 11 (by decide) (by decide) (by decide) (by decide)
    have hord2 := cos_diff_lt_of_order 30 11 13 (by decide) (by decide) (by decide) (by decide)
    exact q15_30_rigidity_core 30 (Or.inr rfl)
      (mkZModUnit 1 1 rfl rfl) (mkZModUnit 7 13 rfl rfl) (mkZModUnit 11 11 rfl rfl) (mkZModUnit 13 7 rfl rfl)
      rfl (by decide) (by decide) (by decide)
      6 (by decide) (fun m hm => xi5_pole_order_q30 hm)
      ⟨-1, -7, 1, 2⟩ ⟨-4, -3, 2, 1⟩ ⟨-2, -2, 1, 1⟩
      (by
        have hv1 : (mkZModUnit (q := 30) 7 13 rfl rfl : ZMod 30).val = 7 := by decide
        have hv2 : (mkZModUnit (q := 30) 11 11 rfl rfl : ZMod 30).val = 11 := by decide
        have hv3 : (mkZModUnit (q := 30) 13 7 rfl rfl : ZMod 30).val = 13 := by decide
        refine ⟨by simpa [hv1] using hord1.1, by simpa [hv1, hv2] using hord1.2,
          by simpa [hv2, hv3] using hord2.2, ?_, ?_, ?_⟩
        · simp only [R15.eval, hv1]; push_cast; rw [h30_1, h30_7]; linarith
        · simp only [R15.eval, hv2]; push_cast; rw [h30_1, h30_11]; linarith
        · simp only [R15.eval, hv3]; push_cast; rw [h30_1, h30_13]; linarith)
      ⟨by decide, by decide, by decide⟩
      (Real.cos (2 * Real.pi / 30) - Real.cos (2 * Real.pi * 13 / 30))
      (Real.cos (2 * Real.pi * 7 / 30) - Real.cos (2 * Real.pi * 13 / 30))
      (Real.cos (2 * Real.pi * 11 / 30) - Real.cos (2 * Real.pi * 13 / 30))
      (2 * Real.cos (2 * Real.pi * 2 / 15))
      (by
        refine ⟨by linarith [hord2.2], by linarith [hord1.2], by linarith [hord1.1],
          by simpa using cos_two_pi_div_15_root 2 (Or.inr (Or.inl rfl)), ?_, ?_, ?_⟩
        · simp only [R15.eval]; rw [h30_1, h30_13]; push_cast; linarith
        · simp only [R15.eval]; rw [h30_7, h30_13]; push_cast; linarith
        · simp only [R15.eval]; rw [h30_11, h30_13]; push_cast; linarith)
      n hn s t hiso

/-! ### 5. Assembly of Theorem 1.2 (`thm_1_2_classification_proved`) -/

theorem thm_1_2_classification_proved (q : ℕ) (hq : 1 ≤ q) (hphi : Nat.totient q ≤ 8) :
    (∀ n : ℕ, 1 ≤ n → ∀ L : LensClass n q, IsSpectrallyUniqueClass L) ↔
      q ∈ rigidTotientLeEightSet := by
  have hmem18 : q ∈ totientLeEightSet := (sec_3_totient_le_8_enum_proved.2 q hq).mp hphi
  constructor
  · intro hall
    by_contra hnot
    have h16_20 : q = 16 ∨ q = 20 := by
      have hdec : ∀ d ∈ totientLeEightSet, d ∉ rigidTotientLeEightSet → d = 16 ∨ d = 20 := by decide
      exact hdec q hmem18 hnot
    rcases h16_20 with rfl | rfl
    · have huniq := hall 5 (by decide) (Quotient.mk (isometricSetoid 5 16) sharpS16)
        sharpS16 sharpT16 rfl thm_1_2_sharp_q16_proved.1
      exact thm_1_2_sharp_q16_proved.2 huniq
    · have huniq := hall 5 (by decide) (Quotient.mk (isometricSetoid 5 20) sharpS20)
        sharpS20 sharpT20 rfl thm_1_2_sharp_q20_proved.1
      exact thm_1_2_sharp_q20_proved.2 huniq
  · intro hrig n hn L s t _ hiso
    have hsplit : q ∈ totientLeSixSet ∨ q = 15 ∨ q = 30 ∨ q = 24 := by
      have hdec : ∀ d ∈ rigidTotientLeEightSet,
          d ∈ totientLeSixSet ∨ d = 15 ∨ d = 30 ∨ d = 24 := by decide
      exact hdec q hrig
    rcases hsplit with h6 | rfl | rfl | rfl
    · exact sec_3_1_totient_le_6_proved q h6 n hn s t hiso
    · exact sec_3_2_q15_q30_proved 15 (Or.inl rfl) n hn s t hiso
    · exact sec_3_2_q15_q30_proved 30 (Or.inr rfl) n hn s t hiso
    · exact sec_3_3_q24_proved n hn s t hiso

end LauretLinowitz.Proofs
