module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import LauretLinowitz.Proofs.FejerAndPrimes
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic

@[expose] public section

/-!
# Orbit-Stabilizer Reduction and Denominator Lower Bound (Lemma 6.1)

Proves:
- `lem_6_1_orbit_bounds_proved`: stabilizer size bound, orbit size bounds, isometry-invariant
  bad-class count reduction, and upper/lower bounds on `#𝔏(n, q)` for all `n ≥ 3, q ≥ 3`.
- `lem_6_1_denom_lower_proved`: elementary Möbius + Jensen denominator lower bound
  `∑_{1 ≤ q ≤ x} #𝔏(n, q) ≥ x^n / (8^{n - 1} n!)` for all `n ≥ 3, x ≥ 100`.
-/

namespace LauretLinowitz.Proofs

open LauretLinowitz

/-! ### Part 1: Action of `H̄_{n, q}` and Lemma 6.1(1) -/

private lemma neg_one_ne_one_units {q : ℕ} (hq : 3 ≤ q) :
    (-1 : (ZMod q)ˣ) ≠ (1 : (ZMod q)ˣ) := by
  intro h
  have hval : (-1 : ZMod q) = (1 : ZMod q) := by
    have := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) h
    simpa using this
  have h2 : (2 : ZMod q) = 0 := by
    have := congrArg (· + (1 : ZMod q)) hval
    norm_num at this
    exact this.symm
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma signUnit_injective {q : ℕ} (hq : 3 ≤ q) :
    Function.Injective (signUnit (q := q)) := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd h (neg_one_ne_one_units hq)
  · exact absurd h.symm (neg_one_ne_one_units hq)
  · rfl

private lemma signUnit_mul_self' {q : ℕ} (b : Bool) :
    (signUnit b : (ZMod q)ˣ) * signUnit b = 1 := by
  cases b <;> simp [signUnit]

private lemma signUnit_not {q : ℕ} (b : Bool) :
    (signUnit (!b) : (ZMod q)ˣ) = -signUnit b := by
  cases b <;> simp [signUnit]

private lemma signUnit_beq {q : ℕ} (b₁ b₂ : Bool) :
    (signUnit (b₁ == b₂) : (ZMod q)ˣ) = signUnit b₁ * signUnit b₂ := by
  cases b₁ <;> cases b₂ <;> simp [signUnit]

/-- Concrete action of `(σ, ε, c)` on `Omega n q`. -/
private def actH {n q : ℕ}
    (g : Equiv.Perm (Fin n) × (Fin n → Bool) × (ZMod q)ˣ) (s : Omega n q) : Omega n q :=
  fun k => signUnit (g.2.1 (g.1⁻¹ k)) * g.2.2 * s (g.1⁻¹ k)

private lemma actH_apply_perm {n q : ℕ}
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (c : (ZMod q)ˣ)
    (s : Omega n q) (j : Fin n) :
    actH (σ, ε, c) s (σ j) = signUnit (ε j) * c * s j := by
  simp [actH]

private lemma isometric_iff_exists_actH {n q : ℕ} (s t : Omega n q) :
    Isometric s t ↔ ∃ g, actH g s = t := by
  constructor
  · rintro ⟨σ, ε, c, h⟩
    refine ⟨(σ, ε, c), funext fun k => ?_⟩
    have hk := h (σ⁻¹ k)
    simpa [actH] using hk.symm
  · rintro ⟨⟨σ, ε, c⟩, rfl⟩
    exact ⟨σ, ε, c, fun j => actH_apply_perm σ ε c s j⟩

/-- Canonical quotient representatives `H̄_{n, q}` fixing `ε 0 = true`. -/
private abbrev HBar (n q : ℕ) (hn : 3 ≤ n) : Type :=
  Equiv.Perm (Fin n) × {ε : Fin n → Bool // ε ⟨0, by omega⟩ = true} × (ZMod q)ˣ

private lemma card_HBar (n q : ℕ) (hn : 3 ≤ n) (hq : 3 ≤ q) :
    Nat.card (HBar n q hn) = 2 ^ (n - 1) * n.factorial * Nat.totient q := by
  have : NeZero q := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card]
  let z0 : Fin n := ⟨0, by omega⟩
  have hsign : Fintype.card {ε : Fin n → Bool // ε z0 = true} = 2 ^ (n - 1) := by
    let e : {ε : Fin n → Bool // ε z0 = true} ≃ ({j : Fin n // j ≠ z0} → Bool) :=
      { toFun := fun f j => f.1 j.1
        invFun := fun g => ⟨fun j => if h : j = z0 then true else g ⟨j, h⟩, by simp⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext
          funext j
          by_cases h : j = z0
          · subst h; simp [hf]
          · simp [h]
        right_inv := fun g => by
          funext ⟨j, hj⟩
          simp [hj] }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
    have hc : Fintype.card {j : Fin n // j ≠ z0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp [Fintype.card_unique]
    rw [hc]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      hsign, ZMod.card_units_eq_totient]
  ring

private lemma isometric_iff_exists_HBar {n q : ℕ} (hn : 3 ≤ n) (s t : Omega n q) :
    Isometric s t ↔ ∃ g : HBar n q hn, actH (g.1, g.2.1.1, g.2.2) s = t := by
  rw [isometric_iff_exists_actH]
  let z0 : Fin n := ⟨0, by omega⟩
  constructor
  · rintro ⟨⟨σ, ε, c⟩, rfl⟩
    cases h0 : ε z0 with
    | true =>
      exact ⟨(σ, ⟨ε, h0⟩, c), rfl⟩
    | false =>
      refine ⟨(σ, ⟨fun j => !(ε j), by show !(ε z0) = true; simp [h0]⟩, -c), funext fun k => ?_⟩
      simp only [actH, signUnit_not, neg_mul, mul_neg, neg_neg]
  · rintro ⟨⟨σ, ⟨ε, _⟩, c⟩, rfl⟩
    exact ⟨(σ, ε, c), rfl⟩

/-- `hasNontrivialBarStab` is invariant under `Isometric`. -/
private lemma hasNontrivialBarStab_of_isometric {n q : ℕ}
    {s t : Omega n q} (hiso : Isometric s t) (hs : hasNontrivialBarStab s) :
    hasNontrivialBarStab t := by
  obtain ⟨τ, η, d, hst⟩ := hiso
  obtain ⟨σ, ε, c, hfix, hnt⟩ := hs
  -- Conjugate by (τ, η, d): t(τ(σ(τ⁻¹ j))) = ...
  let σ' : Equiv.Perm (Fin n) := (τ⁻¹.trans σ).trans τ
  let ε' : Fin n → Bool := fun j => (η (σ (τ⁻¹ j)) == ε (τ⁻¹ j)) == η (τ⁻¹ j)
  refine ⟨σ', ε', c, ?_, ?_⟩
  · intro j
    have h1 := hst (σ (τ⁻¹ j))
    have h2 := hst (τ⁻¹ j)
    have h3 := hfix (τ⁻¹ j)
    have hj : τ (τ⁻¹ j) = j := τ.apply_symm_apply j
    rw [hj] at h2
    have hσ' : σ' j = τ (σ (τ⁻¹ j)) := rfl
    rw [hσ', h1, h3]
    have hsign : (signUnit (ε' j) : (ZMod q)ˣ) =
        signUnit (η (σ (τ⁻¹ j))) * signUnit (ε (τ⁻¹ j)) * signUnit (η (τ⁻¹ j)) := by
      simp only [ε', signUnit_beq]
    rw [hsign, h2]
    have hη2 : (signUnit (η (τ⁻¹ j)) : (ZMod q)ˣ) * signUnit (η (τ⁻¹ j)) = 1 :=
      signUnit_mul_self' _
    calc signUnit (η (σ (τ⁻¹ j))) * d * (signUnit (ε (τ⁻¹ j)) * c * s (τ⁻¹ j))
        = signUnit (η (σ (τ⁻¹ j))) * signUnit (ε (τ⁻¹ j)) *
            (signUnit (η (τ⁻¹ j)) * signUnit (η (τ⁻¹ j))) * c * (d * s (τ⁻¹ j)) := by
            rw [hη2, mul_one]; ac_rfl
      _ = signUnit (η (σ (τ⁻¹ j))) * signUnit (ε (τ⁻¹ j)) * signUnit (η (τ⁻¹ j)) * c *
            (signUnit (η (τ⁻¹ j)) * d * s (τ⁻¹ j)) := by ac_rfl
  · rintro ⟨hσ'1, hcase⟩
    apply hnt
    have hσ1 : σ = 1 := by
      apply Equiv.ext
      intro j
      have h := Equiv.Perm.congr_fun hσ'1 (τ j)
      simp only [σ', Equiv.Perm.coe_one, id_eq, Equiv.trans_apply] at h
      have h' := τ.injective h
      simpa [Equiv.Perm.inv_def] using h'
    refine ⟨hσ1, ?_⟩
    rcases hcase with ⟨hε', hc⟩ | ⟨hε', hc⟩
    · left
      refine ⟨fun j => ?_, hc⟩
      have hj := hε' (τ j)
      simp only [ε', hσ1, Equiv.Perm.coe_one, id_eq, Equiv.Perm.inv_def,
                 Equiv.symm_apply_apply] at hj
      cases hη : η j <;> cases hεj : ε j <;> simp [hη, hεj] at hj ⊢
    · right
      refine ⟨fun j => ?_, hc⟩
      have hj := hε' (τ j)
      simp only [ε', hσ1, Equiv.Perm.coe_one, id_eq, Equiv.Perm.inv_def,
                 Equiv.symm_apply_apply] at hj
      cases hη : η j <;> cases hεj : ε j <;> simp [hη, hεj] at hj ⊢

/-- For a fixed non-identity permutation `σ ≠ 1` and signs `ε`, at most `φ(q)^{n - 1}` tuples
`s : Omega n q` are fixed by `(σ, ε, c)` for some `c`. -/
private lemma card_fixed_by_perm_signs_le {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) (ε : Fin n → Bool) :
    Nat.card {s : Omega n q // ∃ c : (ZMod q)ˣ, ∀ j : Fin n, s (σ j) = signUnit (ε j) * c * s j} ≤
      (Nat.totient q) ^ (n - 1) := by
  have : NeZero q := ⟨by omega⟩
  -- Find an index `a` moved by `σ`.
  have hex_a : ∃ a : Fin n, σ a ≠ a := by
    by_contra hall
    push Not at hall
    exact hσ (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hex_a
  -- We find a target index `k : Fin n` such that restricting to `{j // j ≠ k}` is injective.
  have hbound_of_inj : ∀ k : Fin n,
      Function.Injective (fun x : {s : Omega n q // ∃ c : (ZMod q)ˣ,
        ∀ j : Fin n, s (σ j) = signUnit (ε j) * c * s j} =>
        fun j : {j : Fin n // j ≠ k} => x.1 j.1) →
      Nat.card {s : Omega n q // ∃ c : (ZMod q)ˣ,
        ∀ j : Fin n, s (σ j) = signUnit (ε j) * c * s j} ≤ (Nat.totient q) ^ (n - 1) := by
    intro k hinj
    open Classical in
    calc Nat.card {s : Omega n q // ∃ c : (ZMod q)ˣ,
            ∀ j : Fin n, s (σ j) = signUnit (ε j) * c * s j}
        ≤ Nat.card ({j : Fin n // j ≠ k} → (ZMod q)ˣ) := Nat.card_le_card_of_injective _ hinj
      _ = Fintype.card ({j : Fin n // j ≠ k} → (ZMod q)ˣ) := Nat.card_eq_fintype_card
      _ = (Nat.totient q) ^ (n - 1) := by
          rw [Fintype.card_fun, ZMod.card_units_eq_totient, Fintype.card_subtype_compl,
              Fintype.card_fin]
          simp [Fintype.card_unique]
  by_cases h2 : σ (σ a) ≠ a
  · -- Case 1: `a, σ a, σ (σ a)` are three distinct indices; `k = σ (σ a)`.
    have hσa_ne : σ a ≠ σ (σ a) := fun h => ha (σ.injective h).symm
    apply hbound_of_inj (σ (σ a))
    rintro ⟨s₁, c₁, h₁⟩ ⟨s₂, c₂, h₂⟩ heq
    apply Subtype.ext
    dsimp only
    have hagree : ∀ j : Fin n, j ≠ σ (σ a) → s₁ j = s₂ j := fun j hj =>
      congrFun heq ⟨j, hj⟩
    have hsa : s₁ a = s₂ a := hagree a h2.symm
    have hsσa : s₁ (σ a) = s₂ (σ a) := hagree (σ a) hσa_ne
    have hc : c₁ = c₂ := by
      have e1 := h₁ a
      have e2 := h₂ a
      rw [hsa, hsσa] at e1
      have hmul : signUnit (ε a) * c₁ * s₂ a = signUnit (ε a) * c₂ * s₂ a := e1.symm.trans e2
      exact mul_left_cancel (mul_right_cancel hmul)
    funext j
    by_cases hj : j = σ (σ a)
    · subst hj
      rw [h₁ (σ a), h₂ (σ a), hc, hsσa]
    · exact hagree j hj
  · -- Case 2: `σ (σ a) = a`. Since `n ≥ 3`, pick `b ∉ {a, σ a}`.
    push Not at h2
    have hex_b : ∃ b : Fin n, b ≠ a ∧ b ≠ σ a := by
      have hcard : ({a, σ a} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have hlt : ({a, σ a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact ⟨b, hb.1, hb.2⟩
    obtain ⟨b, hba, hbσa⟩ := hex_b
    by_cases hσb : σ b ≠ b
    · -- Subcase 2a: `σ b ∉ {a, σ a, b}`; `k = σ b`.
      have ha_ne : a ≠ σ b := fun h => hbσa (σ.injective (by rw [h2, ← h])).symm
      have hσa_ne : σ a ≠ σ b := fun h => hba (σ.injective h).symm
      apply hbound_of_inj (σ b)
      rintro ⟨s₁, c₁, h₁⟩ ⟨s₂, c₂, h₂⟩ heq
      apply Subtype.ext
      dsimp only
      have hagree : ∀ j : Fin n, j ≠ σ b → s₁ j = s₂ j := fun j hj =>
        congrFun heq ⟨j, hj⟩
      have hsa : s₁ a = s₂ a := hagree a ha_ne
      have hsσa : s₁ (σ a) = s₂ (σ a) := hagree (σ a) hσa_ne
      have hsb : s₁ b = s₂ b := hagree b hσb.symm
      have hc : c₁ = c₂ := by
        have e1 := h₁ a
        have e2 := h₂ a
        rw [hsa, hsσa] at e1
        exact mul_left_cancel (mul_right_cancel (e1.symm.trans e2))
      funext j
      by_cases hj : j = σ b
      · subst hj
        rw [h₁ b, h₂ b, hc, hsb]
      · exact hagree j hj
    · -- Subcase 2b: `σ b = b`; `c = signUnit (ε b)`, so `k = σ a`.
      push Not at hσb
      apply hbound_of_inj (σ a)
      rintro ⟨s₁, c₁, h₁⟩ ⟨s₂, c₂, h₂⟩ heq
      apply Subtype.ext
      dsimp only
      have hagree : ∀ j : Fin n, j ≠ σ a → s₁ j = s₂ j := fun j hj =>
        congrFun heq ⟨j, hj⟩
      have hc1 : c₁ = signUnit (ε b) := by
        have e1 := h₁ b
        rw [hσb] at e1
        have hmul : signUnit (ε b) * c₁ = 1 := by
          have : (signUnit (ε b) * c₁) * s₁ b = 1 * s₁ b := by simpa [one_mul] using e1.symm
          exact mul_right_cancel this
        calc c₁ = signUnit (ε b) * (signUnit (ε b) * c₁) := by
                rw [← mul_assoc, signUnit_mul_self', one_mul]
          _ = signUnit (ε b) := by rw [hmul, mul_one]
      have hc2 : c₂ = signUnit (ε b) := by
        have e2 := h₂ b
        rw [hσb] at e2
        have hmul : signUnit (ε b) * c₂ = 1 := by
          have : (signUnit (ε b) * c₂) * s₂ b = 1 * s₂ b := by simpa [one_mul] using e2.symm
          exact mul_right_cancel this
        calc c₂ = signUnit (ε b) * (signUnit (ε b) * c₂) := by
                rw [← mul_assoc, signUnit_mul_self', one_mul]
          _ = signUnit (ε b) := by rw [hmul, mul_one]
      funext j
      by_cases hj : j = σ a
      · subst hj
        rw [h₁ a, h₂ a, hc1, hc2, hagree a ha.symm]
      · exact hagree j hj

/-- Any tuple with a nontrivial stabilizer in `H̄_{n, q}` has a stabilizer with `σ ≠ 1`. -/
private lemma hasNontrivialBarStab_perm_ne_one {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q)
    {s : Omega n q} (hs : hasNontrivialBarStab s) :
    ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (c : (ZMod q)ˣ),
      σ ≠ 1 ∧ ∀ j : Fin n, s (σ j) = signUnit (ε j) * c * s j := by
  obtain ⟨σ, ε, c, hfix, hnt⟩ := hs
  refine ⟨σ, ε, c, ?_, hfix⟩
  intro hσ1
  apply hnt
  refine ⟨hσ1, ?_⟩
  have h1 : ∀ j : Fin n, signUnit (ε j) * c = 1 := by
    intro j
    have hj := hfix j
    rw [hσ1] at hj
    have : (signUnit (ε j) * c) * s j = 1 * s j := by simpa using hj.symm
    exact mul_right_cancel this
  let z0 : Fin n := ⟨0, by omega⟩
  have heq_sign : ∀ j : Fin n, ε j = ε z0 := by
    intro j
    have : signUnit (ε j) * c = signUnit (ε z0) * c := (h1 j).trans (h1 z0).symm
    exact signUnit_injective hq (mul_right_cancel this)
  cases h0 : ε z0 with
  | true =>
    left
    refine ⟨fun j => (heq_sign j).trans h0, ?_⟩
    have := h1 z0
    simpa [h0, signUnit] using this
  | false =>
    right
    refine ⟨fun j => (heq_sign j).trans h0, ?_⟩
    have hmul := h1 z0
    rw [h0] at hmul
    simp only [signUnit, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hmul
    calc c = -(-c) := (neg_neg c).symm
      _ = -1 := by rw [hmul]

/-- For a tuple with trivial stabilizer in `H̄_{n, q}`, the action of `H̄_{n, q}` is injective. -/
private lemma actH_HBar_injective_of_not_stab {n q : ℕ} (hn : 3 ≤ n)
    {s : Omega n q} (hfree : ¬ hasNontrivialBarStab s) :
    Function.Injective (fun g : HBar n q hn => actH (g.1, g.2.1.1, g.2.2) s) := by
  let z0 : Fin n := ⟨0, by omega⟩
  rintro ⟨σ₁, ⟨ε₁, hε₁⟩, c₁⟩ ⟨σ₂, ⟨ε₂, hε₂⟩, c₂⟩ heq
  have hpt : ∀ j : Fin n,
      s (σ₁⁻¹ (σ₂ j)) = signUnit (ε₁ (σ₁⁻¹ (σ₂ j)) == ε₂ j) * (c₁⁻¹ * c₂) * s j := by
    intro j
    have hk := congrFun heq (σ₂ j)
    simp only [actH] at hk
    have hσ2 : σ₂⁻¹ (σ₂ j) = j := σ₂.symm_apply_apply j
    rw [hσ2] at hk
    -- hk : signUnit (ε₁ (σ₁⁻¹ (σ₂ j))) * c₁ * s (σ₁⁻¹ (σ₂ j)) = signUnit (ε₂ j) * c₂ * s j
    have hinv : signUnit (ε₁ (σ₁⁻¹ (σ₂ j))) * c₁⁻¹ *
        (signUnit (ε₁ (σ₁⁻¹ (σ₂ j))) * c₁ * s (σ₁⁻¹ (σ₂ j))) = s (σ₁⁻¹ (σ₂ j)) := by
      have hm : (signUnit (ε₁ (σ₁⁻¹ (σ₂ j))) : (ZMod q)ˣ) * signUnit (ε₁ (σ₁⁻¹ (σ₂ j))) = 1 :=
        signUnit_mul_self' _
      calc signUnit (ε₁ (σ₁⁻¹ (σ₂ j))) * c₁⁻¹ *
            (signUnit (ε₁ (σ₁⁻¹ (σ₂ j))) * c₁ * s (σ₁⁻¹ (σ₂ j)))
          = (signUnit (ε₁ (σ₁⁻¹ (σ₂ j))) * signUnit (ε₁ (σ₁⁻¹ (σ₂ j)))) *
              (c₁⁻¹ * c₁) * s (σ₁⁻¹ (σ₂ j)) := by ac_rfl
        _ = s (σ₁⁻¹ (σ₂ j)) := by rw [hm, inv_mul_cancel, one_mul, one_mul]
    rw [← hinv, hk, signUnit_beq]
    ac_rfl
  have htriv : ¬ ¬ ((σ₂.trans σ₁⁻¹) = 1 ∧
      (((∀ j : Fin n, (ε₁ (σ₁⁻¹ (σ₂ j)) == ε₂ j) = true) ∧ c₁⁻¹ * c₂ = 1) ∨
       ((∀ j : Fin n, (ε₁ (σ₁⁻¹ (σ₂ j)) == ε₂ j) = false) ∧ c₁⁻¹ * c₂ = -1))) := by
    intro hnt
    exact hfree ⟨σ₂.trans σ₁⁻¹, fun j => (ε₁ (σ₁⁻¹ (σ₂ j)) == ε₂ j), c₁⁻¹ * c₂, hpt, hnt⟩
  push Not at htriv
  obtain ⟨hσ, hcase⟩ := htriv
  have hσeq : σ₁ = σ₂ := by
    apply Equiv.ext
    intro j
    have h := Equiv.Perm.congr_fun hσ j
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.trans_apply] at h
    exact (σ₁.symm_apply_eq.mp h).symm
  subst hσeq
  rcases hcase with ⟨hε, hc⟩ | ⟨hε, hc⟩
  · have hεeq : ε₁ = ε₂ := by
      funext j
      have hj := hε j
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, beq_iff_eq] at hj
      exact hj
    have hceq : c₁ = c₂ := by
      calc c₁ = c₁ * 1 := (mul_one c₁).symm
        _ = c₁ * (c₁⁻¹ * c₂) := by rw [hc]
        _ = c₂ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    simp only [Prod.mk.injEq, Subtype.mk.injEq, true_and]
    exact ⟨hεeq, hceq⟩
  · exfalso
    have h0 := hε z0
    have hσ1z : σ₁⁻¹ (σ₁ z0) = z0 := σ₁.symm_apply_apply z0
    rw [hσ1z] at h0
    change (ε₁ ⟨0, by omega⟩ == ε₂ ⟨0, by omega⟩) = false at h0
    rw [hε₁, hε₂] at h0
    simp at h0

/-- Lemma 6.1(1) (orbit-stabilizer reduction and `#𝔏(n, q)` bounds). -/
theorem lem_6_1_orbit_bounds_proved (n q : ℕ) (hn : 3 ≤ n) (hq : 3 ≤ q) :
    Nat.card {s : Omega n q // hasNontrivialBarStab s} ≤
      2 ^ n * n.factorial * (Nat.totient q) ^ (n - 1) ∧
    (∀ s : Omega n q,
      Nat.totient q ≤ Nat.card {t : Omega n q // Isometric s t} ∧
      Nat.card {t : Omega n q // Isometric s t} ≤
        2 ^ (n - 1) * n.factorial * Nat.totient q) ∧
    (∀ B : Set (Omega n q), IsIsometryInvariant B →
      (Nat.card {L : LensClass n q // ∃ s ∈ B, Quotient.mk (isometricSetoid n q) s = L} : ℝ) ≤
        (Nat.card {s : Omega n q // s ∈ B} : ℝ) /
          ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ)) +
        (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 2)) ∧
    (((Nat.totient q : ℝ) ^ (n - 1)) / ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) ≤
      (lensCount n q : ℝ) ∧
     (lensCount n q : ℝ) ≤
      ((Nat.totient q : ℝ) ^ (n - 1)) / ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) +
        (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 2)) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hphi_pos_r : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
  have hcard_omega : Fintype.card (Omega n q) = (Nat.totient q) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card_units_eq_totient]
  have hHbar_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ) := by
    positivity
  -- Part 1: stabilizer count bound
  have hpart1 : Nat.card {s : Omega n q // hasNontrivialBarStab s} ≤
      2 ^ n * n.factorial * (Nat.totient q) ^ (n - 1) := by
    let S : Finset (Omega n q) := Finset.univ.filter fun s => hasNontrivialBarStab s
    have hcard_eq : Nat.card {s : Omega n q // hasNontrivialBarStab s} = S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_eq]
    let T (p : Equiv.Perm (Fin n) × (Fin n → Bool)) : Finset (Omega n q) :=
      if p.1 = 1 then ∅
      else Finset.univ.filter fun s =>
        ∃ c : (ZMod q)ˣ, ∀ j : Fin n, s (p.1 j) = signUnit (p.2 j) * c * s j
    have hsub : S ⊆ Finset.univ.biUnion T := by
      intro s hs
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨σ, ε, c, hσ, hfix⟩ := hasNontrivialBarStab_perm_ne_one hn hq hs
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T]
      refine ⟨(σ, ε), ?_⟩
      simp only [hσ, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c, hfix⟩
    calc S.card
        ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n) × (Fin n → Bool))), (T p).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n) × (Fin n → Bool))),
            (Nat.totient q) ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro ⟨σ, ε⟩ _
          by_cases hσ : σ = 1
          · simp [T, hσ]
          · simp only [T, hσ, ↓reduceIte]
            have hTcard :
                (Finset.univ.filter fun s : Omega n q =>
                  ∃ c : (ZMod q)ˣ, ∀ j : Fin n, s (σ j) = signUnit (ε j) * c * s j).card =
                Nat.card {s : Omega n q // ∃ c : (ZMod q)ˣ,
                  ∀ j : Fin n, s (σ j) = signUnit (ε j) * c * s j} := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            rw [hTcard]
            exact card_fixed_by_perm_signs_le hn hq σ hσ ε
      _ = Fintype.card (Equiv.Perm (Fin n) × (Fin n → Bool)) * (Nat.totient q) ^ (n - 1) := by
          simp
      _ = 2 ^ n * n.factorial * (Nat.totient q) ^ (n - 1) := by
          rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_bool]
          ring
  -- Part 2: orbit size bounds
  have hpart2 : ∀ s : Omega n q,
      Nat.totient q ≤ Nat.card {t : Omega n q // Isometric s t} ∧
      Nat.card {t : Omega n q // Isometric s t} ≤
        2 ^ (n - 1) * n.factorial * Nat.totient q := by
    intro s
    constructor
    · -- Lower bound via scalar multiplication `c ↦ (fun j => c * s j)`
      let f : (ZMod q)ˣ → {t : Omega n q // Isometric s t} := fun c =>
        ⟨fun j => c * s j, ⟨1, fun _ => true, c, fun j => by simp [signUnit]⟩⟩
      have hfinj : Function.Injective f := by
        intro c₁ c₂ h
        have h0 := congrFun (congrArg Subtype.val h) ⟨0, by omega⟩
        exact mul_right_cancel h0
      calc Nat.totient q
          = Fintype.card (ZMod q)ˣ := (ZMod.card_units_eq_totient q).symm
        _ = Nat.card (ZMod q)ˣ := Nat.card_eq_fintype_card.symm
        _ ≤ Nat.card {t : Omega n q // Isometric s t} := Nat.card_le_card_of_injective f hfinj
    · -- Upper bound via surjection from `HBar n q hn`
      let g : HBar n q hn → {t : Omega n q // Isometric s t} := fun x =>
        ⟨actH (x.1, x.2.1.1, x.2.2) s, (isometric_iff_exists_HBar hn s _).mpr ⟨x, rfl⟩⟩
      have hgsurj : Function.Surjective g := by
        rintro ⟨t, ht⟩
        obtain ⟨x, rfl⟩ := (isometric_iff_exists_HBar hn s t).mp ht
        exact ⟨x, rfl⟩
      calc Nat.card {t : Omega n q // Isometric s t}
          ≤ Nat.card (HBar n q hn) := Nat.card_le_card_of_surjective g hgsurj
        _ = 2 ^ (n - 1) * n.factorial * Nat.totient q := card_HBar n q hn hq
  -- Exact orbit size for free tuples
  have hfree_orbit : ∀ s : Omega n q, ¬ hasNontrivialBarStab s →
      (Finset.univ.filter fun t : Omega n q =>
        Quotient.mk (isometricSetoid n q) t = Quotient.mk (isometricSetoid n q) s).card =
        2 ^ (n - 1) * n.factorial * Nat.totient q := by
    intro s hfree
    have hfilt : (Finset.univ.filter fun t : Omega n q =>
        Quotient.mk (isometricSetoid n q) t = Quotient.mk (isometricSetoid n q) s) =
        Finset.univ.filter fun t : Omega n q => Isometric s t := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact (isometric_equivalence n q).symm (Quotient.exact h)
      · intro h
        exact Quotient.sound ((isometric_equivalence n q).symm h)
    rw [hfilt]
    let g : HBar n q hn → {t : Omega n q // Isometric s t} := fun x =>
      ⟨actH (x.1, x.2.1.1, x.2.2) s, (isometric_iff_exists_HBar hn s _).mpr ⟨x, rfl⟩⟩
    have hgbij : Function.Bijective g := by
      refine ⟨fun x₁ x₂ h => actH_HBar_injective_of_not_stab hn hfree (congrArg Subtype.val h), ?_⟩
      rintro ⟨t, ht⟩
      obtain ⟨x, rfl⟩ := (isometric_iff_exists_HBar hn s t).mp ht
      exact ⟨x, rfl⟩
    rw [← Fintype.card_subtype, ← Fintype.card_of_bijective hgbij, ← Nat.card_eq_fintype_card,
        card_HBar n q hn hq]
  -- Helper: fiber size for any class L
  have hfiber_ge : ∀ L : LensClass n q,
      Nat.totient q ≤
        (Finset.univ.filter fun t : Omega n q => Quotient.mk (isometricSetoid n q) t = L).card := by
    intro L
    refine Quotient.inductionOn L fun s => ?_
    have hfilt : (Finset.univ.filter fun t : Omega n q =>
        Quotient.mk (isometricSetoid n q) t = Quotient.mk (isometricSetoid n q) s).card =
        Nat.card {t : Omega n q // Isometric s t} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (isometric_equivalence n q).symm (Quotient.exact h),
             fun h => Quotient.sound ((isometric_equivalence n q).symm h)⟩
    rw [hfilt]
    exact (hpart2 s).1
  have hfiber_le : ∀ L : LensClass n q,
      (Finset.univ.filter fun t : Omega n q => Quotient.mk (isometricSetoid n q) t = L).card ≤
        2 ^ (n - 1) * n.factorial * Nat.totient q := by
    intro L
    refine Quotient.inductionOn L fun s => ?_
    have hfilt : (Finset.univ.filter fun t : Omega n q =>
        Quotient.mk (isometricSetoid n q) t = Quotient.mk (isometricSetoid n q) s).card =
        Nat.card {t : Omega n q // Isometric s t} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (isometric_equivalence n q).symm (Quotient.exact h),
             fun h => Quotient.sound ((isometric_equivalence n q).symm h)⟩
    rw [hfilt]
    exact (hpart2 s).2
  -- Part 3: isometry-invariant subset B
  have hpart3 : ∀ B : Set (Omega n q), IsIsometryInvariant B →
      (Nat.card {L : LensClass n q // ∃ s ∈ B, Quotient.mk (isometricSetoid n q) s = L} : ℝ) ≤
        (Nat.card {s : Omega n q // s ∈ B} : ℝ) /
          ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ)) +
        (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 2) := by
    intro B hBinv
    let Q_B : Finset (LensClass n q) :=
      Finset.univ.filter fun L => ∃ s ∈ B, Quotient.mk (isometricSetoid n q) s = L
    let Q_free : Finset (LensClass n q) :=
      Q_B.filter fun L => ∀ s : Omega n q, Quotient.mk (isometricSetoid n q) s = L →
        ¬ hasNontrivialBarStab s
    let Q_stab : Finset (LensClass n q) :=
      Q_B.filter fun L => ∃ s : Omega n q, Quotient.mk (isometricSetoid n q) s = L ∧
        hasNontrivialBarStab s
    have hQB_card : Nat.card {L : LensClass n q //
        ∃ s ∈ B, Quotient.mk (isometricSetoid n q) s = L} = Q_B.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hQB_split : Q_B.card ≤ Q_free.card + Q_stab.card := by
      have hsub : Q_B ⊆ Q_free ∪ Q_stab := by
        intro L hL
        by_cases h : ∀ s : Omega n q, Quotient.mk (isometricSetoid n q) s = L →
            ¬ hasNontrivialBarStab s
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h⟩)
        · push Not at h
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le Q_free Q_stab)
    -- Bound Q_free via fiber partition inside B
    have hfree_bound :
        Q_free.card * (2 ^ (n - 1) * n.factorial * Nat.totient q) ≤
          Nat.card {s : Omega n q // s ∈ B} := by
      let Bfin : Finset (Omega n q) := Finset.univ.filter fun s => s ∈ B
      have hBcard : Nat.card {s : Omega n q // s ∈ B} = Bfin.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hBcard]
      have hsum_eq :
          ∑ L ∈ Q_free, (Finset.univ.filter fun t : Omega n q =>
            Quotient.mk (isometricSetoid n q) t = L).card =
          (Q_free.biUnion fun L => Finset.univ.filter fun t : Omega n q =>
            Quotient.mk (isometricSetoid n q) t = L).card := by
        symm
        apply Finset.card_biUnion
        intro L₁ _ L₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        exact hne (ht₁.symm.trans ht₂)
      have hsubB : (Q_free.biUnion fun L => Finset.univ.filter fun t : Omega n q =>
          Quotient.mk (isometricSetoid n q) t = L) ⊆ Bfin := by
        intro t ht
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨L, hL, htL⟩ := ht
        have hLB : L ∈ Q_B := (Finset.mem_filter.mp hL).1
        obtain ⟨s, hsB, hsL⟩ := (Finset.mem_filter.mp hLB).2
        have hiso : Isometric s t := Quotient.exact (hsL.trans htL.symm)
        simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hBinv s t hiso hsB
      calc Q_free.card * (2 ^ (n - 1) * n.factorial * Nat.totient q)
          = ∑ L ∈ Q_free, (Finset.univ.filter fun t : Omega n q =>
              Quotient.mk (isometricSetoid n q) t = L).card := by
            rw [← smul_eq_mul, ← Finset.sum_const]
            apply Finset.sum_congr rfl
            intro L hL
            have hLB : L ∈ Q_B := (Finset.mem_filter.mp hL).1
            have hLfree := (Finset.mem_filter.mp hL).2
            obtain ⟨s, -, hsL⟩ := (Finset.mem_filter.mp hLB).2
            rw [← hsL]
            exact (hfree_orbit s (hLfree s hsL)).symm
        _ = (Q_free.biUnion fun L => Finset.univ.filter fun t : Omega n q =>
              Quotient.mk (isometricSetoid n q) t = L).card := hsum_eq
        _ ≤ Bfin.card := Finset.card_le_card hsubB
    -- Bound Q_stab via fiber partition inside `hasNontrivialBarStab`
    have hstab_bound :
        Q_stab.card * Nat.totient q ≤ Nat.card {s : Omega n q // hasNontrivialBarStab s} := by
      let Sfin : Finset (Omega n q) := Finset.univ.filter fun s => hasNontrivialBarStab s
      have hScard : Nat.card {s : Omega n q // hasNontrivialBarStab s} = Sfin.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hScard]
      have hsum_eq :
          ∑ L ∈ Q_stab, (Finset.univ.filter fun t : Omega n q =>
            Quotient.mk (isometricSetoid n q) t = L).card =
          (Q_stab.biUnion fun L => Finset.univ.filter fun t : Omega n q =>
            Quotient.mk (isometricSetoid n q) t = L).card := by
        symm
        apply Finset.card_biUnion
        intro L₁ _ L₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        exact hne (ht₁.symm.trans ht₂)
      have hsubS : (Q_stab.biUnion fun L => Finset.univ.filter fun t : Omega n q =>
          Quotient.mk (isometricSetoid n q) t = L) ⊆ Sfin := by
        intro t ht
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨L, hL, htL⟩ := ht
        obtain ⟨s, hsL, hs_stab⟩ := (Finset.mem_filter.mp hL).2
        have hiso : Isometric s t := Quotient.exact (hsL.trans htL.symm)
        simp only [Sfin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hasNontrivialBarStab_of_isometric hiso hs_stab
      calc Q_stab.card * Nat.totient q
          = ∑ _L ∈ Q_stab, Nat.totient q := by simp
        _ ≤ ∑ L ∈ Q_stab, (Finset.univ.filter fun t : Omega n q =>
              Quotient.mk (isometricSetoid n q) t = L).card :=
            Finset.sum_le_sum fun L _ => hfiber_ge L
        _ = (Q_stab.biUnion fun L => Finset.univ.filter fun t : Omega n q =>
              Quotient.mk (isometricSetoid n q) t = L).card := hsum_eq
        _ ≤ Sfin.card := Finset.card_le_card hsubS
    have hfree_r : (Q_free.card : ℝ) ≤
        (Nat.card {s : Omega n q // s ∈ B} : ℝ) /
          ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ)) := by
      rw [le_div_iff₀ hHbar_pos]
      exact_mod_cast hfree_bound
    have hstab_r : (Q_stab.card : ℝ) ≤
        (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 2) := by
      have h1 : Q_stab.card * Nat.totient q ≤ 2 ^ n * n.factorial * (Nat.totient q) ^ (n - 1) :=
        hstab_bound.trans hpart1
      have h1r : (Q_stab.card : ℝ) * (Nat.totient q : ℝ) ≤
          (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 1) := by
        exact_mod_cast h1
      have hpow : (Nat.totient q : ℝ) ^ (n - 1) =
          (Nat.totient q : ℝ) ^ (n - 2) * (Nat.totient q : ℝ) := by
        have hsub1 : n - 1 = (n - 2) + 1 := by omega
        rw [hsub1, pow_succ]
      rw [hpow, ← mul_assoc] at h1r
      exact le_of_mul_le_mul_right h1r hphi_pos_r
    rw [hQB_card]
    have hsplit_r : (Q_B.card : ℝ) ≤ (Q_free.card : ℝ) + (Q_stab.card : ℝ) := by
      exact_mod_cast hQB_split
    linarith
  -- Part 4: bounds on `lensCount n q`
  have hpart4 :
      ((Nat.totient q : ℝ) ^ (n - 1)) / ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) ≤
        (lensCount n q : ℝ) ∧
      (lensCount n q : ℝ) ≤
        ((Nat.totient q : ℝ) ^ (n - 1)) / ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) +
          (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 2) := by
    constructor
    · -- Lower bound by summing fiber sizes over all `LensClass n q`
      have hsum_all :
          (Nat.totient q) ^ n ≤ lensCount n q * (2 ^ (n - 1) * n.factorial * Nat.totient q) := by
        have hbi : (Finset.univ : Finset (Omega n q)) =
            Finset.univ.biUnion fun L : LensClass n q =>
              Finset.univ.filter fun t : Omega n q => Quotient.mk (isometricSetoid n q) t = L := by
          ext t
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          exact ⟨Quotient.mk (isometricSetoid n q) t, rfl⟩
        have hcard_part : (Finset.univ : Finset (Omega n q)).card =
            ∑ L : LensClass n q, (Finset.univ.filter fun t : Omega n q =>
              Quotient.mk (isometricSetoid n q) t = L).card := by
          conv_lhs => rw [hbi]
          apply Finset.card_biUnion
          intro L₁ _ L₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          exact hne (ht₁.symm.trans ht₂)
        calc (Nat.totient q) ^ n
            = (Finset.univ : Finset (Omega n q)).card := by rw [Finset.card_univ, hcard_omega]
          _ = ∑ L : LensClass n q, (Finset.univ.filter fun t : Omega n q =>
                Quotient.mk (isometricSetoid n q) t = L).card := hcard_part
          _ ≤ ∑ _L : LensClass n q, (2 ^ (n - 1) * n.factorial * Nat.totient q) :=
              Finset.sum_le_sum fun L _ => hfiber_le L
          _ = lensCount n q * (2 ^ (n - 1) * n.factorial * Nat.totient q) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, lensCount,
                  Nat.card_eq_fintype_card]
      have hsum_r : (Nat.totient q : ℝ) ^ n ≤
          (lensCount n q : ℝ) * ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ)) := by
        exact_mod_cast hsum_all
      have hpow : (Nat.totient q : ℝ) ^ n =
          (Nat.totient q : ℝ) ^ (n - 1) * (Nat.totient q : ℝ) := by
        have hsub1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hsub1, pow_succ]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) := by positivity
      rw [div_le_iff₀ hden_pos]
      have hmul : (Nat.totient q : ℝ) ^ (n - 1) * (Nat.totient q : ℝ) ≤
          ((lensCount n q : ℝ) * ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ))) * (Nat.totient q : ℝ) := by
        rw [← hpow]
        linarith
      exact le_of_mul_le_mul_right hmul hphi_pos_r
    · -- Upper bound by applying Part 3 to `B = Set.univ`
      have h3 := hpart3 Set.univ (fun _ _ _ _ => trivial)
      have hQuniv : Nat.card {L : LensClass n q //
          ∃ s ∈ (Set.univ : Set (Omega n q)), Quotient.mk (isometricSetoid n q) s = L} =
          lensCount n q := by
        rw [lensCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_congr
          { toFun := fun x => x.1
            invFun := fun L => ⟨L, Quotient.inductionOn L fun s => ⟨s, trivial, rfl⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
      have hOuniv : Nat.card {s : Omega n q // s ∈ (Set.univ : Set (Omega n q))} =
          (Nat.totient q) ^ n := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun s : Omega n q => s ∈ (Set.univ : Set (Omega n q))) =
            Finset.univ := Finset.filter_true_of_mem (fun _ _ => trivial)
        rw [hfilt, Finset.card_univ, hcard_omega]
      rw [hQuniv, hOuniv] at h3
      have hpow : ((Nat.totient q : ℝ) ^ n) /
          ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ)) =
          ((Nat.totient q : ℝ) ^ (n - 1)) / ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) := by
        have hphi_pow : (Nat.totient q : ℝ) ^ n =
            (Nat.totient q : ℝ) ^ (n - 1) * (Nat.totient q : ℝ) := by
          have hsub1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hsub1, pow_succ]
        rw [hphi_pow]
        have hne : (Nat.totient q : ℝ) ≠ 0 := hphi_pos_r.ne'
        have hdne : (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hne, hdne]
      have h3' : (lensCount n q : ℝ) ≤
          ((Nat.totient q : ℝ) ^ n) /
            ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) * (Nat.totient q : ℝ)) +
          (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 2) := by
        simpa [Nat.cast_pow] using h3
      rw [hpow] at h3'
      exact h3'
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Part 2: Elementary Möbius + Jensen Denominator Lower Bound (Lemma 6.1(2)) -/

/-- For every `q ≥ 1`, `φ(q) = ∑_{d ∣ q} μ(d) (q / d)` in `ℤ`. -/
private lemma totient_eq_sum_moebius_div (q : ℕ) (hq : 1 ≤ q) :
    (Nat.totient q : ℤ) =
      ∑ d ∈ q.divisors, ArithmeticFunction.moebius d * ((q / d : ℕ) : ℤ) := by
  have hphi : ((Finset.Icc 1 q).filter fun k => Nat.Coprime k q).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    by_cases hq1 : q = 1
    · subst hq1; decide
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
      constructor
      · rintro ⟨⟨_, hkq⟩, hcop⟩
        refine ⟨?_, hcop⟩
        by_contra hge
        have hkeq : k = q := by omega
        subst hkeq
        have := hcop.gcd_eq_one
        rw [Nat.gcd_self] at this
        exact hq1 this
      · rintro ⟨hkq, hcop⟩
        refine ⟨⟨?_, le_of_lt hkq⟩, hcop⟩
        by_contra hk0
        have : k = 0 := by omega
        subst this
        have := hcop.gcd_eq_one
        rw [Nat.gcd_zero_right] at this
        exact hq1 this
  rw [← hphi]
  have hcard : (((Finset.Icc 1 q).filter fun k => Nat.Coprime k q).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 q, (if Nat.Coprime k q then (1 : ℤ) else 0) := by
    rw [Finset.sum_boole]
  rw [hcard]
  have hrewrite :
      ∑ k ∈ Finset.Icc 1 q, (if Nat.Coprime k q then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.Icc 1 q, ∑ e ∈ q.divisors,
        if e ∣ k then ArithmeticFunction.moebius e else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    exact coprime_indicator_mobius k q hq
  rw [hrewrite, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have hbij : ((Finset.Icc 1 q).filter (e ∣ ·)).card = (Finset.Icc 1 (q / e)).card := by
    refine Finset.card_bij (fun k _ => k / e) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨⟨hk1, hkq⟩, ⟨m, rfl⟩⟩ := hk
      rw [Nat.mul_div_cancel_left _ he_pos]
      exact ⟨by nlinarith, (Nat.le_div_iff_mul_le he_pos).mpr (by linarith)⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      refine ⟨e * m, ?_, Nat.mul_div_cancel_left m he_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le he_pos).mp hm.2⟩,
             dvd_mul_right e m⟩
  rw [hbij]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]

/-- Triangular sum `∑_{m=1}^k m = k(k+1)/2` in `ℝ`. -/
private lemma sum_Icc_id_real (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) from by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- Exact Möbius identity for the totient summatory function:
`∑_{q=1}^N φ(q) = ∑_{d=1}^N μ(d) * ((N / d) * (N / d + 1) / 2)`. -/
private lemma sum_totient_eq_sum_moebius_tri (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) =
      ∑ d ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius d : ℝ) *
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
  have h1 : ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) =
      ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hint := totient_eq_sum_moebius_div q hq1
    have hr := congrArg (Int.cast (R := ℝ)) hint
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using hr
  rw [h1]
  -- Swap sums over `(q, d)` with `1 ≤ q ≤ N, d ∣ q` to `(d, m)` with `1 ≤ d ≤ N, 1 ≤ m ≤ N / d`.
  have hswap :
      ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
        (ArithmeticFunction.moebius d : ℝ) * (m : ℝ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Sigma fun d : ℕ => ℕ)) ?_ ?_ ?_ ?_
    · rintro ⟨q, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hq1, hqN⟩, ⟨hdvd, hq0⟩⟩ := hp
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_le_q : d ≤ q := Nat.le_of_dvd (by omega) hdvd
      refine ⟨⟨hd_pos, hd_le_q.trans hqN⟩, ?_, ?_⟩
      · exact Nat.div_pos hd_le_q hd_pos
      · exact Nat.div_le_div_right hqN
    · rintro ⟨q₁, d₁⟩ hp₁ ⟨q₂, d₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have hpair : d₁ = d₂ ∧ q₁ / d₁ = q₂ / d₂ := by
        simpa [Sigma.ext_iff] using heq
      rcases hpair with ⟨hd, hm⟩
      subst hd
      have hq : q₁ = q₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hm]
      subst hq; rfl
    · rintro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      obtain ⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩⟩ := hp
      have hdm : d * m ≤ N := by
        calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hmN
          _ ≤ N := Nat.mul_div_le N d
      refine ⟨⟨d * m, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨by nlinarith, hdm⟩, dvd_mul_right d m, by nlinarith⟩
      · simp [Nat.mul_div_cancel_left m (by omega : 0 < d)]
    · intro p _; rfl
  rw [hswap]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum, sum_Icc_id_real]

private lemma moebius_mul_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    ArithmeticFunction.moebius (p * q) = 1 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
  norm_num

private lemma moebius_zero_of_sq_dvd {d p : ℕ} (hp : 2 ≤ p) (hdvd : p * p ∣ d) :
    ArithmeticFunction.moebius d = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsq
  have hu : IsUnit p := hsq p hdvd
  have hp1 : p = 1 := Nat.isUnit_iff.mp hu
  omega

private lemma moebius_val_le20 (d : ℕ) :
    (d = 1 → ArithmeticFunction.moebius d = 1) ∧
    (d = 2 → ArithmeticFunction.moebius d = -1) ∧
    (d = 3 → ArithmeticFunction.moebius d = -1) ∧
    (d = 4 → ArithmeticFunction.moebius d = 0) ∧
    (d = 5 → ArithmeticFunction.moebius d = -1) ∧
    (d = 6 → ArithmeticFunction.moebius d = 1) ∧
    (d = 7 → ArithmeticFunction.moebius d = -1) ∧
    (d = 8 → ArithmeticFunction.moebius d = 0) ∧
    (d = 9 → ArithmeticFunction.moebius d = 0) ∧
    (d = 10 → ArithmeticFunction.moebius d = 1) ∧
    (d = 11 → ArithmeticFunction.moebius d = -1) ∧
    (d = 12 → ArithmeticFunction.moebius d = 0) ∧
    (d = 13 → ArithmeticFunction.moebius d = -1) ∧
    (d = 14 → ArithmeticFunction.moebius d = 1) ∧
    (d = 15 → ArithmeticFunction.moebius d = 1) ∧
    (d = 16 → ArithmeticFunction.moebius d = 0) ∧
    (d = 17 → ArithmeticFunction.moebius d = -1) ∧
    (d = 18 → ArithmeticFunction.moebius d = 0) ∧
    (d = 19 → ArithmeticFunction.moebius d = -1) ∧
    (d = 20 → ArithmeticFunction.moebius d = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp
  · rintro rfl; exact ArithmeticFunction.moebius_apply_prime (by decide)
  · rintro rfl; exact ArithmeticFunction.moebius_apply_prime (by decide)
  · rintro rfl; exact moebius_zero_of_sq_dvd (p := 2) (by decide) (by decide)
  · rintro rfl; exact ArithmeticFunction.moebius_apply_prime (by decide)
  · rintro rfl; exact moebius_mul_prime (p := 2) (q := 3) (by decide) (by decide) (by decide)
  · rintro rfl; exact ArithmeticFunction.moebius_apply_prime (by decide)
  · rintro rfl; exact moebius_zero_of_sq_dvd (p := 2) (by decide) (by decide)
  · rintro rfl; exact moebius_zero_of_sq_dvd (p := 3) (by decide) (by decide)
  · rintro rfl; exact moebius_mul_prime (p := 2) (q := 5) (by decide) (by decide) (by decide)
  · rintro rfl; exact ArithmeticFunction.moebius_apply_prime (by decide)
  · rintro rfl; exact moebius_zero_of_sq_dvd (p := 2) (by decide) (by decide)
  · rintro rfl; exact ArithmeticFunction.moebius_apply_prime (by decide)
  · rintro rfl; exact moebius_mul_prime (p := 2) (q := 7) (by decide) (by decide) (by decide)
  · rintro rfl; exact moebius_mul_prime (p := 3) (q := 5) (by decide) (by decide) (by decide)
  · rintro rfl; exact moebius_zero_of_sq_dvd (p := 2) (by decide) (by decide)
  · rintro rfl; exact ArithmeticFunction.moebius_apply_prime (by decide)
  · rintro rfl; exact moebius_zero_of_sq_dvd (p := 3) (by decide) (by decide)
  · rintro rfl; exact ArithmeticFunction.moebius_apply_prime (by decide)
  · rintro rfl; exact moebius_zero_of_sq_dvd (p := 2) (by decide) (by decide)

private lemma tri_div_ge (N d : ℕ) (hd : 1 ≤ d) :
    (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) - (N : ℝ) / (2 * (d : ℝ)) ≤
      (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlow : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
    have hlt := Nat.lt_mul_div_succ N (by omega : 0 < d)
    have hr : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have hlow_nn : (0 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by positivity
  -- Use `k(k+1) ≥ (x - 1) * x` for `k ≥ max(0, x - 1)`.
  by_cases h1 : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ)
  · have hmul : ((N : ℝ) / (d : ℝ) - 1) * ((N : ℝ) / (d : ℝ)) ≤
        ((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) :=
      mul_le_mul hlow (by linarith) (by positivity) hlow_nn
    have hident : ((N : ℝ) / (d : ℝ) - 1) * ((N : ℝ) / (d : ℝ)) / 2 =
        (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) - (N : ℝ) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
    linarith
  · have hneg : (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) - (N : ℝ) / (2 * (d : ℝ)) ≤ 0 := by
      have hident : (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) - (N : ℝ) / (2 * (d : ℝ)) =
          ((N : ℝ) / (d : ℝ)) * ((N : ℝ) / (d : ℝ) - 1) / 2 := by
        field_simp [hd_pos.ne']
      rw [hident]
      have h0 : 0 ≤ (N : ℝ) / (d : ℝ) := by positivity
      nlinarith
    have hpos : 0 ≤ (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by positivity
    linarith

private lemma tri_div_le (N d : ℕ) (hd : 1 ≤ d) :
    (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) ≤
      (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) + (N : ℝ) / (2 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hup : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self N d
  have hmul : ((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) ≤
      ((N : ℝ) / (d : ℝ)) * ((N : ℝ) / (d : ℝ) + 1) :=
    mul_le_mul hup (by linarith) (by positivity) (by positivity)
  have hident : ((N : ℝ) / (d : ℝ)) * ((N : ℝ) / (d : ℝ) + 1) / 2 =
      (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) + (N : ℝ) / (2 * (d : ℝ)) := by
    field_simp [hd_pos.ne']
  linarith

/-- Telescoping tail bound `∑_{d=21}^N 1 / (d * (d - 1)) ≤ 1 / 20`. -/
private lemma sum_inv_mul_pred_le (N : ℕ) (hN : 21 ≤ N) :
    ∑ d ∈ Finset.Icc 21 N, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) ≤ 1 / 20 := by
  have htel : ∀ M : ℕ, 20 ≤ M →
      ∑ d ∈ Finset.Icc 21 M, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) =
        1 / 20 - 1 / (M : ℝ) := by
    intro M
    induction M with
    | zero => intro hM; omega
    | succ k ih =>
      intro hM
      by_cases hk : k = 19
      · subst hk
        have hIcc : Finset.Icc 21 20 = ∅ := by decide
        rw [hIcc, Finset.sum_empty]
        norm_num
      · have hk20 : 20 ≤ k := by omega
        have hIcc : Finset.Icc 21 (k + 1) = insert (k + 1) (Finset.Icc 21 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hk20]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hk0, hk1]
        ring
  rw [htel N (by omega)]
  have hNpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

/-- Elementary lower bound `∑_{q=1}^N φ(q) ≥ (252 / 1000) * N * (N + 1)` for all `N ≥ 100`. -/
private lemma sum_totient_lower (N : ℕ) (hN : 100 ≤ N) :
    (252 / 1000 : ℝ) * (N : ℝ) * ((N : ℝ) + 1) ≤
      ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) := by
  rw [sum_totient_eq_sum_moebius_tri]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 20 ∪ Finset.Icc 21 N := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 20) (Finset.Icc 21 N) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Head `d ∈ {1..20}`
  have hhead :
      (3026 / 10000 : ℝ) * (N : ℝ) ^ 2 - (44 / 100 : ℝ) * (N : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 20,
        (ArithmeticFunction.moebius d : ℝ) *
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
    have hIcc20 : Finset.Icc 1 20 =
        {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} := by decide
    rw [hIcc20]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
               OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hm1 := (moebius_val_le20 1).1 rfl
    have hm2 := (moebius_val_le20 2).2.1 rfl
    have hm3 := (moebius_val_le20 3).2.2.1 rfl
    have hm4 := (moebius_val_le20 4).2.2.2.1 rfl
    have hm5 := (moebius_val_le20 5).2.2.2.2.1 rfl
    have hm6 := (moebius_val_le20 6).2.2.2.2.2.1 rfl
    have hm7 := (moebius_val_le20 7).2.2.2.2.2.2.1 rfl
    have hm8 := (moebius_val_le20 8).2.2.2.2.2.2.2.1 rfl
    have hm9 := (moebius_val_le20 9).2.2.2.2.2.2.2.2.1 rfl
    have hm10 := (moebius_val_le20 10).2.2.2.2.2.2.2.2.2.1 rfl
    have hm11 := (moebius_val_le20 11).2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm12 := (moebius_val_le20 12).2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm13 := (moebius_val_le20 13).2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm14 := (moebius_val_le20 14).2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm15 := (moebius_val_le20 15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm16 := (moebius_val_le20 16).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm17 := (moebius_val_le20 17).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm18 := (moebius_val_le20 18).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm19 := (moebius_val_le20 19).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hm20 := (moebius_val_le20 20).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10,
        hm11, hm12, hm13, hm14, hm15, hm16, hm17, hm18, hm19, hm20]
    simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul, zero_mul,
               Nat.div_one, add_zero, zero_add]
    have h1 : (N : ℝ) * ((N : ℝ) + 1) / 2 = (N : ℝ) ^ 2 / 2 + (N : ℝ) / 2 := by ring
    have h2 := tri_div_le N 2 (by decide)
    have h3 := tri_div_le N 3 (by decide)
    have h5 := tri_div_le N 5 (by decide)
    have h6 := tri_div_ge N 6 (by decide)
    have h7 := tri_div_le N 7 (by decide)
    have h10 := tri_div_ge N 10 (by decide)
    have h11 := tri_div_le N 11 (by decide)
    have h13 := tri_div_le N 13 (by decide)
    have h14 := tri_div_ge N 14 (by decide)
    have h15 := tri_div_ge N 15 (by decide)
    have h17 := tri_div_le N 17 (by decide)
    have h19 := tri_div_le N 19 (by decide)
    norm_num at h2 h3 h5 h6 h7 h10 h11 h13 h14 h15 h17 h19
    have hNpos : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hN2pos : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    linarith [h1, h2, h3, h5, h6, h7, h10, h11, h13, h14, h15, h17, h19, hNpos, hN2pos]
  -- Tail `d ∈ {21..N}`
  have htail :
      -((3 / 80 : ℝ) * (N : ℝ) ^ 2 + ((N : ℝ) + 1) / 2) ≤
      ∑ d ∈ Finset.Icc 21 N,
        (ArithmeticFunction.moebius d : ℝ) *
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
    have hneg :
        ∑ d ∈ Finset.Icc 21 N,
          (-(((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2)) ≤
        ∑ d ∈ Finset.Icc 21 N,
          (ArithmeticFunction.moebius d : ℝ) *
            (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
      apply Finset.sum_le_sum
      intro d _
      have hmu_ge : (-1 : ℝ) ≤ (ArithmeticFunction.moebius d : ℝ) := by
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
          have : (-1 : ℤ) ^ ArithmeticFunction.cardFactors d = 1 ∨
              (-1 : ℤ) ^ ArithmeticFunction.cardFactors d = -1 :=
            neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors d)
          rcases this with h | h <;> rw [h] <;> norm_num
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          norm_num
      have htri_nn : (0 : ℝ) ≤ (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by positivity
      nlinarith
    have hup :
        ∑ d ∈ Finset.Icc 21 N,
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) ≤
        (3 / 80 : ℝ) * (N : ℝ) ^ 2 + ((N : ℝ) + 1) / 2 := by
      let S1 := (Finset.Icc 21 N).filter fun d => 2 * d ≤ N
      let S2 := (Finset.Icc 21 N).filter fun d => ¬ (2 * d ≤ N)
      have hpart :
          ∑ d ∈ Finset.Icc 21 N, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) =
          (∑ d ∈ S1, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2)) +
          (∑ d ∈ S2, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2)) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Icc 21 N) (fun d => 2 * d ≤ N) _).symm
      rw [hpart]
      have hS1 :
          ∑ d ∈ S1, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) ≤
            (3 / 80 : ℝ) * (N : ℝ) ^ 2 := by
        calc ∑ d ∈ S1, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2)
            ≤ ∑ d ∈ S1, (3 / 4 : ℝ) * (N : ℝ) ^ 2 * (1 / ((d : ℝ) * ((d : ℝ) - 1))) := by
              apply Finset.sum_le_sum
              intro d hd
              simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hd
              obtain ⟨⟨hd21, _⟩, h2d⟩ := hd
              have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
              have hk2 : 2 ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              have hk2r : (2 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hk2
              have hk_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
                rw [le_div_iff₀ hd_pos]
                exact_mod_cast Nat.div_mul_le_self N d
              have hstep1 : (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) ≤
                  (3 / 4 : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 := by nlinarith
              have hstep2 : ((N / d : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
                have := mul_self_le_mul_self (by positivity) hk_le
                simpa [sq, div_mul_div_comm] using this
              have hstep3 : (N : ℝ) ^ 2 / (d : ℝ) ^ 2 ≤
                  (N : ℝ) ^ 2 * (1 / ((d : ℝ) * ((d : ℝ) - 1))) := by
                have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
                  have : (21 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd21
                  linarith
                have hden : (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith
                have hinv : 1 / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) * ((d : ℝ) - 1)) :=
                  one_div_le_one_div_of_le (mul_pos hd_pos hd1) hden
                have := mul_le_mul_of_nonneg_left hinv (sq_nonneg (N : ℝ))
                simpa [div_eq_mul_inv] using this
              linarith
          _ ≤ ∑ d ∈ Finset.Icc 21 N,
                (3 / 4 : ℝ) * (N : ℝ) ^ 2 * (1 / ((d : ℝ) * ((d : ℝ) - 1))) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro d hd _
              have hd21 : 21 ≤ d := (Finset.mem_Icc.mp hd).1
              have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
                have : (21 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd21
                linarith
              positivity
          _ = (3 / 4 : ℝ) * (N : ℝ) ^ 2 *
                ∑ d ∈ Finset.Icc 21 N, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) := by
              rw [← Finset.mul_sum]
          _ ≤ (3 / 4 : ℝ) * (N : ℝ) ^ 2 * (1 / 20) := by
              apply mul_le_mul_of_nonneg_left (sum_inv_mul_pred_le N (by omega)) (by positivity)
          _ = (3 / 80 : ℝ) * (N : ℝ) ^ 2 := by ring
      have hS2 :
          ∑ d ∈ S2, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) ≤
            ((N : ℝ) + 1) / 2 := by
        have hS2_eq : ∑ d ∈ S2, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) =
            (S2.card : ℝ) := by
          have : ∀ d ∈ S2, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) = 1 := by
            intro d hd
            simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hd
            have hdiv1 : N / d = 1 := by
              have hge1 : 1 ≤ N / d := Nat.div_pos hd.1.2 (by omega)
              have hlt2 : N / d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
              omega
            rw [hdiv1]; norm_num
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hS2_eq]
        have hS2_sub : S2 ⊆ Finset.Icc (N / 2 + 1) N := by
          intro d hd
          simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hd
          simp only [Finset.mem_Icc]
          omega
        have hS2_card : S2.card ≤ N - N / 2 := by
          calc S2.card ≤ (Finset.Icc (N / 2 + 1) N).card := Finset.card_le_card hS2_sub
            _ = N + 1 - (N / 2 + 1) := Nat.card_Icc _ _
            _ = N - N / 2 := by omega
        have h2le : 2 * (N - N / 2) ≤ N + 1 := by omega
        have h2r : (2 : ℝ) * (S2.card : ℝ) ≤ (N : ℝ) + 1 := by
          have h1 : 2 * S2.card ≤ N + 1 := by omega
          exact_mod_cast h1
        linarith
      linarith
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith [hhead, htail, hN100]

/-- Lemma 6.1(2) (denominator lower bound):
for every `n ≥ 3` and all real `x ≥ 100`, `∑_{1 ≤ q ≤ x} #𝔏(n, q) ≥ x^n / (8^{n - 1} n!)`. -/
theorem lem_6_1_denom_lower_proved (n : ℕ) (hn : 3 ≤ n) (x : ℝ) (hx : 100 ≤ x) :
    (1 / ((8 : ℝ) ^ (n - 1) * (n.factorial : ℝ))) * x ^ n ≤
      ∑ q ∈ Finset.Icc 1 (Nat.floor x), (lensCount n q : ℝ) := by
  set N := Nat.floor x
  have hN100 : 100 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hx_le : x ≤ (N : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one x)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) := by positivity
  -- Step 1: lower bound each `lensCount n q` by `φ(q)^{n - 1} / (2^{n - 1} n!)` for all `q ≥ 1`.
  have hterm_ge : ∀ q ∈ Finset.Icc 1 N,
      ((Nat.totient q : ℝ) ^ (n - 1)) / ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) ≤
        (lensCount n q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    by_cases hq3 : 3 ≤ q
    · exact (lem_6_1_orbit_bounds_proved n q hn hq3).2.2.2.1
    · have hq12 : q = 1 ∨ q = 2 := by omega
      have hphi1 : Nat.totient q = 1 := by rcases hq12 with rfl | rfl <;> decide
      have hlc1 : 1 ≤ lensCount n q := by
        have : NeZero q := ⟨by omega⟩
        have hne : Nonempty (LensClass n q) :=
          ⟨Quotient.mk (isometricSetoid n q) (fun _ => 1)⟩
        exact Nat.card_pos
      have hlc1_r : (1 : ℝ) ≤ (lensCount n q : ℝ) := by exact_mod_cast hlc1
      have hden1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
        have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        nlinarith
      rw [hphi1, Nat.cast_one, one_pow]
      exact (div_le_one hden_pos).mpr hden1 |>.trans hlc1_r
  -- Step 2: Jensen's inequality on `t ↦ t^{n - 1}` over `Finset.Icc 1 N`.
  have hjensen :
      (N : ℝ) * ((∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ)) / (N : ℝ)) ^ (n - 1) ≤
        ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) ^ (n - 1) := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (n - 1)) := convexOn_pow (n - 1)
    have hsum_w : ∑ _q ∈ Finset.Icc 1 N, (1 / (N : ℝ)) = 1 := by
      rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    have hmap := hconv.map_sum_le
      (t := Finset.Icc 1 N)
      (w := fun _ => (1 / (N : ℝ)))
      (p := fun q => (Nat.totient q : ℝ))
      (fun _ _ => by positivity)
      hsum_w
      (fun q _ => Set.mem_Ici.mpr (by positivity))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hmap
    have hmul := mul_le_mul_of_nonneg_left hmap (le_of_lt hN_pos)
    have hlhs : (1 / (N : ℝ)) * ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) =
        (∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ)) / (N : ℝ) := by ring
    have hrhs : (N : ℝ) * ((1 / (N : ℝ)) * ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) ^ (n - 1)) =
        ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) ^ (n - 1) := by
      field_simp [hN_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  -- Step 3: combine `sum_totient_lower` and `hjensen`.
  have hS := sum_totient_lower N hN100
  have havg : (1008 / 1000 : ℝ) * (((N : ℝ) + 1) / 4) ≤
      (∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ)) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    linarith
  have hpow_ge :
      ((1008 / 1000 : ℝ) * (((N : ℝ) + 1) / 4)) ^ (n - 1) ≤
        ((∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ)) / (N : ℝ)) ^ (n - 1) :=
    pow_le_pow_left₀ (by positivity) havg (n - 1)
  have h1008 : ((N : ℝ) + 1) / (N : ℝ) ≤ (1008 / 1000 : ℝ) ^ (n - 1) := by
    have hsq : (101 / 100 : ℝ) ≤ (1008 / 1000 : ℝ) ^ 2 := by norm_num
    have hpow2 : (1008 / 1000 : ℝ) ^ 2 ≤ (1008 / 1000 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hfrac : ((N : ℝ) + 1) / (N : ℝ) ≤ 101 / 100 := by
      rw [div_le_iff₀ hN_pos]
      have hN100r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      linarith
    linarith
  have hxn : x ^ n / (4 : ℝ) ^ (n - 1) ≤
      ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) ^ (n - 1) := by
    have hN_mul : (N : ℝ) + 1 ≤ (N : ℝ) * (1008 / 1000 : ℝ) ^ (n - 1) := by
      have := mul_le_mul_of_nonneg_left h1008 (le_of_lt hN_pos)
      rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
    calc x ^ n / (4 : ℝ) ^ (n - 1)
        ≤ ((N : ℝ) + 1) ^ n / (4 : ℝ) ^ (n - 1) := by
          apply div_le_div_of_nonneg_right
          · exact pow_le_pow_left₀ (by linarith) hx_le n
          · positivity
      _ = ((N : ℝ) + 1) * (((N : ℝ) + 1) / 4) ^ (n - 1) := by
          have hpow : ((N : ℝ) + 1) ^ n = ((N : ℝ) + 1) ^ (n - 1) * ((N : ℝ) + 1) := by
            have hsub1 : n = (n - 1) + 1 := by omega
            conv_lhs => rw [hsub1, pow_succ]
          rw [hpow, div_pow]
          ring
      _ ≤ ((N : ℝ) * (1008 / 1000 : ℝ) ^ (n - 1)) * (((N : ℝ) + 1) / 4) ^ (n - 1) := by
          apply mul_le_mul_of_nonneg_right hN_mul (by positivity)
      _ = (N : ℝ) * ((1008 / 1000 : ℝ) * (((N : ℝ) + 1) / 4)) ^ (n - 1) := by
          rw [mul_pow]; ring
      _ ≤ (N : ℝ) * ((∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ)) / (N : ℝ)) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hN_pos)
      _ ≤ ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) ^ (n - 1) := hjensen
  calc (1 / ((8 : ℝ) ^ (n - 1) * (n.factorial : ℝ))) * x ^ n
      = (x ^ n / (4 : ℝ) ^ (n - 1)) / ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) := by
        have h8 : (8 : ℝ) ^ (n - 1) = (4 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1) := by
          rw [← mul_pow]; norm_num
        rw [h8]
        field_simp [hden_pos.ne']
    _ ≤ (∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) ^ (n - 1)) /
          ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) :=
        div_le_div_of_nonneg_right hxn (le_of_lt hden_pos)
    _ = ∑ q ∈ Finset.Icc 1 N,
          ((Nat.totient q : ℝ) ^ (n - 1)) / ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 N, (lensCount n q : ℝ) := Finset.sum_le_sum hterm_ge

end LauretLinowitz.Proofs
