module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Genericity Conditions `(G1)`--`(G3c)` and Band-Ladder Parameters

Definitions matching Sections 4--6 of the paper:
- `IndexTriple n`: ordered triples `(i, j, σ)` with `i ≠ j` and `σ ∈ {+1, -1}` (`|R| = 2n(n-1)`).
- `ratioGcd`, `pairGcd`, `crtMultiplier`: gcd invariants and sign-equivariant CRT spike-multiplier.
- `bandCount`, `gcdBound`, `fejerParam`, `bandLen`, `spikeBound`, `mobiusSplit`: parameters
  `B, D, M, L_r, U, E`.
- `CondG1`, `CondG2`, `CondG3a`, `CondG3b`, `CondG3c`, `GenericSet`: the five genericity
  conditions defining `𝒢_n(q; α, κ) ⊆ Ω(n, q)`.
-/

namespace LauretLinowitz

/-- Ordered triple `(i, j, σ) ∈ R` with `i ≠ j` and sign `σ` (`true = +1`, `false = -1`). -/
structure IndexTriple (n : ℕ) where
  i : Fin n
  j : Fin n
  hij : i ≠ j
  σ : Bool
deriving DecidableEq

/-- `d(r, σ) := gcd(r - σ, q)` for `r ∈ (ℤ / qℤ)ˣ` and `σ ∈ {±1}`. -/
def ratioGcd (q : ℕ) (r : (ZMod q)ˣ) (σ : Bool) : ℕ :=
  Nat.gcd (((r : ZMod q) - signZMod σ).val) q

/-- `d_{ij}^σ := gcd(s_i s_j⁻¹ - σ, q)` for `s ∈ Ω(n, q)` and `(i, j, σ) ∈ R`. -/
def pairGcd {n : ℕ} (q : ℕ) (s : Omega n q) (t : IndexTriple n) : ℕ :=
  ratioGcd q (s t.i * (s t.j)⁻¹) t.σ

/-- Positive-sign spike multiplier `m(r, +1) ∈ (ℤ / qℤ)ˣ` satisfying `m(r, +1)(r - 1) = d(r, +1)`
whenever such a unit exists (which Lemma 4.1 proves for all `q ≥ 3`). -/
noncomputable def crtMultiplierPos (q : ℕ) (r : (ZMod q)ˣ) : (ZMod q)ˣ :=
  open Classical in
  if h : ∃ m : (ZMod q)ˣ, (m : ZMod q) * ((r : ZMod q) - 1) = (ratioGcd q r true : ZMod q) then
    Classical.choose h
  else
    1

/-- Sign-equivariant CRT spike-multiplier `m(r, σ) ∈ (ℤ / qℤ)ˣ` with `m(-r, -σ) = -m(r, σ)`. -/
noncomputable def crtMultiplier (q : ℕ) (r : (ZMod q)ˣ) (σ : Bool) : (ZMod q)ˣ :=
  if σ then crtMultiplierPos q r else -(crtMultiplierPos q (-r))

/-- Number of dyadic prime bands `B := 2n(n - 1) + 1`. -/
def bandCount (n : ℕ) : ℕ :=
  2 * n * (n - 1) + 1

/-- Pairwise gcd bound `D := q^α`. -/
noncomputable def gcdBound (q : ℕ) (α : ℝ) : ℝ :=
  (q : ℝ) ^ α

/-- Fejér parameter `M := ⌈200 π² n² log q⌉`. -/
noncomputable def fejerParam (n q : ℕ) : ℕ :=
  Nat.ceil (200 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.log (q : ℝ))

/-- Band length `L_r := ⌊q^{1 - α - κ} / (10 M)^r⌋`. -/
noncomputable def bandLen (n q : ℕ) (α κ : ℝ) (r : ℕ) : ℕ :=
  Nat.floor ((q : ℝ) ^ (1 - α - κ) / ((10 * (fejerParam n q : ℝ)) ^ r))

/-- Spike-matching upper bound `U := M q^{α + 2κ}`. -/
noncomputable def spikeBound (n q : ℕ) (α κ : ℝ) : ℝ :=
  (fejerParam n q : ℝ) * (q : ℝ) ^ (α + 2 * κ)

/-- Möbius split scale `E := q^{κ / 2}`. -/
noncomputable def mobiusSplit (q : ℕ) (κ : ℝ) : ℝ :=
  (q : ℝ) ^ (κ / 2)

/-- Angle `m_{i_0 j_0}^{σ_0} (s_i s_j⁻¹ - σ) / q` in `ℝ` (whose reduction mod 1 is in `Γ_s`). -/
noncomputable def angleOf {n : ℕ} (q : ℕ) (s : Omega n q) (t₀ t : IndexTriple n) : ℝ :=
  let m₀ := crtMultiplier q (s t₀.i * (s t₀.j)⁻¹) t₀.σ
  ((((m₀ : ZMod q) * (((s t.i * (s t.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t.σ)).val : ℕ) : ℝ) / (q : ℝ)

/-- Condition `(G1)`: small pairwise gcds `d_{ij}^σ ≤ D = q^α` for all `(i, j, σ) ∈ R`. -/
def CondG1 {n : ℕ} (q : ℕ) (α : ℝ) (s : Omega n q) : Prop :=
  ∀ t : IndexTriple n, (pairGcd q s t : ℝ) ≤ gcdBound q α

/-- Condition `(G2)`: non-spiking Fejér non-resonance `‖h γ‖_𝕋 ≥ M / L_{B - 1}` for all
`γ ∈ Γ_s(i₀, j₀, σ₀)` and `1 ≤ h < M`. -/
def CondG2 {n : ℕ} (q : ℕ) (α κ : ℝ) (s : Omega n q) : Prop :=
  ∀ t₀ t : IndexTriple n, t ≠ t₀ →
    ∀ h : ℕ, 1 ≤ h → h < fejerParam n q →
      (fejerParam n q : ℝ) / (bandLen n q α κ (bandCount n - 1) : ℝ) ≤
        distToInt ((h : ℝ) * angleOf q s t₀ t)

/-- Condition `(G3a)`: divisor-factored small ratio non-degeneracy. -/
def CondG3a {n : ℕ} (q : ℕ) (α κ : ℝ) (s : Omega n q) : Prop :=
  ∀ t₁ t₂ : IndexTriple n, t₁ ≠ t₂ →
    ∀ d₁ d₂ : ℕ, d₁ ∣ q → d₂ ∣ q → 1 ≤ d₁ → 1 ≤ d₂ →
      (d₁ : ℝ) ≤ gcdBound q α → (d₂ : ℝ) ≤ gcdBound q α →
      ∀ u₁ u₂ : ℤ, 1 ≤ |u₁| → 1 ≤ |u₂| →
        (|u₁| : ℝ) ≤ spikeBound n q α κ → (|u₂| : ℝ) ≤ spikeBound n q α κ →
        ∀ C₃ : ℤ, (C₃ = 0 ∨ C₃ = 2 * (d₁ : ℤ) * (d₂ : ℤ) ∨ C₃ = -(2 * (d₁ : ℤ) * (d₂ : ℤ))) →
          ¬ (t₂.i = t₁.i ∧ t₂.j = t₁.j ∧ t₂.σ = !t₁.σ ∧
             (d₂ : ℤ) * u₁ = (d₁ : ℤ) * u₂ ∧ C₃ = -2 * signInt t₁.σ * (d₂ : ℤ) * u₁) →
          ((d₂ : ZMod q) * (u₁ : ZMod q) * (((s t₁.i * (s t₁.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₁.σ) -
           (d₁ : ZMod q) * (u₂ : ZMod q) * (((s t₂.i * (s t₂.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₂.σ)) ≠
            (C₃ : ZMod q)

/-- Condition `(G3b)`: 3-term monomial non-degeneracy. -/
def CondG3b {n : ℕ} (q : ℕ) (s : Omega n q) : Prop :=
  ∀ i₁ i₂ i₃ j₁ j₂ j₃ : Fin n,
    ({i₁, i₂, i₃} : Multiset (Fin n)) ≠ ({j₁, j₂, j₃} : Multiset (Fin n)) →
    s i₁ * s i₂ * s i₃ ≠ s j₁ * s j₂ * s j₃ ∧
    s i₁ * s i₂ * s i₃ ≠ -(s j₁ * s j₂ * s j₃)

/-- Four exponential choices in expanding `cos(2π k θ₀) - cos(2π k α)`. -/
inductive FactorChoice where
  | posTheta
  | negTheta
  | posAlpha
  | negAlpha
deriving DecidableEq

/-- Formal term index `τ ∈ ℱ` in the exponential expansion of `H(k)` (`|ℱ| = 2 · 4^{n - 2}`). -/
abbrev CofactorTerm (n : ℕ) : Type :=
  Bool × ({i : Fin n // 2 ≤ i.val} → FactorChoice)

/-- Distinguished term `τ_* ∈ ℱ` in the first product with `ω_* = ∑_{i=3}^n α_{i, 1}`. -/
def distinguishedTerm (n : ℕ) : CofactorTerm n :=
  (true, fun _ => FactorChoice.posAlpha)

/-- Index `0 : Fin n` from `3 ≤ n` (pure kernel proof term). -/
def finZeroOfThreeLe {n : ℕ} (hn : 3 ≤ n) : Fin n :=
  ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 2) hn⟩

/-- Index `1 : Fin n` from `3 ≤ n` (pure kernel proof term). -/
def finOneOfThreeLe {n : ℕ} (hn : 3 ≤ n) : Fin n :=
  ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_pos 1)) hn⟩

/-- Formal frequency `ω_τ` of a term `τ ∈ ℱ` in `H(k)` for `n ≥ 3`. -/
noncomputable def cofactorFreq {n : ℕ} (q : ℕ) (s : Omega n q) (hn : 3 ≤ n)
    (τ : CofactorTerm n) : ℝ :=
  let i₀ := finZeroOfThreeLe hn
  let i₁ := finOneOfThreeLe hn
  let m₀ := crtMultiplier q (s i₁ * (s i₀)⁻¹) true
  let θ₀ : ℝ := (((m₀ : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
  ∑ i : {i : Fin n // 2 ≤ i.val},
    let αi : ℝ :=
      if τ.1 then
        ((((m₀ * s i.1 * (s i₀)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
      else
        ((((m₀ * s i₁ * (s i.1)⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)
    match τ.2 i with
    | FactorChoice.posTheta => θ₀
    | FactorChoice.negTheta => -θ₀
    | FactorChoice.posAlpha => αi
    | FactorChoice.negAlpha => -αi

/-- Distinguished frequency `ω_* := ω_{τ_*} = ∑_{i=3}^n α_{i, 1}`. -/
noncomputable def cofactorFreqStar {n : ℕ} (q : ℕ) (s : Omega n q) (hn : 3 ≤ n) : ℝ :=
  cofactorFreq q s hn (distinguishedTerm n)

/-- Condition `(G3c)`: inversion cofactor separation at `(2, 1, +1)`. -/
def CondG3c {n : ℕ} (q : ℕ) (κ : ℝ) (hn : 3 ≤ n) (s : Omega n q) : Prop :=
  ∀ τ : CofactorTerm n, τ ≠ distinguishedTerm n →
    ∀ e : ℕ, e ∣ q → 1 ≤ e → (e : ℝ) ≤ mobiusSplit q κ →
      (q : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        distToInt ((e : ℝ) * (cofactorFreq q s hn τ - cofactorFreqStar q s hn))

/-- Generic tuple set `𝒢_n(q; α, κ) ⊆ Ω(n, q)` of off-diagonal tuples satisfying `(G1)`--`(G3c)`. -/
def GenericSet (n q : ℕ) (α κ : ℝ) (hn : 3 ≤ n) : Set (Omega n q) :=
  {s : Omega n q |
    OffDiagonal s ∧
    CondG1 q α s ∧
    CondG2 q α κ s ∧
    CondG3a q α κ s ∧
    CondG3b q s ∧
    CondG3c q κ hn s}

/-- Signed coordinate ratio set `ℛ(s) := {±s_i s_j⁻¹ : i ≠ j} ⊆ (ℤ / qℤ)ˣ`. -/
def SignedRatioSet {n q : ℕ} (s : Omega n q) : Set (ZMod q)ˣ :=
  {r : (ZMod q)ˣ | ∃ t : IndexTriple n, r = signUnit t.σ * s t.i * (s t.j)⁻¹}

/-- Prime band `𝒫(L; q) := {p prime : L / 2 < p ≤ L, ¬ p ∣ q}`. -/
def primeBand (L q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter fun p => Nat.Prime p ∧ L < 2 * p ∧ ¬ p ∣ q

end LauretLinowitz
