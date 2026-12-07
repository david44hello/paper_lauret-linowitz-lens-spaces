module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import LauretLinowitz.Defs.LensSpace
public import LauretLinowitz.Defs.Genericity
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Real.Sqrt
import LauretLinowitz.Proofs.Residues
import LauretLinowitz.Proofs.SmallTotientBase
import LauretLinowitz.Proofs.SmallTotient24
import LauretLinowitz.Proofs.SmallTotient1530
import LauretLinowitz.Proofs.CRTLift
import LauretLinowitz.Proofs.FejerAndPrimes
import LauretLinowitz.Proofs.BandLadder
import LauretLinowitz.Proofs.InverseKill
import LauretLinowitz.Proofs.Reconstruction
import LauretLinowitz.Proofs.OrbitDenom
import LauretLinowitz.Proofs.Mod16Quadratic
import LauretLinowitz.Proofs.BadDensity
import LauretLinowitz.Proofs.MainDensity
import LauretLinowitz.Proofs.Assembly

@[expose] public section

/-!
# Frozen Statements of All Claims in the Paper

Canonical statement file. Every numbered theorem, lemma, remark,
named proof step, and substantive in-text mathematical claim of the paper is
stated cleanly against `LauretLinowitz.Defs`. All main theorems (Theorem 1.1
for `n ≥ 3`, Theorem 1.2 for `φ(q) ≤ 8`, and all results in Sections 2--6) are
stated unconditionally from Lean's three standard foundations alone; only the
parenthetical `n = 2` combination in Theorem 1.1 (`thm_1_1_all_dim_given_dim3`)
takes 3-dimensional spectral uniqueness as an explicit named `Prop` hypothesis.
-/

namespace LauretLinowitz.Paper

open LauretLinowitz
open Filter

/-! ### Section 1: Main Theorems (Theorems 1.1 and 1.2) -/

/-- Theorem 1.1 (power-saving bound): for every `n ≥ 3` and every `δ > 0`,
there exists `C > 0` such that `1 - U_n(x) ≤ C x^{-1/6 + δ}` for all `x ≥ 2`. -/
theorem thm_1_1_power_saving (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      1 - cumulativeUniqueness n x ≤ C * x ^ (-(1 / 6 : ℝ) + δ) :=
  Proofs.thm_1_1_power_saving_proved n hn δ hδ

/-- Theorem 1.1 (explicit `x^{-1/7}` bound): for every `n ≥ 3`, there exists `C > 0`
such that `1 - U_n(x) ≤ C x^{-1/7}` for all `x ≥ 2`. -/
theorem thm_1_1_one_seventh (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      1 - cumulativeUniqueness n x ≤ C * x ^ (-(1 / 7 : ℝ)) :=
  Proofs.thm_1_1_one_seventh_proved n hn

/-- Theorem 1.1 (Lauret--Linowitz Conjecture 8.6 for `n ≥ 3`):
`lim_{x → ∞} U_n(x) = 1` for every integer `n ≥ 3`. -/
theorem thm_1_1_tendsto_one (n : ℕ) (hn : 3 ≤ n) :
    Tendsto (cumulativeUniqueness n) atTop (nhds 1) :=
  Proofs.thm_1_1_tendsto_one_proved n hn

/-- Theorem 1.1 (dimension 1 case `n = 1`): `U_1(x) = 1` for all `x ≥ 1`. -/
theorem thm_1_1_dim1 :
    ∀ x : ℝ, 1 ≤ x → cumulativeUniqueness 1 x = 1 :=
  Proofs.thm_1_1_dim1_proved

/-- Theorem 1.1 (parenthetical all-dimension conclusion `n ≥ 1`):
combining `n = 1`, `n ≥ 3`, and 3-dimensional spectral uniqueness (`n = 2`)
gives `lim_{x → ∞} U_n(x) = 1` for every `n ≥ 1`. -/
theorem thm_1_1_all_dim_given_dim3
    (h_dim3 : ∀ q : ℕ, 1 ≤ q → ∀ s t : Omega 2 q, Isospectral s t → Isometric s t)
    (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (cumulativeUniqueness n) atTop (nhds 1) :=
  Proofs.thm_1_1_all_dim_given_dim3_proved h_dim3 n hn

/-- Theorem 1.2 (sharp all-dimension rigidity classification for `φ(q) ≤ 8`):
among all positive integers `q` with `φ(q) ≤ 8`, every lens space of order `q`
is spectrally unique in every odd dimension `2n - 1` (`n ≥ 1`) if and only if
`q ∈ {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 24, 30}`. -/
theorem thm_1_2_classification (q : ℕ) (hq : 1 ≤ q) (hphi : Nat.totient q ≤ 8) :
    (∀ n : ℕ, 1 ≤ n → ∀ L : LensClass n q, IsSpectrallyUniqueClass L) ↔
      q ∈ rigidTotientLeEightSet :=
  Proofs.thm_1_2_classification_proved q hq hphi

/-- Theorem 1.2 (sharpness at `q = 16`, `n = 5`):
`L(16; 1, 1, 3, 3, 5)` and `L(16; 1, 1, 3, 3, 7)` are isospectral and non-isometric. -/
theorem thm_1_2_sharp_q16 :
    Isospectral sharpS16 sharpT16 ∧ ¬ Isometric sharpS16 sharpT16 :=
  Proofs.thm_1_2_sharp_q16_proved

/-- Theorem 1.2 (sharpness at `q = 20`, `n = 5`):
`L(20; 1, 1, 3, 3, 7)` and `L(20; 1, 1, 3, 3, 9)` are isospectral and non-isometric. -/
theorem thm_1_2_sharp_q20 :
    Isospectral sharpS20 sharpT20 ∧ ¬ Isometric sharpS20 sharpT20 :=
  Proofs.thm_1_2_sharp_q20_proved

/-! ### Section 2: Generating Function, Pole Orders, and Simple-Pole Residues -/

/-- Lemma 2.1(1) (pole order and strictly positive leading Laurent coefficient at `z = ξ_q`):
for `n ≥ 1`, `q ≥ 3`, and `s ∈ Ω(n, q)`, `(z - ξ_q)^{M(s)} F_{L(q; s)}(z)` tends to a nonzero
explicit limit proportional to `C(s) > 0` as `z → ξ_q`. -/
theorem lem_2_1_pole_order (n q : ℕ) [NeZero q] (hn : 1 ≤ n) (hq : 3 ≤ q) (s : Omega n q) :
    Tendsto (fun z : ℂ => (z - xi q 1) ^ (maxMult s) * spectralGenFun q s z)
      (nhdsWithin (xi q 1) {xi q 1}ᶜ) (nhds (leadingLaurentComplex q s)) ∧
    leadingLaurentComplex q s ≠ 0 ∧
    0 < leadingLaurentCoeff q s :=
  Proofs.lem_2_1_pole_order_proved n q hn hq s

/-- Lemma 2.1(1) (spectral invariance of `M(s)`, `C(s)`, and off-diagonal property):
isospectral tuples at `q ≥ 3` share maximal multiplicity `M`, leading Laurent coefficient `C`,
and the off-diagonal property. -/
theorem lem_2_1_invariants (n q : ℕ) [NeZero q] (hn : 1 ≤ n) (hq : 3 ≤ q)
    (s t : Omega n q) (hiso : Isospectral s t) :
    maxMult s = maxMult t ∧
    leadingLaurentCoeff q s = leadingLaurentCoeff q t ∧
    (OffDiagonal s → OffDiagonal t) :=
  Proofs.lem_2_1_invariants_proved n q hn hq s t hiso

/-- Lemma 2.1(2) (simple-pole residue at `z = ξ_q^m` for off-diagonal tuples):
when `s` is off-diagonal and `q ≥ 3`, `(z - ξ_q^m) F_{L(q; s)}(z)` tends to
`- (q · 2^{n - 2} · ξ_q^{(n - 2)m})⁻¹ · Φ_s(m)` as `z → ξ_q^m`. -/
theorem lem_2_1_simple_pole_residue (n q : ℕ) (hn : 1 ≤ n) (hq : 3 ≤ q)
    (s : Omega n q) (hoff : OffDiagonal s) (m : (ZMod q)ˣ) :
    Tendsto (fun z : ℂ => (z - xi q (((m : ZMod q).val : ℕ) : ℤ)) * spectralGenFun q s z)
      (nhdsWithin (xi q (((m : ZMod q).val : ℕ) : ℤ))
        {xi q (((m : ZMod q).val : ℕ) : ℤ)}ᶜ)
      (nhds (-(1 / ((q : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 2) *
        xi q (((n : ℤ) - 2) * (((m : ZMod q).val : ℕ) : ℤ)))) * (Phi q s m : ℂ))) :=
  Proofs.lem_2_1_simple_pole_residue_proved n q hn hq s hoff m

/-- Lemma 2.1(2) (consequence): isospectral off-diagonal tuples satisfy `Φ_s(m) = Φ_t(m)`
for every `m ∈ (ℤ / qℤ)ˣ`. -/
theorem lem_2_1_phi_eq (n q : ℕ) (hn : 1 ≤ n) (hq : 3 ≤ q)
    (s t : Omega n q) (hoff : OffDiagonal s) (hiso : Isospectral s t) (m : (ZMod q)ˣ) :
    Phi q s m = Phi q t m :=
  Proofs.lem_2_1_phi_eq_proved n q hn hq s t hoff hiso m

/-- Section 2 modulus identity and elementary sine bounds:
`2 ‖x‖_𝕋 ≤ |sin(π x)| ≤ π ‖x‖_𝕋` for all `x ∈ ℝ`, and exact sine-product formula
for `|T_{t, b}(k m)|`. -/
theorem eq_2_6_modulus_identity (n q : ℕ) (hn : 1 ≤ n) (hq : 3 ≤ q)
    (t : Omega n q) (b : Fin n) (m : (ZMod q)ˣ) (k : (ZMod q)ˣ) :
    (∀ x : ℝ, 2 * distToInt x ≤ |Real.sin (Real.pi * x)| ∧
      |Real.sin (Real.pi * x)| ≤ Real.pi * distToInt x) ∧
    |Phi_term q t b (k * m)| =
      ((2 : ℝ) ^ (n - 1))⁻¹ *
        ∏ a ∈ Finset.univ.erase b,
          (|Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
            ((((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) - 1)).val : ℝ) / (q : ℝ))))| *
           |Real.sin (Real.pi * (((k : ZMod q).val : ℝ) *
            ((((m : ZMod q) * (((t a * (t b)⁻¹ : (ZMod q)ˣ) : ZMod q) + 1)).val : ℝ) / (q : ℝ))))|)⁻¹ :=
  Proofs.eq_2_6_modulus_identity_proved n q hn hq t b m k

/-! ### Section 3: Sharp All-Dimension Classification for `φ(q) ≤ 8` -/

/-- Section 3 totient enumeration: there are exactly 18 positive integers with `φ(q) ≤ 8`. -/
theorem sec_3_totient_le_8_enum :
    totientLeEightSet.card = 18 ∧
    ∀ q : ℕ, 1 ≤ q → (Nat.totient q ≤ 8 ↔ q ∈ totientLeEightSet) :=
  Proofs.sec_3_totient_le_8_enum_proved

/-- Section 3.1: unified all-dimension spectral uniqueness for all 13 orders with `φ(q) ≤ 6`. -/
theorem sec_3_1_totient_le_6 (q : ℕ) (hq : q ∈ totientLeSixSet) (n : ℕ) (hn : 1 ≤ n)
    (s t : Omega n q) (hiso : Isospectral s t) : Isometric s t :=
  Proofs.sec_3_1_totient_le_6_proved q hq n hn s t hiso

/-- Section 3.2: all-dimension spectral uniqueness for the new `φ(q) = 8` orders `q ∈ {15, 30}`. -/
theorem sec_3_2_q15_q30 (q : ℕ) (hq : q = 15 ∨ q = 30) (n : ℕ) (hn : 1 ≤ n)
    (s t : Omega n q) (hiso : Isospectral s t) : Isometric s t :=
  Proofs.sec_3_2_q15_q30_proved q hq n hn s t hiso

/-- Section 3.3: all-dimension spectral uniqueness for the new `φ(q) = 8` order `q = 24`. -/
theorem sec_3_3_q24 (n : ℕ) (hn : 1 ≤ n)
    (s t : Omega n 24) (hiso : Isospectral s t) : Isometric s t :=
  Proofs.sec_3_3_q24_proved n hn s t hiso

/-! ### Section 4: Pigeonhole Prime Band-Ladder and Elimination of Coordinate Inversion -/

/-- Lemma 4.1 (sign-equivariant CRT spike-multiplier lift):
for `q ≥ 3`, `r ∈ (ℤ / qℤ)ˣ`, `σ ∈ {±1}` with `r ≠ σ`, the explicit unit `m(r, σ)` satisfies
`m(r, σ)(r - σ) = d(r, σ)` in `ZMod q` and `m(-r, -σ) = -m(r, σ)`. -/
theorem lem_4_1_crt_lift (q : ℕ) (hq : 3 ≤ q) (r : (ZMod q)ˣ) (σ : Bool)
    (hr : (r : ZMod q) ≠ signZMod σ) :
    (crtMultiplier q r σ : ZMod q) * ((r : ZMod q) - signZMod σ) = (ratioGcd q r σ : ZMod q) ∧
    crtMultiplier q (-r) (!σ) = -(crtMultiplier q r σ) :=
  Proofs.lem_4_1_crt_lift_proved q hq r σ hr

/-- Lemma 4.2 (Fejér non-resonance bound, general form):
for every integer `M ≥ 2`, real `L ≥ 1`, and `β ∈ ℝ`. -/
theorem lem_4_2_fejer_general (M : ℕ) (hM : 2 ≤ M) (L : ℝ) (hL : 1 ≤ L) (β : ℝ) :
    (((Finset.Icc 1 (Nat.floor L)).filter fun k : ℕ =>
      distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ) ≤
    Real.pi ^ 2 * L / (4 * (M : ℝ)) +
    (Real.pi ^ 2 / (2 * (M : ℝ))) *
      ∑ h ∈ Finset.Icc 1 (M - 1),
        if distToInt ((h : ℝ) * β) = 0 then L
        else min L (1 / (2 * distToInt ((h : ℝ) * β))) :=
  Proofs.lem_4_2_fejer_general_proved M hM L hL β

/-- Lemma 4.2 (Fejér non-resonance bound, clean form):
if `‖h β‖_𝕋 ≥ M / L` for all `1 ≤ h ≤ M - 1`, then the resonant count is strictly `< π² L / (2 M)`. -/
theorem lem_4_2_fejer_clean (M : ℕ) (hM : 2 ≤ M) (L : ℝ) (hL : 1 ≤ L) (β : ℝ)
    (hsep : ∀ h : ℕ, 1 ≤ h → h ≤ M - 1 → (M : ℝ) / L ≤ distToInt ((h : ℝ) * β)) :
    (((Finset.Icc 1 (Nat.floor L)).filter fun k : ℕ =>
      distToInt ((k : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ) <
    Real.pi ^ 2 * L / (2 * (M : ℝ)) :=
  Proofs.lem_4_2_fejer_clean_proved M hM L hL β hsep

/-- Theorem 4.3 named Claim: every non-tiny angle `β` (`|β| ≥ M / L_{B - 1}`) has at most
one bad dyadic prime band index `r ∈ {0, ..., B - 1}`. -/
theorem thm_4_3_bad_band_claim (B M q : ℕ) (L : ℕ → ℕ) (β : ℝ)
    (hB : 1 ≤ B) (hM : 2 ≤ M)
    (hLpos : ∀ r : ℕ, r < B → 1 ≤ L r)
    (hLstep : ∀ r : ℕ, r + 1 < B → (9 : ℝ) * (M : ℝ) * (L (r + 1) : ℝ) ≤ (L r : ℝ))
    (hLhalf : (M : ℝ) < (L (B - 1) : ℝ) / 2)
    (hβ : (M : ℝ) / (L (B - 1) : ℝ) ≤ distToInt β)
    (r₁ r₂ : ℕ) (hr₁ : r₁ < B) (hr₂ : r₂ < B) (hlt : r₁ < r₂)
    (hbad₁ : Real.pi ^ 2 * (L r₁ : ℝ) / (2 * (M : ℝ)) <
      (((primeBand (L r₁) q).filter fun p : ℕ =>
        distToInt ((p : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ)) :
    ¬ (Real.pi ^ 2 * (L r₂ : ℝ) / (2 * (M : ℝ)) <
      (((primeBand (L r₂) q).filter fun p : ℕ =>
        distToInt ((p : ℝ) * β) ≤ 1 / (2 * (M : ℝ))).card : ℝ)) :=
  Proofs.thm_4_3_bad_band_claim_proved B M q L β hB hM hLpos hLstep hLhalf hβ r₁ r₂ hr₁ hr₂ hlt hbad₁

/-- Theorem 4.3 (pigeonhole prime band-ladder spike-matching theorem):
for every `n ≥ 3` and `κ > 0`, there exists a threshold `q₀ = q₀(n, κ)` uniform in `α > 0`
with `α + 2κ < 1/5` such that for all `q ≥ q₀`, `s ∈ 𝒢_n(q)`, and off-diagonal `t` isospectral
to `s`, every triple `(i₀, j₀, σ₀) ∈ R` matches some `(a, b, ε) ∈ R` with a small nonzero
integer `1 ≤ |u| < U`. -/
theorem thm_4_3_band_ladder (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₀ ≤ q →
      ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
      ∀ t : Omega n q, OffDiagonal t → Isospectral s t →
      ∀ t₀ : IndexTriple n, ∃ t' : IndexTriple n, ∃ u : ℤ,
        1 ≤ |u| ∧ (|u| : ℝ) < spikeBound n q α κ ∧
        (crtMultiplier q (s t₀.i * (s t₀.j)⁻¹) t₀.σ : ZMod q) *
          (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ) = (u : ZMod q) ∧
        (pairGcd q s t₀ : ZMod q) *
          (((t t'.i * (t t'.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t'.σ) =
          (u : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ) :=
  Proofs.thm_4_3_band_ladder_proved n hn κ hκ

/-- Theorem 4.4 (cofactor elimination of the coordinatewise inverse):
for every `n ≥ 3` and `κ > 0`, there exists `q₁ = q₁(n, κ)` uniform in `α > 0` with
`α + 2κ < 1/5` such that for all `q ≥ q₁` and `s ∈ 𝒢_n(q)`, `L(q; s)` and `L(q; s⁻¹)`
are not isospectral. -/
theorem thm_4_4_inverse_kill (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q₁ : ℕ, 3 ≤ q₁ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ q : ℕ, q₁ ≤ q →
      ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
        ¬ Isospectral s (fun j => (s j)⁻¹) :=
  Proofs.thm_4_4_inverse_kill_proved n hn κ hκ

/-! ### Section 5: Algebraic Reconstruction over Arbitrary Composite Moduli -/

/-- Theorem 5.1, Step 1: under `(G3a)` and `6 D U < q`, any spike-matching map `ψ : R → R`
is injective (hence bijective). -/
theorem thm_5_1_step1_bijection (n q : ℕ) (α κ : ℝ) (hn : 3 ≤ n) (hq : 3 ≤ q)
    (hsmall : 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ))
    (s t : Omega n q) (hs : s ∈ GenericSet n q α κ hn)
    (ψ : IndexTriple n → IndexTriple n) (u : IndexTriple n → ℤ)
    (hu : ∀ t₀ : IndexTriple n, 1 ≤ |u t₀| ∧ (|u t₀| : ℝ) < spikeBound n q α κ)
    (hgcd : ∀ t₀ : IndexTriple n,
      (pairGcd q s t₀ : ZMod q) *
        (((t (ψ t₀).i * (t (ψ t₀).j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod (ψ t₀).σ) =
        (u t₀ : ZMod q) * (((s t₀.i * (s t₀.j)⁻¹ : (ZMod q)ˣ) : ZMod q) - signZMod t₀.σ)) :
    Function.Bijective ψ :=
  Proofs.thm_5_1_step1_bijection_proved n q α κ hn hq hsmall s t hs ψ u hu hgcd

/-- Theorem 5.1, Step 2: under `(G3a)` and `6 D U < q`, a spike-matching map forces
exact full-modulus signed ratio equality `ℛ(t) = ℛ(s)`. -/
theorem thm_5_1_step2_ratio_eq (n q : ℕ) (α κ : ℝ) (hn : 3 ≤ n) (hq : 3 ≤ q)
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
    SignedRatioSet t = SignedRatioSet s :=
  Proofs.thm_5_1_step2_ratio_eq_proved n q α κ hn hq hsmall s t hs ψ u hu hunit hgcd

/-- Theorem 5.1, Step 3: under `(G3b)` and off-diagonal `t`, `ℛ(t) = ℛ(s)` implies
`t ~ s` or `t ~ s⁻¹`. -/
theorem thm_5_1_step3_classif (n q : ℕ) (hn : 3 ≤ n)
    (s t : Omega n q) (hG3b : CondG3b q s) (ht : OffDiagonal t)
    (hR : SignedRatioSet t = SignedRatioSet s) :
    Isometric t s ∨ Isometric t (fun j => (s j)⁻¹) :=
  Proofs.thm_5_1_step3_classif_proved n q hn s t hG3b ht hR

/-- Theorem 5.1 (spectral uniqueness on `𝒢_n(q)`):
for every `n ≥ 3` and `κ > 0`, there exists `q₂ = q₂(n, κ)` uniform in `α > 0` with
`α + 2κ < 1/5` such that for all `q ≥ q₂`, `6 D U < q` and every `s ∈ 𝒢_n(q)` is
spectrally unique in `𝔏(n, q)`. -/
theorem thm_5_1_reconstruction (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      (∀ q : ℕ, q₂ ≤ q → 6 * gcdBound q α * spikeBound n q α κ < (q : ℝ)) ∧
      ∀ q : ℕ, q₂ ≤ q → ∀ s : Omega n q, s ∈ GenericSet n q α κ hn →
        IsSpectrallyUnique s :=
  Proofs.thm_5_1_reconstruction_proved n hn κ hκ

/-! ### Section 6: Composite-Modulus Density Estimates -/

/-- Lemma 6.1(1) (orbit-stabilizer reduction and `#𝔏(n, q)` bounds):
for every `n ≥ 3` and `q ≥ 3`. -/
theorem lem_6_1_orbit_bounds (n q : ℕ) (hn : 3 ≤ n) (hq : 3 ≤ q) :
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
        (2 : ℝ) ^ n * (n.factorial : ℝ) * (Nat.totient q : ℝ) ^ (n - 2)) :=
  Proofs.lem_6_1_orbit_bounds_proved n q hn hq

/-- Lemma 6.1(2) (denominator lower bound):
for every `n ≥ 3` and all real `x ≥ 100`, `∑_{1 ≤ q ≤ x} #𝔏(n, q) ≥ x^n / (8^{n - 1} n!)`. -/
theorem lem_6_1_denom_lower (n : ℕ) (hn : 3 ≤ n) (x : ℝ) (hx : 100 ≤ x) :
    (1 / ((8 : ℝ) ^ (n - 1) * (n.factorial : ℝ))) * x ^ n ≤
      ∑ q ∈ Finset.Icc 1 (Nat.floor x), (lensCount n q : ℝ) :=
  Proofs.lem_6_1_denom_lower_proved n hn x hx

/-- Lemma 6.2 (mod-16 quadratic root bound for the reciprocal angle in `(G2)`):
uniform bound `K_C(q; d, h, η₀) ≤ M D + 4 · 4^{ω(q)} τ(q)² (3 η₀ q + 3 M D)`. -/
theorem lem_6_2_mod16_quadratic (q d h M : ℕ) (D η₀ : ℝ)
    (hq : 3 ≤ q) (hd : d ∣ q) (hdD : (d : ℝ) ≤ D)
    (hh1 : 1 ≤ h) (hhM : h ≤ M) (hMDq : 2 * (M : ℝ) * D < (q : ℝ))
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
        (3 * η₀ * (q : ℝ) + 3 * (M : ℝ) * D) :=
  Proofs.lem_6_2_mod16_quadratic_proved q d h M D η₀ hq hd hdD hh1 hhM hMDq hη0 hη4 m₀ hm₀

/-- Theorem 6.3 (uniform bad-set density bounds):
for every `n ≥ 3` and `κ > 0`, there exists `q₂ = q₂(n, κ)` uniform in `α > 0`
(`α + 2κ < 1/5`) and `η > 0` such that for every `η > 0` there exists `C > 0` with
`|Ω(n, q) \ 𝒢_n(q)| / φ(q)^n ≤ C (q^{-α+η} + q^{-1/2+2α+3κ+η} + q^{-1+4α+6κ+η} + q^{-1/4+η})`
for all `q ≥ q₂`. -/
theorem thm_6_3_bad_density (n : ℕ) (hn : 3 ≤ n) (κ : ℝ) (hκ : 0 < κ) :
    ∃ q₂ : ℕ, 3 ≤ q₂ ∧ ∀ α : ℝ, 0 < α → α + 2 * κ < 1 / 5 →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q₂ ≤ q →
      (Nat.card {s : Omega n q // s ∉ GenericSet n q α κ hn} : ℝ) /
        ((Nat.totient q : ℝ) ^ n) ≤
      C * ((q : ℝ) ^ (-α + η) +
           (q : ℝ) ^ (-(1 / 2 : ℝ) + 2 * α + 3 * κ + η) +
           (q : ℝ) ^ (-1 + 4 * α + 6 * κ + η) +
           (q : ℝ) ^ (-(1 / 4 : ℝ) + η)) :=
  Proofs.thm_6_3_bad_density_proved n hn κ hκ

/-- Remark 6.4 (compatibility with Lauret--Miatello--Rossetti infinite isospectral families):
for `q = r² t` (`r, t ≥ 1`), `gcd(r t, q) = r t ≥ √q`. -/
theorem rem_6_4_lmr_family (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    Nat.gcd (r * t) (r ^ 2 * t) = r * t ∧
    Real.sqrt ((r ^ 2 * t : ℕ) : ℝ) ≤ ((r * t : ℕ) : ℝ) :=
  Proofs.rem_6_4_lmr_family_proved r t hr ht

end LauretLinowitz.Paper
