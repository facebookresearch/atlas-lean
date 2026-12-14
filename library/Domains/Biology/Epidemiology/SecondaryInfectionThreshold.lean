/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import MathlibExt.Analysis.SpecialFunctions.GeneralizedHypergeometric
public import MathlibExt.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Critical connectivity for survival of a secondary infection on a sparse network

Moore, Mörters and Rogers study a secondary SIR infection that can only be carried by, and passed
to, hosts currently infected with a primary SIR infection on a sparse Erdős–Rényi network of mean
degree `c`. The primary infection is transmitted at rate `β₁` and recovers at rate `ρ₁`; the
secondary is transmitted at rate `β₂` and recovers at rate `ρ₂`. In large networks the secondary
infection is a multi-type branching process whose type is the time `t` between a host acquiring
the primary and the secondary infection, with an explicit production kernel `μ(t' | t)`; it dies
out almost surely when the top eigenvalue of the production operator is below `1` and survives
with positive probability when it is above `1`.

This file defines the ordinary hypergeometric function `₀F₁`, the production kernel, the top
eigenvalue of the production operator (its eigenvalue with a nonnegative eigenfunction), and the
equation for the critical connectivity: the value of `c` at which that eigenvalue is `1`, both in
terms of the four rates and in terms of `α = β₁ / ρ₁ = β₂ / ρ₂` and `φ = β₁ / β₂`. The statement
that the critical connectivity is the least positive solution of that equation, with its scaling
in `φ`, is `WantedExt.Biology.Epidemiology.SecondaryInfectionThresholdWanted`.

The source's Theorem 1 prints the equation in `α` and `φ` with `α` and `φ` replaced by their
reciprocals; the equation here is the one its eigenvalue equation (Lemma 2, Eq. (9)) gives under
`α = β₁ / ρ₁ = β₂ / ρ₂` and `φ = β₁ / β₂`, and `satisfiesCriticalEquation_iff_alphaPhi` proves
that it is that equation rewritten.

## References

[S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of secondary
infections on networks* (Section 2, Lemma 1; Section 3.1, kernel (8) and Lemma 2, Eq. (9);
Section 3.2, Eq. (16); Theorem 1)][moore2018reentrant]
-/

@[expose] public section

open MeasureTheory

namespace Domains.Biology.Epidemiology.SecondaryInfectionThreshold

/-- **Hypergeometric function** `₀F₁(a; z) = ∑_k z^k / (k! (a)_k)`, for `a > 0`: Mathlib's
regularized hypergeometric function `₀F̃₁(a; z) = ∑_k z^k / (k! Γ(a + k))` multiplied by `Γ(a)`.
For `a > 0` it is the real part of
`MetaMathlibExt.GeneralizedHypergeometric.generalizedHypergeometricValue 0 {a} z`
(`hyp0F1_eq_re_generalizedHypergeometricValue`).

Source: [S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of
secondary infections on networks* (Theorem 1, after Eq. (1), and Lemma 2, after Eq.
(9))][moore2018reentrant]. -/
noncomputable def hyp0F1 (a z : ℝ) : ℝ :=
  (Complex.Gamma a * Complex.regularizedHGFun 0 {(a : ℂ)} z).re

open MetaMathlibExt.GeneralizedHypergeometric in
/-- `hyp0F1 a z` is main's generalized hypergeometric value `₀F₁(; a; z)` for `a > 0`.

Source: derived here. -/
theorem hyp0F1_eq_re_generalizedHypergeometricValue {a : ℝ} (ha : 0 < a) (z : ℝ) :
    hyp0F1 a z = (generalizedHypergeometricValue 0 {(a : ℂ)} z).re := by
  unfold hyp0F1
  congr 1
  have hs := Complex.hasSum_regularizedHGFun_of_card_le (a := 0) (b := {(a : ℂ)}) (by simp)
    (z : ℂ)
  rw [generalizedHypergeometricValue, ← (hs.mul_left (Complex.Gamma a)).tsum_eq]
  congr 1
  ext n
  have hz : ∀ k : ℕ, (a : ℂ) ≠ -k := by
    intro k h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hΓ : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hp := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (a : ℂ) hz
  have hΓn : Complex.Gamma ((a : ℂ) + n) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
    positivity
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [Complex.regularizedHGFunCoeff, generalizedHypergeometricCoefficient,
    Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton,
    mul_one]
  rw [← hp]
  field_simp

/-- **Production kernel.** `μ(t' | t)` is the expected density of type-`t'` offspring of a
type-`t` host, on a network of mean degree `c`:

`c β₁ β₂ (β₂ e^{-β₁ t - (β₂ + 2ρ₁ + ρ₂) t'} + (β₁ + ρ₁ + ρ₂) e^{-β₁ t + (β₁ - ρ₁) t'})
  / ((β₁ + ρ₁ + ρ₂)(β₁ + β₂ + ρ₁ + ρ₂))` for `t' ≤ t`, and

`c β₁ β₂ (β₂ e^{-β₁ t - (β₂ + 2ρ₁ + ρ₂) t'}
  + (β₁ + ρ₁ + ρ₂) e^{(β₂ + ρ₁ + ρ₂) t - (β₂ + 2ρ₁ + ρ₂) t'})
  / ((β₁ + ρ₁ + ρ₂)(β₁ + β₂ + ρ₁ + ρ₂))` for `t' > t`.

Source: [S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of
secondary infections on networks* (Section 3.1, kernel (8))][moore2018reentrant]. -/
noncomputable def productionKernel (β₁ ρ₁ β₂ ρ₂ c t' t : ℝ) : ℝ :=
  c * β₁ * β₂ * (β₂ * Real.exp (-β₁ * t - (β₂ + 2 * ρ₁ + ρ₂) * t') +
    (β₁ + ρ₁ + ρ₂) * (if t' ≤ t then Real.exp (-β₁ * t + (β₁ - ρ₁) * t')
      else Real.exp ((β₂ + ρ₁ + ρ₂) * t - (β₂ + 2 * ρ₁ + ρ₂) * t'))) /
    ((β₁ + ρ₁ + ρ₂) * (β₁ + β₂ + ρ₁ + ρ₂))

/-- **Nonnegative eigenfunction.** `ψ` is a nonnegative eigenfunction of the production operator
`M[ψ](t') = ∫_{[0, ∞)} μ(t' | t) ψ(t) dt` with eigenvalue `ev`: it is continuous, bounded and
nonnegative on `[0, ∞)`, not identically zero there, and `ev ψ(t') = M[ψ](t')` for every `t' ≥ 0`,
the integrand being integrable.

Source: [S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of
secondary infections on networks* (Section 2, the production operator (3) on bounded continuous
functions, and Lemma 1)][moore2018reentrant]. -/
def IsNonnegEigenfunction (β₁ ρ₁ β₂ ρ₂ c ev : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧ BddAbove ((fun t => |ψ t|) '' Set.Ici 0) ∧
    (∀ t, 0 ≤ t → 0 ≤ ψ t) ∧ (∃ t, 0 ≤ t ∧ ψ t ≠ 0) ∧
    ∀ t', 0 ≤ t' →
      IntegrableOn (fun t => productionKernel β₁ ρ₁ β₂ ρ₂ c t' t * ψ t) (Set.Ici 0) ∧
        ev * ψ t' = ∫ t in Set.Ici 0, productionKernel β₁ ρ₁ β₂ ρ₂ c t' t * ψ t

/-- **Top eigenvalue.** `ev` is the top eigenvalue of the production operator: an eigenvalue with
a nonnegative eigenfunction. By the source's Lemma 1 this is the eigenvalue equal to the spectral
radius, the only one with a nonnegative eigenfunction; the secondary infection dies out almost
surely when it is below `1` and survives with positive probability when it is above `1`.

Source: [S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of
secondary infections on networks* (Section 2, Lemma 1)][moore2018reentrant]. -/
def IsTopEigenvalue (β₁ ρ₁ β₂ ρ₂ c ev : ℝ) : Prop :=
  ∃ ψ, IsNonnegEigenfunction β₁ ρ₁ β₂ ρ₂ c ev ψ

/-- **Critical equation in the rates.** `x` solves the source's eigenvalue equation at eigenvalue
`1` and connectivity `x`:

`x = (β₁ + ρ₁ + ρ₂)(β₁ + β₂ + 2ρ₁ + ρ₂) / (β₁ β₂)
  · ₀F₁(A; -β₁ β₂ x / ρ₁²) / ₀F₁(A + 1; -β₁ β₂ x / ρ₁²)`, with `A = (β₁ + β₂ + 2ρ₁ + ρ₂) / ρ₁`.

Source: [S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of
secondary infections on networks* (Section 3.1, Lemma 2, Eq. (9), at λ = 1)][moore2018reentrant];
the eigenvalue enters Eq. (9) only through `c / λ`. -/
def SatisfiesCriticalEquation (β₁ ρ₁ β₂ ρ₂ x : ℝ) : Prop :=
  x = (β₁ + ρ₁ + ρ₂) * (β₁ + β₂ + 2 * ρ₁ + ρ₂) / (β₁ * β₂) *
    (hyp0F1 ((β₁ + β₂ + 2 * ρ₁ + ρ₂) / ρ₁) (-(β₁ * β₂ / ρ₁ ^ 2) * x) /
      hyp0F1 ((β₁ + β₂ + 2 * ρ₁ + ρ₂) / ρ₁ + 1) (-(β₁ * β₂ / ρ₁ ^ 2) * x))

/-- **Critical connectivity**: the infimum of the positive solutions of the critical equation;
the source shows it is the least one.

Source: [S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of
secondary infections on networks* (Theorem 1 and Section 3.3, the critical connectivity as the
smallest positive solution)][moore2018reentrant]. -/
noncomputable def criticalConnectivity (β₁ ρ₁ β₂ ρ₂ : ℝ) : ℝ :=
  sInf {x | 0 < x ∧ SatisfiesCriticalEquation β₁ ρ₁ β₂ ρ₂ x}

/-- **Critical equation in `α` and `φ`.** For equal virulence `α = β₁ / ρ₁ = β₂ / ρ₂` and relative
timescale `φ = β₁ / β₂`:

`x = (1 + φ + αφ)(1 + α + 2φ + αφ) / (α² φ)
  · ₀F₁(2 + α + (1 + α) / φ; -α² x / φ) / ₀F₁(3 + α + (1 + α) / φ; -α² x / φ)`.

The source's Theorem 1, Eq. (1), and its Eq. (16) print this equation with `α` and `φ` replaced by
`1 / α` and `1 / φ`, which is what Eq. (9) gives with `α = ρ₁ / β₁` and `φ = β₂ / β₁`; the
equation here is Eq. (9) under the definitions above (`satisfiesCriticalEquation_iff_alphaPhi`).

Source: [S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of
secondary infections on networks* (Section 3.1, Lemma 2, Eq. (9); Theorem 1, Eq. (1); Section
3.2, Eq. (16))][moore2018reentrant]; the equation is Eq. (9) rewritten in `α` and `φ` here. -/
def SatisfiesCriticalEquationAlphaPhi (α φ x : ℝ) : Prop :=
  x = (1 + φ + α * φ) * (1 + α + 2 * φ + α * φ) / (α ^ 2 * φ) *
    (hyp0F1 (2 + α + (1 + α) / φ) (-(α ^ 2 / φ) * x) /
      hyp0F1 (2 + α + (1 + α) / φ + 1) (-(α ^ 2 / φ) * x))

/- Under equal virulence `β₁ = α ρ₁`, `β₂ = α ρ₂` and relative timescale `β₁ = φ β₂`, the critical
equation in the rates is the critical equation in `α` and `φ`. -/
theorem satisfiesCriticalEquation_iff_alphaPhi {β₁ ρ₁ β₂ ρ₂ α φ x : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₂ : 0 < ρ₂) (hα : 0 < α) (hφ : 0 < φ) (h₁ : β₁ = α * ρ₁) (h₂ : β₂ = α * ρ₂)
    (h₃ : β₁ = φ * β₂) :
    SatisfiesCriticalEquation β₁ ρ₁ β₂ ρ₂ x ↔ SatisfiesCriticalEquationAlphaPhi α φ x := by
  have hρ : ρ₁ = φ * ρ₂ := by
    have : α * ρ₁ = α * (φ * ρ₂) := by rw [← h₁, h₃, h₂]; ring
    exact mul_left_cancel₀ hα.ne' this
  subst h₁ h₂ hρ
  have hK : (α * (φ * ρ₂) + φ * ρ₂ + ρ₂) * (α * (φ * ρ₂) + α * ρ₂ + 2 * (φ * ρ₂) + ρ₂) /
      (α * (φ * ρ₂) * (α * ρ₂)) = (1 + φ + α * φ) * (1 + α + 2 * φ + α * φ) / (α ^ 2 * φ) := by
    field_simp
    ring
  have hA : (α * (φ * ρ₂) + α * ρ₂ + 2 * (φ * ρ₂) + ρ₂) / (φ * ρ₂) = 2 + α + (1 + α) / φ := by
    field_simp
    ring
  have hB : α * (φ * ρ₂) * (α * ρ₂) / (φ * ρ₂) ^ 2 = α ^ 2 / φ := by
    field_simp
  simp only [SatisfiesCriticalEquation, SatisfiesCriticalEquationAlphaPhi, hK, hA, hB]

end Domains.Biology.Epidemiology.SecondaryInfectionThreshold
