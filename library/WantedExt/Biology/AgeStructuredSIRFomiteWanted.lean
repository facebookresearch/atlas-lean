/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace WantedExt.Biology.AgeStructuredSIRFomiteWanted

open MeasureTheory Set

/-- Lebesgue measure on the age interval. -/
noncomputable def ageMeasure (aₘ : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 aₘ)

/-- Integrable age profiles, identified almost everywhere. -/
noncomputable abbrev AgeL1 (aₘ : ℝ) := Lp ℝ 1 (ageMeasure aₘ)

/-- The closed norm ball intersected with the positive cone. -/
def positiveBall (aₘ M : ℝ) : Set (AgeL1 aₘ) :=
  {ψ | 0 ≤ ψ ∧ ‖ψ‖ ≤ M}

/-- Contact kernel extended by zero outside the age square. -/
noncomputable def extendedContact (aₘ : ℝ) (r : ℝ → ℝ → ℝ) (a s : ℝ) : ℝ :=
  if a ∈ Ioo 0 aₘ ∧ s ∈ Ioo 0 aₘ then r a s else 0

/-- The infection kernel K(a, σ) = ∫ over ζ ∈ (σ, aₘ) of r(a, ζ) U(ζ) exp(−∫ over τ ∈ (σ, ζ) of
b(τ)): the contact kernel weighted by the stationary density U and by survival in the infected class
from age σ to age ζ. -/
noncomputable def infectionKernel (aₘ : ℝ) (U b : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (a σ : ℝ) : ℝ :=
  ∫ ζ in Ioo σ aₘ, r a ζ * U ζ * Real.exp (-(∫ τ in Ioo σ ζ, b τ))

/-- The susceptible proportion S(a) = exp(−∫ over σ ∈ (0, a) of (ψ(σ) + c(σ))) at age a, for force
of infection ψ and fomite infection rate c. -/
noncomputable def susceptible (c ψ : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.exp (-(∫ σ in Ioo 0 a, ψ σ + c σ))

/-- The infected proportion I(a) = ∫ over σ ∈ (0, a) of (ψ(σ) + c(σ)) S(σ) exp(−∫ over τ ∈ (σ, a) of
b(τ)), with S = `susceptible c ψ`: the solution of I′ = (ψ + c)S − bI, I(0) = 0, by variation of
constants. -/
noncomputable def infected (b c ψ : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ σ in Ioo 0 a, (ψ σ + c σ) * susceptible c ψ σ *
    Real.exp (-(∫ τ in Ioo σ a, b τ))

/-- (Φψ)(a) = ∫ over σ ∈ (0, aₘ) of K(a, σ)(ψ(σ) + c(σ)) S(σ), with K = `infectionKernel aₘ U b r`
and S = `susceptible c ψ`, evaluated on a function ψ. -/
noncomputable def infectionOperator (aₘ : ℝ) (U b c : ℝ → ℝ)
    (r : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ σ in Ioo 0 aₘ, infectionKernel aₘ U b r a σ *
    (ψ σ + c σ) * susceptible c ψ σ

/-- S = `susceptible c ψ` and I = `infected b c ψ` satisfy S(0) = 1, I(0) = 0, S′ = −(ψ + c)S and
I′ = (ψ + c)S − bI at almost every age in (0, aₘ), and ψ(a) = ∫ over η ∈ (0, aₘ) of
r(a, η) U(η) I(η) for almost every a ∈ (0, aₘ). -/
def IsAgeSteadyState (aₘ : ℝ) (U b c : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (ψ : ℝ → ℝ) : Prop :=
  susceptible c ψ 0 = 1 ∧ infected b c ψ 0 = 0 ∧
  (∀ᵐ a ∂ageMeasure aₘ,
    HasDerivAt (susceptible c ψ) (-(ψ a + c a) * susceptible c ψ a) a ∧
    HasDerivAt (infected b c ψ)
      ((ψ a + c a) * susceptible c ψ a - b a * infected b c ψ a) a) ∧
  (∀ᵐ a ∂ageMeasure aₘ,
    ψ a = ∫ η in Ioo 0 aₘ, r a η * U η * infected b c ψ η)

/-- **Endemic steady states with persistent fomite transmission.** For a stationary
population at net reproduction rate one, nonnegative essentially bounded recovery, fomite
and contact rates satisfying (A1)--(A3) yield a completely continuous infection operator on
`L¹₊`, an invariant closed convex norm ball, and an endemic fixed point. Its value at zero is
the positive fomite-only integral, so there is no disease-free steady state. Every nonnegative
fixed point has positive force of infection almost everywhere; its infected proportion is
positive after the start of the fomite interval and gives the terminal-age lower bound.

The stationary density is explicitly assumed integrable and positive almost everywhere;
these are the admissibility properties of the source's stationary population needed here.
No normalization of its total mass is imposed. The age and fomite intervals are finite and
nonempty. Kernel inequalities use almost-everywhere representatives of the `L∞` coefficients.
The map `Φ` is specified on the entire positive cone by equality almost everywhere to
`infectionOperator`; complete continuity means continuity there and relatively compact
images of bounded subsets. The recovered proportion is `1 - susceptible c ψ - infected b c ψ`.
The imported Kermack--McKendrick solution predicate concerns the separate constant-rate model.

Source: Manoj Kumar and Syed Abbas, "Age structured SIR model for the spread of infectious
diseases through indirect contacts", arXiv:2007.11911 (2020), Section 2 and Section 4,
assumptions (A1)--(A3) and Theorem 4.1, https://doi.org/10.48550/arXiv.2007.11911. -/
theorem_wanted exists_endemic_steady_state
    (aₘ α a₁ a₂ m : ℝ) (U b c : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (haₘ : 0 < aₘ) (hα : 0 < α) (hα_le : α ≤ aₘ)
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ ≤ aₘ) (hm : 0 < m)
    (hU : Integrable U (ageMeasure aₘ))
    (hU_pos : ∀ᵐ a ∂ageMeasure aₘ, 0 < U a)
    (hb : MemLp b ⊤ (ageMeasure aₘ)) (hc : MemLp c ⊤ (ageMeasure aₘ))
    (hr : MemLp (fun p : ℝ × ℝ => r p.1 p.2) ⊤
      ((ageMeasure aₘ).prod (ageMeasure aₘ)))
    (hb_nonneg : ∀ᵐ a ∂ageMeasure aₘ, 0 ≤ b a)
    (hc_nonneg : ∀ᵐ a ∂ageMeasure aₘ, 0 ≤ c a)
    (hr_nonneg : ∀ᵐ p ∂(ageMeasure aₘ).prod (ageMeasure aₘ), 0 ≤ r p.1 p.2)
    (hA1 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ℝ, |h| < δ → ∀ s ∈ Ioo 0 aₘ,
        (∫ a in Ioo 0 aₘ,
          |extendedContact aₘ r (a + h) s - extendedContact aₘ r a s|) < ε)
    (hA2 : ∀ᵐ a ∂ageMeasure aₘ,
      ∀ᵐ ζ ∂volume.restrict (Ioo (aₘ - α) aₘ), m ≤ r a ζ)
    (hA3 : ∀ᵐ a ∂volume.restrict (Ioo a₁ a₂), 0 < c a) :
    ∃ Φ : AgeL1 aₘ → AgeL1 aₘ,
      (∀ ψ : AgeL1 aₘ, 0 ≤ ψ →
        MemLp (infectionOperator aₘ U b c r ψ) 1 (ageMeasure aₘ) ∧
        (Φ ψ : ℝ → ℝ) =ᵐ[ageMeasure aₘ] infectionOperator aₘ U b c r ψ ∧
        0 ≤ Φ ψ) ∧
      ContinuousOn Φ {ψ | 0 ≤ ψ} ∧
      (∀ B : Set (AgeL1 aₘ), B ⊆ {ψ | 0 ≤ ψ} → Bornology.IsBounded B →
        IsCompact (closure (Φ '' B))) ∧
      (∃ M : ℝ, 0 < M ∧ IsClosed (positiveBall aₘ M) ∧
        Convex ℝ (positiveBall aₘ M) ∧
        MapsTo Φ (positiveBall aₘ M) (positiveBall aₘ M) ∧
        ∃ ψ ∈ positiveBall aₘ M, Φ ψ = ψ) ∧
      (∀ᵐ a ∂ageMeasure aₘ,
        (Φ 0 : ℝ → ℝ) a = ∫ σ in Ioo 0 aₘ,
          infectionKernel aₘ U b r a σ * c σ *
            Real.exp (-(∫ τ in Ioo 0 σ, c τ))) ∧
      (∀ᵐ a ∂ageMeasure aₘ, 0 < (Φ 0 : ℝ → ℝ) a) ∧
      Φ 0 ≠ 0 ∧
      ¬ IsAgeSteadyState aₘ U b c r 0 ∧
      (∀ ψ : AgeL1 aₘ, 0 ≤ ψ → Φ ψ = ψ →
        IsAgeSteadyState aₘ U b c r ψ ∧
        (∀ᵐ a ∂ageMeasure aₘ, 0 < (ψ : ℝ → ℝ) a) ∧
        (∀ᵐ a ∂volume.restrict (Ioo a₁ aₘ), 0 < infected b c ψ a) ∧
        (∀ᵐ a ∂ageMeasure aₘ,
          m * (∫ ζ in Ioo (aₘ - α) aₘ, U ζ * infected b c ψ ζ) ≤
            (ψ : ℝ → ℝ) a))

end WantedExt.Biology.AgeStructuredSIRFomiteWanted
