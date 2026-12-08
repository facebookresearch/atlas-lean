/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

@[expose] public section

open MeasureTheory Set

namespace WantedExt.Economics.MarriageSearchEquilibriumWanted

local notation "I" => Icc (0 : ℝ) 1

/-- The type distribution, with density relative to Lebesgue measure on `[0,1]`. -/
noncomputable def populationMeasure (l : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict I).withDensity (fun x => ENNReal.ofReal (l x))

/-- Smith's marriage model, with regularity required only on the type interval. -/
structure IsMarriageSearchModel (L l : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (r δ ρ : ℝ) : Prop where
  density_borel : Measurable (fun x : I => l x)
  density_integrable : IntegrableOn l I
  density_bounds : ∃ lower upper : ℝ, 0 < lower ∧
    ∀ x ∈ I, lower < l x ∧ l x < upper
  unit_mass : (∫ x in I, l x) = 1
  atomless : NoAtoms (populationMeasure l)
  distribution : ∀ x ∈ I, L x = ∫ y in Icc 0 x, l y
  distribution_derivative : ∀ x ∈ I, HasDerivWithinAt L (l x) I x
  payoff_positive : ∀ x ∈ I, ∀ y ∈ I, 0 < f x y
  payoff_contDiff : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (Set.prod I I)
  discount_positive : 0 < r
  destruction_positive : 0 < δ
  meeting_positive : 0 < ρ

/-- Flow utility without transfers; `none` represents being unmatched. -/
def flowPayoff (f : ℝ → ℝ → ℝ) (x : ℝ) : Option ℝ → ℝ
  | none => 0
  | some y => f x y

/-- The meeting rate for partners in a Borel subset of the type interval. -/
noncomputable def meetingRate (ρ : ℝ) (u : ℝ → ℝ) (Y : Set ℝ) : ℝ :=
  ρ * ∫ y in Y, u y

/-- The discount and destruction rate relative to the meeting parameter. -/
noncomputable def kappa (r δ ρ : ℝ) : ℝ := (r + δ) / ρ

/-- The optimal acceptance set at a given unmatched value. -/
def acceptanceSet (f : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {y ∈ I | V x ≤ f x y}

/-- Partners whose acceptance sets contain the agent's type. -/
def opportunitySet (A : ℝ → Set ℝ) (x : ℝ) : Set ℝ :=
  {y ∈ I | x ∈ A y}

/-- Pointwise equilibrium conditions, including the Borel and integrability requirements. -/
structure SearchEquilibriumConditions (l : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (r δ ρ : ℝ)
    (V : ℝ → ℝ) (M : ℝ → Set ℝ) (u : ℝ → ℝ) : Prop where
  unmatched_borel : Measurable (fun x : I => u x)
  unmatched_bounds : ∀ x ∈ I, 0 ≤ u x ∧ u x ≤ l x
  unmatched_integrable : IntegrableOn u I
  sets_borel : ∀ x ∈ I,
    MeasurableSet (acceptanceSet f V x) ∧
    MeasurableSet (opportunitySet (acceptanceSet f V) x) ∧ MeasurableSet (M x)
  matching_sets : ∀ x ∈ I,
    M x = acceptanceSet f V x ∩ opportunitySet (acceptanceSet f V) x
  payoff_integrable : ∀ x ∈ I, IntegrableOn (fun y => f x y * u y) (M x)
  values : ∀ x ∈ I,
    V x = (∫ y in M x, f x y * u y) / (kappa r δ ρ + ∫ y in M x, u y)
  optimal_matching : ∀ x ∈ I, ∀ y ∈ I,
    y ∈ M x ↔ V x ≤ f x y ∧ V y ≤ f y x
  steady_state : ∀ x ∈ I,
    u x = δ * l x / (δ + ρ * ∫ y in M x, u y)

/-- Three unconstrained placeholders: a predicate on triples `(V, M, u)` meant for equilibrium, a
proposition meant for Assumption 1, and a predicate on matching sets meant for strict positive
assortativity. The structure gives none of them that meaning; only the subtype in
`search_equilibrium` does. -/
structure MarriageSearchPredicates where
  isEquilibrium : (ℝ → ℝ) → (ℝ → Set ℝ) → (ℝ → ℝ) → Prop
  assumptionOne : Prop
  isStrictlyPositivelyAssortative : (ℝ → Set ℝ) → Prop

/-- **Search equilibrium in the marriage model with nontransferable utility.** Construct
predicates for Smith's search equilibrium, Assumption 1, and strict positive assortativity,
with the exact characterizations below. This asks for definitions, not existence of an
equilibrium. A match yields `flowPayoff f x (some y) = f x y`, unmatched utility is zero,
`r` is the continuous-time discount rate, `δ` the Poisson destruction rate, and the rate of
meeting a Borel set `Y ⊆ [0,1]` is `meetingRate ρ u Y`.

All integrals are Lebesgue integrals. Real-valued functions are represented by extensions
outside `[0,1]`; their values there are unconstrained. The distribution is normalized by
`L x = ∫ y ∈ [0,x], l y` on `[0,1]`, with derivatives taken within the interval at its
endpoints. Integrability, which follows from the source's bounds and Borel conditions,
is recorded explicitly. Interior means relative interior in the type space `[0,1]`.
The opportunity set is the reciprocal acceptance set and hence, for `x ∈ [0,1]`, equals
`{y ∈ [0,1] | V y ≤ f y x}`. Assumption 1 and assortativity are defined separately;
no implication between them is asserted.

Source: L. Smith, "The marriage model with search frictions", Journal of Political Economy
114(6), 1124–1144 (2006), https://doi.org/10.1086/510440, Sections II–IV (including
Section III, footnote 4), Assumption 1, and Section VC. -/
def_wanted search_equilibrium (L l : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (r δ ρ : ℝ)
    (hmodel : IsMarriageSearchModel L l f r δ ρ) :
    {P : MarriageSearchPredicates //
      (∀ (V : ℝ → ℝ) (M : ℝ → Set ℝ) (u : ℝ → ℝ),
        P.isEquilibrium V M u ↔ SearchEquilibriumConditions l f r δ ρ V M u) ∧
      (P.assumptionOne ↔ ∀ x ∈ I, StrictMonoOn (f x) I) ∧
      (∀ M : ℝ → Set ℝ, P.isStrictlyPositivelyAssortative M ↔
        ∀ x₁ x₂ y₁ y₂ : I, x₁ < x₂ → y₁ < y₂ →
          (y₁ : ℝ) ∈ M x₂ → (y₂ : ℝ) ∈ M x₁ →
          y₁ ∈ interior ((Subtype.val : I → ℝ) ⁻¹' M x₁) ∧
          y₂ ∈ interior ((Subtype.val : I → ℝ) ⁻¹' M x₂))}

end WantedExt.Economics.MarriageSearchEquilibriumWanted
