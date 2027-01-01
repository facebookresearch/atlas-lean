/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PropensityScore

/-!
# Subtype-free average causal effects

For two mutually exclusive disease subtypes, this module defines the subtype-free average causal
effect (`subtypeFreeAverageCausalEffect`): the average effect of a binary exposure on one subtype
among the principal stratum whose members would be free of the other subtype under either exposure
level. `SMonotone` says that exposure cannot prevent a specified subtype. `DMonotone` says that
exposure cannot prevent disease in someone who would have the specified subtype without exposure,
although it may change the subtype.

`standardizedSubtypeRisk` is the observed-data standardization of a subtype risk over baseline
covariates. The identification result is stated in
`WantedExt.Biology.SubtypeFreeCausalEffectWanted`.

## Reference

A. Sasson, M. Wang, S. Ogino and D. Nevo, "The subtype-free average causal effect for
heterogeneous disease etiology", Biometrics 81(1) (2025), ujaf016, Sections 3 and 5, equation (5),
Assumptions 1 and 2, and Proposition 1, https://doi.org/10.1093/biomtc/ujaf016.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SubtypeFreeCausalEffect

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.PropensityScoreWanted

/- Disease status for two mutually exclusive subtypes: `diseaseFree` means no disease and
`subtype k` means disease of subtype `k`. Mutual exclusivity is part of the type: one status cannot
carry both subtypes. -/
inductive DiseaseStatus
  /- No disease of either subtype. -/
  | diseaseFree
  /- Disease of the specified subtype. -/
  | subtype (k : Bool)
  deriving DecidableEq

/- Disease status carries the discrete measurable space: every subset of its three values is
measurable. -/
instance : MeasurableSpace DiseaseStatus := ⊤

/- The real-valued indicator that a disease status equals subtype `k`. -/
def subtypeIndicator (status : DiseaseStatus) (k : Bool) : ℝ :=
  if status = .subtype k then 1 else 0

/- The real-valued indicator that a status is disease of either subtype. -/
def diseaseIndicator (status : DiseaseStatus) : ℝ :=
  match status with
  | .diseaseFree => 0
  | .subtype _ => 1

/- The disease status observed under exposure `A`, by consistency/SUTVA: at outcome `ω`, use the
potential status under the exposure actually received at `ω`. -/
def observedStatus {Ω : Type*} (A : Ω → Bool) (Y : Bool → Ω → DiseaseStatus) (ω : Ω) :
    DiseaseStatus :=
  Y (A ω) ω

/- The principal stratum for the subtype-free effect on subtype `k`: outcomes that would be free
of the other subtype `!k` under both exposure levels. -/
def subtypeFreeStratum {Ω : Type*} (Y : Bool → Ω → DiseaseStatus) (k : Bool) : Set Ω :=
  {ω | Y false ω ≠ .subtype (!k) ∧ Y true ω ≠ .subtype (!k)}

/- **Subtype monotonicity for subtype `k`.** Exposure cannot prevent subtype `k`: the subtype
indicator under no exposure is at most the indicator under exposure, pointwise.

This is Assumption 1 of Sasson–Wang–Ogino–Nevo (2025). -/
def SMonotone {Ω : Type*} (Y : Bool → Ω → DiseaseStatus) (k : Bool) : Prop :=
  ∀ ω, subtypeIndicator (Y false ω) k ≤ subtypeIndicator (Y true ω) k

/- **Disease monotonicity for subtype `k`.** Anyone who would have subtype `k` without exposure
would still have disease under exposure, though exposure may change the subtype.

This is Assumption 2 of Sasson–Wang–Ogino–Nevo (2025). -/
def DMonotone {Ω : Type*} (Y : Bool → Ω → DiseaseStatus) (k : Bool) : Prop :=
  ∀ ω, subtypeIndicator (Y false ω) k ≤ diseaseIndicator (Y true ω)

/-- **Subtype-free average causal effect on the difference scale.** For target subtype `k`, average
the difference between its indicators under exposure and no exposure over the principal stratum
whose members would be free of the other subtype `!k` under both exposure levels.

The numerator is the integral over that stratum and the denominator is the stratum's measure, read
as a real number; it is the stratum's probability when `μ` is a probability law. Real division makes
the value zero when that number is zero; the source's conditional expectation is intended for a
probability law and a positive-probability stratum. This is equation (5) of
Sasson–Wang–Ogino–Nevo (2025). -/
noncomputable def subtypeFreeAverageCausalEffect {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Bool → Ω → DiseaseStatus) (k : Bool) : ℝ :=
  (∫ ω in subtypeFreeStratum Y k,
      subtypeIndicator (Y true ω) k - subtypeIndicator (Y false ω) k ∂μ) /
    μ.real (subtypeFreeStratum Y k)

/- The observed-data subtype risk standardized over baseline covariates `X`. At covariate value
`x`, `treatmentMean` is the conditional mean of the observed subtype indicator among exposure arm
`a`; for a probability law `μ` and measurable `A`, `X` and `Y`, integrating it against the law of
`X` gives `E_X[Pr(Y = k | A = a, X)]`.

Under these assumptions, SUTVA, weak ignorability and positivity (among the hypotheses of
`subtypeFreeAverageCausalEffect_eq_standardized_and_iptw`), this identifies the marginal
potential-outcome risk of subtype `k` under exposure `a`. -/
noncomputable def standardizedSubtypeRisk {Ω χ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → Bool) (X : Ω → χ)
    (Y : Bool → Ω → DiseaseStatus) (a k : Bool) : ℝ :=
  ∫ x, treatmentMean μ A X (fun ω => subtypeIndicator (observedStatus A Y ω) k) a x ∂μ.map X

/- The inverse-probability-of-treatment weighted risk of subtype `k` under exposure arm `a`.
Each observed subtype indicator in arm `a` is divided by that arm's propensity. -/
noncomputable def iptwSubtypeRisk {Ω χ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Bool) (X : Ω → χ) (Y : Bool → Ω → DiseaseStatus) (e : χ → ℝ)
    (a k : Bool) : ℝ :=
  ∫ ω, if A ω = a then
      subtypeIndicator (observedStatus A Y ω) k / (if a then e (X ω) else 1 - e (X ω))
    else 0 ∂μ

end Domains.Biology.Epidemiology.SubtypeFreeCausalEffect
