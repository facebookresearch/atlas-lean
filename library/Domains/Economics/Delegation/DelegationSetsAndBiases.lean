/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Economics

/-- The agent's preferred decision at state `θ`: `agentPreferredDecision α β θ = α + β * θ`. -/
def agentPreferredDecision (α β θ : ℝ) : ℝ := α + β * θ

/-- The principal's utility: `principalUtility yP y θ = -(y - yP θ) ^ 2`. -/
def principalUtility (yP : ℝ → ℝ) (y θ : ℝ) : ℝ := -(y - yP θ) ^ 2

/-- The agent's utility: `agentUtility vA α β y θ = vA (y - agentPreferredDecision α β θ) θ`. -/
def agentUtility (vA : ℝ → ℝ → ℝ) (α β y θ : ℝ) : ℝ :=
  vA (y - agentPreferredDecision α β θ) θ

/-- The conditional mean `∫ z, yP z ∂ProbabilityTheory.cond μ A`; a null conditioning event
has mean zero. -/
def conditionalPrincipalMean (μ : Measure ℝ) (yP : ℝ → ℝ) (A : Set ℝ) : ℝ :=
  ∫ z, yP z ∂ProbabilityTheory.cond μ A

/-- The prior distribution function `priorCDF μ θ = μ.real (Iic θ)`, i.e. `μ ((-∞, θ])`. -/
def priorCDF (μ : Measure ℝ) (θ : ℝ) : ℝ := μ.real (Iic θ)

/-- The uninformed benchmark: `uninformedDecision μ yP = ∫ θ, yP θ ∂μ`. -/
def uninformedDecision (μ : Measure ℝ) (yP : ℝ → ℝ) : ℝ := ∫ θ, yP θ ∂μ

/-- The best-uninformed-decision predicate: `y ∈ Y` minimizing expected squared loss over `Y`. -/
def bestUninformedDecision (μ : Measure ℝ) (yP : ℝ → ℝ) (Y : Set ℝ) (y : ℝ) : Prop :=
  y ∈ Y ∧ IsMinOn (fun t => ∫ θ, (t - yP θ) ^ 2 ∂μ) Y y

/-- The delegation payoff: expected principal utility
`delegationPayoff μ yP g = ∫ θ, principalUtility yP (g θ) θ ∂μ`. -/
def delegationPayoff (μ : Measure ℝ) (yP g : ℝ → ℝ) : ℝ :=
  ∫ θ, principalUtility yP (g θ) θ ∂μ

/-- An admissible response: measurable `g` with integrable principal utility, pointwise
maximizing over `D` on `[0, 1]` (any maximizing selection allowed at ties). -/
def delegationResponse (μ : Measure ℝ) (yP : ℝ → ℝ) (vA : ℝ → ℝ → ℝ)
    (α β : ℝ) (D : Set ℝ) (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ Integrable (fun θ => principalUtility yP (g θ) θ) μ ∧
    ∀ θ ∈ Icc (0 : ℝ) 1,
      g θ ∈ D ∧ IsMaxOn (fun y => agentUtility vA α β y θ) D (g θ)

/-- An optimal delegation set: admissible, with a response whose payoff dominates every
admissible response to every admissible set. -/
def optimalDelegationSet (μ : Measure ℝ) (yP : ℝ → ℝ) (vA : ℝ → ℝ → ℝ)
    (α β : ℝ) (isDelegationSet : Set ℝ → Prop) (D : Set ℝ) : Prop :=
  isDelegationSet D ∧ ∃ g : ℝ → ℝ,
    delegationResponse μ yP vA α β D g ∧
      ∀ (D' : Set ℝ) (g' : ℝ → ℝ), isDelegationSet D' →
        delegationResponse μ yP vA α β D' g' →
          delegationPayoff μ yP g' ≤ delegationPayoff μ yP g

/-- Minimal alignment by conditional means: `E[yP | z ≤ θ] < yA θ < E[yP | z ≥ θ]` for some
`θ ∈ (0, 1)`, where `yA θ = agentPreferredDecision α β θ`. -/
def minimalAlignmentByConditionalMeans (μ : Measure ℝ) (yP : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∃ θ ∈ Ioo (0 : ℝ) 1,
    conditionalPrincipalMean μ yP (Iic θ) < agentPreferredDecision α β θ ∧
      agentPreferredDecision α β θ < conditionalPrincipalMean μ yP (Ici θ)

/-- Delegation sets and preference biases: the delegation-set predicate, the uninformed
benchmark and best-decision predicate, the backward and forward bias functions, and the
valuable, minimally-aligned, conditional-alignment and threshold-optimal propositions. -/
structure DelegationSetsAndBiases where
  delegationSet : Set ℝ → Prop
  uninformedBenchmark : ℝ
  bestUninformedDecision : ℝ → Prop
  backwardBias : ℝ → ℝ
  forwardBias : ℝ → ℝ
  valuable : Prop
  minimallyAligned : Prop
  conditionalAlignment : Prop
  thresholdOptimal : Prop

set_option linter.unusedVariables false in
/-- **Delegation sets, backward bias and forward bias.** For states in `[0,1]`,
`Y = [yLower,yUpper]` contains both preferred-decision ranges, `μ` is a probability
measure with strictly positive, absolutely continuous density `f`, `yP` is continuous,
and `yA(θ) = α + βθ`, with `β > 0`. The agent's utility is symmetric and strictly
decreasing in nonnegative deviation; utilities are `-(y-yP(θ))²` and `vA(y-yA(θ),θ)`.
The fields below define nonempty compact delegation sets `D ⊆ Y`, backward bias
`T(θ) = F(θ)(yA(θ)-E[yP | z ≤ θ])`, and forward bias
`S(θ) = (1-F(θ))(yA(θ)-E[yP | z ≥ θ])`, where `F(θ) = μ((-∞,θ])`.
Delegation is valuable when a set with two distinct decisions has a measurable
maximizing response with integrable principal utility and payoff strictly above
the constant benchmark `E[yP]`. The best-uninformed-decision predicate means
membership in `Y` and minimization of expected squared loss over `Y`.
Minimal alignment means `T(θ) > 0 > S(θ)` at some `θ ∈ (0,1)`; its conditional-mean
criterion is `E[yP | z ≤ θ] < yA(θ) < E[yP | z ≥ θ]` for some such `θ`.
Threshold optimality means an optimal set is `[l,u]` with
`α < l < u < α+β`. Optimality compares all admissible sets and responses, allowing
any measurable maximizing selection at ties. Conditional means use normalized
restrictions `ProbabilityTheory.cond`; a null conditioning event has mean zero.
No transfers or participation constraints are added to this assured-participation model.

Source: R. Alonso and N. Matouschek, *Optimal delegation*, Review of Economic Studies
75(1) (2008), 259–293, accepted manuscript, §§3, 4, 5.1 and 6.3,
https://doi.org/10.1111/j.1467-937x.2007.00471.x. -/
def delegationSetsBackwardBiasAndForwardBias
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f yP : ℝ → ℝ)
    (vA : ℝ → ℝ → ℝ) (α β yLower yUpper : ℝ)
    (hβ : 0 < β) (hY : yLower ≤ yUpper)
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hfPositive : ∀ θ ∈ Icc (0 : ℝ) 1, 0 < f θ)
    (hμ : μ = (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun θ => ENNReal.ofReal (f θ)))
    (hyP : ContinuousOn yP (Icc (0 : ℝ) 1))
    (hyPRange : ∀ θ ∈ Icc (0 : ℝ) 1, yP θ ∈ Icc yLower yUpper)
    (hyARange : ∀ θ ∈ Icc (0 : ℝ) 1, agentPreferredDecision α β θ ∈ Icc yLower yUpper)
    (hvA : ∀ θ ∈ Icc (0 : ℝ) 1,
      StrictAntiOn (fun t => vA t θ) (Ici (0 : ℝ)) ∧ ∀ t : ℝ, vA (-t) θ = vA t θ) :
    {d : DelegationSetsAndBiases //
      (∀ D : Set ℝ, d.delegationSet D ↔ D.Nonempty ∧ IsCompact D ∧ D ⊆ Icc yLower yUpper) ∧
      d.uninformedBenchmark = uninformedDecision μ yP ∧
      (∀ y : ℝ, d.bestUninformedDecision y ↔
        bestUninformedDecision μ yP (Icc yLower yUpper) y) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, d.backwardBias θ =
        priorCDF μ θ * (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Iic θ))) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, d.forwardBias θ =
        (1 - priorCDF μ θ) *
          (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Ici θ))) ∧
      (d.valuable ↔ ∃ (D : Set ℝ) (g : ℝ → ℝ), d.delegationSet D ∧
        (∃ a ∈ D, ∃ b ∈ D, a ≠ b) ∧ delegationResponse μ yP vA α β D g ∧
          delegationPayoff μ yP (fun _ => d.uninformedBenchmark) < delegationPayoff μ yP g) ∧
      (d.minimallyAligned ↔ ∃ θ ∈ Ioo (0 : ℝ) 1,
        0 < d.backwardBias θ ∧ d.forwardBias θ < 0) ∧
      (d.conditionalAlignment ↔ minimalAlignmentByConditionalMeans μ yP α β) ∧
      (d.thresholdOptimal ↔ ∃ l u : ℝ, α < l ∧ l < u ∧ u < α + β ∧
        optimalDelegationSet μ yP vA α β d.delegationSet (Icc l u))} :=
  ⟨{ delegationSet := fun D => D.Nonempty ∧ IsCompact D ∧ D ⊆ Icc yLower yUpper
    , uninformedBenchmark := uninformedDecision μ yP
    , bestUninformedDecision := fun y => bestUninformedDecision μ yP (Icc yLower yUpper) y
    , backwardBias := fun θ =>
        priorCDF μ θ * (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Iic θ))
    , forwardBias := fun θ =>
        (1 - priorCDF μ θ) *
          (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Ici θ))
    , valuable := ∃ (D : Set ℝ) (g : ℝ → ℝ),
        (D.Nonempty ∧ IsCompact D ∧ D ⊆ Icc yLower yUpper) ∧
          (∃ a ∈ D, ∃ b ∈ D, a ≠ b) ∧ delegationResponse μ yP vA α β D g ∧
            delegationPayoff μ yP (fun _ => uninformedDecision μ yP) < delegationPayoff μ yP g
    , minimallyAligned := ∃ θ ∈ Ioo (0 : ℝ) 1,
        0 < priorCDF μ θ * (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Iic θ)) ∧
          (1 - priorCDF μ θ) *
            (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Ici θ)) < 0
    , conditionalAlignment := minimalAlignmentByConditionalMeans μ yP α β
    , thresholdOptimal := ∃ l u : ℝ, α < l ∧ l < u ∧ u < α + β ∧
        optimalDelegationSet μ yP vA α β
          (fun D => D.Nonempty ∧ IsCompact D ∧ D ⊆ Icc yLower yUpper) (Icc l u)}
  , fun D => Iff.rfl, rfl, fun y => Iff.rfl, fun θ _ => rfl, fun θ _ => rfl,
      Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

end Economics
