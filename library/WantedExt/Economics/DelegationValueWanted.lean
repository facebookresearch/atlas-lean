/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Delegation.DelegationSetsAndBiases

@[expose] public section

noncomputable section

open Set MeasureTheory Economics

namespace WantedExt.Economics.DelegationValueWanted

/-- **Delegation is valuable if and only if preferences are minimally aligned.**
In the assured-participation delegation model on states `[0, 1]`, let the admissible decision
interval `Y = [yLower, yUpper]` contain the principal's and agent's preferred-decision ranges.
The prior `μ` has strictly positive, absolutely continuous density `f`; the principal has
quadratic utility around a continuous preferred decision `yP`; and the agent's preferred
decision is `yA(θ) = α + βθ`, with `β > 0`, while their utility is symmetric and strictly
decreasing in nonnegative deviation from `yA(θ)`.

For `θ ∈ (0, 1)`, write `T(θ)` and `S(θ)` for the backward and forward biases in
`delegationSetsBackwardBiasAndForwardBias`. Formalizing the source's assumption that `Y` is
large, whenever `T(θ) > 0 > S(θ)`, assume that the two symmetric witness decisions
`yA(θ) ± (T(θ) - S(θ))` belong to `Y`. Then some nontrivial compact delegation set has an
admissible response whose expected principal payoff strictly exceeds the payoff from always
choosing the uninformed benchmark decision if and only if `T(θ) > 0 > S(θ)` for some `θ ∈ (0, 1)`.

Source: [R. Alonso and N. Matouschek, *Optimal delegation*
(§5.1, Proposition 1)][alonso2008optimalDelegation]. -/
theorem_wanted delegationValuable_iff_minimallyAligned
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f yP : ℝ → ℝ)
    (vA : ℝ → ℝ → ℝ) (α β yLower yUpper : ℝ)
    (hβ : 0 < β) (hY : yLower ≤ yUpper)
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hfPositive : ∀ θ ∈ Icc (0 : ℝ) 1, 0 < f θ)
    (hμ : μ = (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun θ => ENNReal.ofReal (f θ)))
    (hyP : ContinuousOn yP (Icc (0 : ℝ) 1))
    (hyPRange : ∀ θ ∈ Icc (0 : ℝ) 1, yP θ ∈ Icc yLower yUpper)
    (hyARange : ∀ θ ∈ Icc (0 : ℝ) 1,
      agentPreferredDecision α β θ ∈ Icc yLower yUpper)
    (hvA : ∀ θ ∈ Icc (0 : ℝ) 1,
      StrictAntiOn (fun t => vA t θ) (Ici (0 : ℝ)) ∧ ∀ t : ℝ, vA (-t) θ = vA t θ)
    (hYLarge : ∀ θ ∈ Ioo (0 : ℝ) 1,
      let T := priorCDF μ θ *
        (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Iic θ))
      let S := (1 - priorCDF μ θ) *
        (agentPreferredDecision α β θ - conditionalPrincipalMean μ yP (Ici θ))
      0 < T → S < 0 →
        agentPreferredDecision α β θ - (T - S) ∈ Icc yLower yUpper ∧
          agentPreferredDecision α β θ + (T - S) ∈ Icc yLower yUpper) :
    let d := (delegationSetsBackwardBiasAndForwardBias μ f yP vA α β yLower yUpper
      hβ hY hf hfPositive hμ hyP hyPRange hyARange hvA).1
    d.valuable ↔ d.minimallyAligned

end WantedExt.Economics.DelegationValueWanted
