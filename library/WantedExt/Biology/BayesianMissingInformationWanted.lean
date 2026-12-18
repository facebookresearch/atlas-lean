/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.InformationTheory.BayesianMissingInformation

/-!
# Bayesian estimation of controllable Markov kernels
-/

@[expose] public section

namespace WantedExt.Biology.BayesianMissingInformationWanted

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal BigOperators

/-- **The Bayesian estimate uniquely minimizes posterior expected missing information.**
For finite nonempty state and action spaces, let `Θ` be a random controllable Markov
kernel on a probability space with prior `prior`. Each row is a probability mass function.
Condition on the directly observed transition list being `d`. The observation event must
be measurable and have positive prior probability, the transition row laws must be
measurable, and every singleton of the state space is measurable; these conditions make the
conditional expectations and predictive mixtures well defined. No independence between rows
or finite-support prior is assumed.

The coordinatewise posterior mean is a valid kernel, uniquely minimizes the posterior
expectation of the unweighted sum of row divergences in bits, and its rows are the posterior
predictive next-state laws. In particular, its entries are the predictive singleton
probabilities. The minimum is finite, including when some mean entries are zero.

Source: D. Y. Little and F. T. Sommer, "Learning and exploration in action-perception loops",
Frontiers in Neural Circuits 7 (2013), 37, Sections 2.1–2.3, Eqs. 2–5, Theorem 1 and
Appendix A1, https://doi.org/10.3389/fncir.2013.00037. -/
public theorem_wanted posteriorMean_unique_minimizer {Ω A S : Type*}
    [MeasurableSpace Ω] [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (prior : Measure Ω) [IsProbabilityMeasure prior] (Θ : Ω → A → S → PMF S)
    (observed : Ω → List (A × S × S)) (d : List (A × S × S))
    (hdata : MeasurableSet {ω | observed ω = d})
    (hevidence : prior {ω | observed ω = d} ≠ 0)
    (hΘ : ∀ a s, Measurable (fun ω => (Θ ω a s).toMeasure)) :
    let posterior := prior[|{ω | observed ω = d}]
    IsProbabilityMeasure posterior ∧
    ∃ estimate : A → S → PMF S,
      (∀ a s s', (estimate a s s').toReal = ∫ ω, (Θ ω a s s').toReal ∂posterior) ∧
      expectedMissingInformation posterior Θ estimate < ∞ ∧
      (∀ Φ : A → S → PMF S,
        expectedMissingInformation posterior Θ estimate ≤
          expectedMissingInformation posterior Θ Φ ∧
        (expectedMissingInformation posterior Θ Φ =
          expectedMissingInformation posterior Θ estimate ↔ Φ = estimate)) ∧
      (∀ a s, predictiveNextState posterior Θ a s = (estimate a s).toMeasure)

end WantedExt.Biology.BayesianMissingInformationWanted
