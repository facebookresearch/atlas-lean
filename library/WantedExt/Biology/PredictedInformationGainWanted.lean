/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.InformationTheory.BayesianMissingInformation
public import Mathlib.Probability.Independence.Basic

/-! # Predicted information gain of an action -/

@[expose] public section

namespace WantedExt.Biology.PredictedInformationGainWanted

open MeasureTheory ProbabilityTheory InformationTheory
open WantedExt.Biology.BayesianMissingInformationWanted
open scoped ENNReal BigOperators

open Classical in
/-- Bayesian conditioning on one transition: multiply the current posterior by the
transition likelihood and divide by its posterior predictive probability. For an impossible
outcome the unchanged posterior is an arbitrary fallback. -/
noncomputable def posteriorAfterTransition {Ω A S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (μ : Measure Ω) (Θ : Ω → A → S → PMF S)
    (a : A) (s y : S) : Measure Ω :=
  let p := predictiveNextState μ Θ a s {y}
  if p = 0 then μ else p⁻¹ • μ.withDensity (fun ω => Θ ω a s y)

open Classical in
/-- Signed reduction in missing information, in bits. The difference is taken in `ℝ`
only when both costs are finite; otherwise the value is set to zero. The theorem below
ensures that this fallback occurs only on a null set under each outcome-weighted law. -/
noncomputable def informationGain {A S : Type*} [Fintype A] [Fintype S]
    (Θ estimate updated : A → S → PMF S) : ℝ :=
  if missingInformation Θ estimate < ∞ ∧ missingInformation Θ updated < ∞ then
    (missingInformation Θ estimate).toReal - (missingInformation Θ updated).toReal
  else 0

/-- Expected information gain of action `a` at state `s`. The kernel is drawn from `μ`
and, conditional on that kernel, the outcome `y` has probability `Θ ω a s y`.
Thus the kernel and the imagined observation retain their Bayesian dependence. -/
noncomputable def predictedInformationGain {Ω A S : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype S] (μ : Measure Ω) (Θ : Ω → A → S → PMF S)
    (estimate : A → S → PMF S) (updated : S → A → S → PMF S) (a : A) (s : S) : ℝ :=
  ∫ ω, ∑ y, (Θ ω a s y).toReal * informationGain (Θ ω) estimate (updated y) ∂μ

/-- **Predicted information gain.** On finite nonempty action and state spaces, let `μ`
be the posterior law of an unknown controllable Markov kernel after the transition data.
Assume its rows are measurable and independent under this posterior. This is the product
posterior condition obtained from independent prior rows and transition likelihoods; it
is imposed after conditioning, since arbitrary conditioning need not preserve independence.
Let `estimate` be the posterior mean and, for each possible outcome, let `updated` be the
mean under the posterior reweighted by that transition's likelihood. For an impossible
outcome use `estimate` as the updated model.

Only the observed row changes. Almost everywhere under the outcome-weighted law, both
missing-information costs are finite and their signed difference is the true row's
logarithmic gain. Its joint expectation is finite and equals the current predictive average
of the KL divergence of the updated row relative to the current row. These divergences are
finite and the expectation is nonnegative. All information is measured in bits, dividing
Mathlib's natural-logarithm KL divergence by `Real.log 2`. The finiteness and null-set clauses
make the real-valued formulation valid even when some predictive entries vanish.

Source: D. Y. Little and F. T. Sommer, "Learning and exploration in action-perception loops",
Frontiers in Neural Circuits 7 (2013), 37, Section 3.1, Eqs. 6–7, Theorem 2 and Appendix A3,
https://doi.org/10.3389/fncir.2013.00037. -/
public theorem_wanted predictedInformationGain_eq_sum_klDiv {Ω A S : Type*}
    [MeasurableSpace Ω] [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Θ : Ω → A → S → PMF S)
    (hΘ : ∀ b r, Measurable (fun ω => (Θ ω b r).toMeasure))
    (hindep : iIndepFun
      (fun (i : A × S) ω => fun t => (Θ ω i.1 i.2 t).toReal) μ)
    (estimate : A → S → PMF S)
    (hmean : ∀ b r t, (estimate b r t).toReal = ∫ ω, (Θ ω b r t).toReal ∂μ)
    (a : A) (s : S) (updated : S → A → S → PMF S)
    (hupdated : ∀ y, estimate a s y ≠ 0 → ∀ b r t,
      (updated y b r t).toReal =
        ∫ ω, (Θ ω b r t).toReal ∂posteriorAfterTransition μ Θ a s y)
    (hzero : ∀ y, estimate a s y = 0 → updated y = estimate) :
    expectedMissingInformation μ Θ estimate < ∞ ∧
    (∀ y, estimate a s y ≠ 0 →
      IsProbabilityMeasure (posteriorAfterTransition μ Θ a s y) ∧
      (∀ b r, (b, r) ≠ (a, s) → updated y b r = estimate b r) ∧
      (∀ᵐ ω ∂μ.withDensity (fun ω => Θ ω a s y),
        missingInformation (Θ ω) estimate < ∞ ∧
        missingInformation (Θ ω) (updated y) < ∞ ∧
        informationGain (Θ ω) estimate (updated y) =
          ∑ t, (Θ ω a s t).toReal *
            Real.logb 2 ((updated y a s t).toReal / (estimate a s t).toReal))) ∧
    Integrable
      (fun ω => ∑ y, (Θ ω a s y).toReal * informationGain (Θ ω) estimate (updated y)) μ ∧
    (∀ y, klDiv (updated y a s).toMeasure (estimate a s).toMeasure < ∞) ∧
    predictedInformationGain μ Θ estimate updated a s =
      ∑ y, (estimate a s y).toReal *
        ((klDiv (updated y a s).toMeasure (estimate a s).toMeasure).toReal / Real.log 2) ∧
    0 ≤ predictedInformationGain μ Θ estimate updated a s

end WantedExt.Biology.PredictedInformationGainWanted
