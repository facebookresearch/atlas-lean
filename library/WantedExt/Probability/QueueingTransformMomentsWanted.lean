/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import MathlibExt.Probability.ProbabilityGeneratingFunction

/-!
# Moments from generating functions and Laplace–Stieltjes transforms

The probability generating function is `MathlibExt.Probability.pgf`. Its values at zero
and one and its independent-sum rule are already available through `pgf_zero`, `pgf_one`,
and `pgf_add_of_indepFun`. The Laplace–Stieltjes transform is the moment-generating function
at the negated argument. Its normalization at zero is `ProbabilityTheory.mgf_zero`, and its
sum and convex-mixture rules use `IndepFun.mgf_add`, `mgf_add_measure`, and `mgf_smul_measure`.
-/

namespace WantedExt.Probability.QueueingTransformMomentsWanted

open Filter MathlibExt.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- For a measurable natural-valued random variable, the $k$th interior derivative of its
probability generating function tends from the left at one to the $k$th falling-factorial
moment. For a nonnegative measurable real random variable, the $k$th interior derivative
of its Laplace–Stieltjes transform, multiplied by $(-1)^k$, tends from the right at zero
to its $k$th raw moment. Interior differentiability at every order is included. The limits
are in the extended reals, using the actual real derivatives rather than clipping negative
values. The moments are nonnegative integrals embedded in the extended reals, so an infinite
moment is not assigned a finite derivative at an endpoint.

On the convergence domain $|z| \le 1$, the generating function under a convex mixture of
probability measures is the same convex mixture of the two generating functions. This
models mixture of laws, not selection that can depend on the sampled value.

Source: I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf),
March 26, 2015, §§2.2–2.3, pp. 11–12. The one-sided limits make explicit the endpoint
interpretation, including infinite moments, rather than asserting finite derivatives at
the endpoints. This declaration states the remaining assertions without proving them. -/
public theorem_wanted queueing_transform_moment_limits {Ω : Type*} [MeasurableSpace Ω] :
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ), Measurable X → ∀ k : ℕ,
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv k (pgf X μ)) s) ∧
      Tendsto (fun s => ((iteratedDeriv k (pgf X μ) s : ℝ) : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 ((∫⁻ ω, ((X ω).descFactorial k : ℝ≥0∞) ∂μ) : EReal))) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ),
      Measurable X → (∀ᵐ ω ∂μ, 0 ≤ X ω) → ∀ k : ℕ,
      let lst := fun s : ℝ => mgf X μ (-s)
      (∀ s > 0, DifferentiableAt ℝ (iteratedDeriv k lst) s) ∧
      Tendsto (fun s => (((-1 : ℝ) ^ k * iteratedDeriv k lst s : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫⁻ ω, (ENNReal.ofReal (X ω)) ^ k ∂μ) : EReal))) ∧
    (∀ (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (X : Ω → ℕ), Measurable X → ∀ (q : ℝ≥0) (z : ℝ), q ≤ 1 → |z| ≤ 1 →
      let r : ℝ≥0 := 1 - q
      pgf X ((q : ℝ≥0∞) • μ + (r : ℝ≥0∞) • ν) z =
        (q : ℝ) * pgf X μ z + (r : ℝ) * pgf X ν z)

end WantedExt.Probability.QueueingTransformMomentsWanted
