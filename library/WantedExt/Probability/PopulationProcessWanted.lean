/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.ConditionalProbability

/-!
# Failure of almost sure convergence under conditioning on small size alone

The target is a counterexample to replacing convergence in probability by almost
sure convergence without a bound conditional on earlier visit counts.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.PopulationProcess

/-- There is a probability space carrying nonnegative random variables $X_n$, indexed from
zero and absorbing at zero, with the following properties. For each real $m\ge1$, the
probability of ever hitting zero given $0<X_n\le m$ has a positive lower bound independent
of $n$ whenever the conditioning event has positive probability. Yet it is not almost sure
that the sizes tend to zero or tend to infinity.

Source: [Mike Steel, *Reflections on the extinction-explosion dichotomy*
(§3, Example 2)][steel2014extinction] (not read; unverified). -/
theorem_wanted exists_not_ae_tendsto_zero_or_atTop :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ≥0), (∀ n, Measurable (X n)) ∧
      (∀ ω i j, i ≤ j → X i ω = 0 → X j ω = 0) ∧
      (∀ m : ℝ≥0, 1 ≤ m → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n, 0 < μ {ω | X n ω ∈ Ioc 0 m} →
        (δ : ℝ≥0∞) ≤ μ[⋃ r, {ω | X r ω = 0} | {ω | X n ω ∈ Ioc 0 m}]) ∧
      ¬(∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) ∨ Tendsto (fun n => X n ω) atTop atTop)

end ProbabilityTheory.PopulationProcess
