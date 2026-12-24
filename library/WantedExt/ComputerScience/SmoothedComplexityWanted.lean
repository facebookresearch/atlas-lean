/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.SmoothedComplexity
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Vanishing noise in smoothed complexity

These are the limit and counterexample claims of the ATLAS roadmap page *Smoothed complexity*,
using the fixed-scale model of `gaussianSmoothedCost`. They are not attributed here to the
background reference for smoothed analysis.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Cslib.Algorithms.Lean.SmoothedComplexity

variable {ι : Type*} [Fintype ι]

/-- **Zero-noise limit.** The ATLAS roadmap states that for a continuous nonnegative cost bounded
on the whole space by a polynomial in the norm, the supremum of the expected costs under standard
Gaussian perturbations of scale `σ` tends to the worst-case cost as `σ` tends to zero. Both
suprema range over the closed unit ball. -/
theorem_wanted tendsto_gaussianSmoothedCost_zero {c : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hc : Continuous c) (hgrowth : ∃ p : Polynomial ℝ≥0, ∀ x, c x ≤ ↑(p.eval ‖x‖₊)) :
    Tendsto (gaussianSmoothedCost c) (𝓝 0) (𝓝 (worstCaseCost c))

/-- **Null spike.** The ATLAS roadmap gives a spike as a counterexample without continuity.
For the unit spike on a measurable Lebesgue-null set meeting the closed unit ball, the claim is
that the cost is measurable and bounded by one, its worst case is one, but at every positive
noise scale the expectation at each center and the smoothed cost are zero, so convergence to
the worst case fails as the scale decreases to zero. -/
theorem_wanted gaussianSmoothedCost_null_spike (s : Set (EuclideanSpace ℝ ι))
    (hs : MeasurableSet s) (hnull : volume s = 0) (hball : ∃ x ∈ s, ‖x‖ ≤ 1) :
    let c := s.indicator (fun _ ↦ (1 : ℝ≥0∞))
    Measurable c ∧ (∀ x, c x ≤ 1) ∧ worstCaseCost c = 1 ∧
      (∀ σ : ℝ, 0 < σ → (∀ x, gaussianExpectedCost c σ x = 0) ∧ gaussianSmoothedCost c σ = 0) ∧
      ¬ Tendsto (gaussianSmoothedCost c) (𝓝[>] 0) (𝓝 (worstCaseCost c))

/-- **Exponential of the fourth power.** The ATLAS roadmap gives `exp (‖x‖ ^ 4)` as a
counterexample without the polynomial growth bound. In positive dimension the claim is that
this continuous cost has finite worst case on the closed unit ball, yet at every positive
noise scale its expectation at each center and its smoothed cost are infinite, so convergence
to the worst case fails as the scale decreases to zero. -/
theorem_wanted gaussianSmoothedCost_exp_norm_pow_four (ι : Type*) [Fintype ι] [Nonempty ι] :
    let c := fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (Real.exp (‖x‖ ^ 4))
    Continuous c ∧ worstCaseCost c < ∞ ∧
      (∀ σ : ℝ, 0 < σ → (∀ x, gaussianExpectedCost c σ x = ∞) ∧ gaussianSmoothedCost c σ = ∞) ∧
      ¬ Tendsto (gaussianSmoothedCost c) (𝓝[>] 0) (𝓝 (worstCaseCost c))

end Cslib.Algorithms.Lean.SmoothedComplexity
