/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MetaAnalysis
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-! # Maximum-likelihood combination of independent Gaussian cues -/

@[expose] public section

namespace WantedExt.Biology.GaussianCueCombinationWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis

/-- Maximum-likelihood combination of independent Gaussian cues. On a probability space,
let `n ≥ 1`, let `S` be the true environmental parameter, and let the independent errors
`ε i` have laws `N(0, σ i ^ 2)` with `σ i > 0`. Set `X i = S + ε i`, use the normalized
inverse-variance weights, and form their weighted estimate. For each observation outcome,
this estimate uniquely maximizes the product of the Gaussian densities over all real
candidate parameters. It is unbiased and Gaussian with variance `(∑ i, (σ i ^ 2)⁻¹)⁻¹`.
For `n ≥ 2`, this variance is strictly smaller than every cue variance; for two distinct
cues `V` and `H` when `n = 2`, it equals
`σ V ^ 2 * σ H ^ 2 / (σ V ^ 2 + σ H ^ 2)`. Every real coefficient vector summing to one
gives an unbiased linear estimate with variance at least that of this estimate.
`HasLaw` includes almost-everywhere measurability; the second parameter of `gaussianReal`
and `gaussianPDFReal` is the nonnegative variance.

Source: M. O. Ernst and M. S. Banks, "Humans integrate visual and haptic information in a
statistically optimal fashion", Nature 415 (2002), 429–433,
https://doi.org/10.1038/415429a, Equations 1–3, pp. 429–430, and the lowest-variance
property on p. 430. -/
public theorem_wanted maximum_likelihood_gaussian_cue_combination
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (S : ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i)
    (ε : Fin n → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (ε i) (gaussianReal 0 (Real.toNNReal (σ i ^ 2))) P)
    (hind : iIndepFun ε P) :
    let X : Fin n → Ω → ℝ := fun i ω => S + ε i ω
    let w := inverseVarianceWeights (fun i => σ i ^ 2)
    let estimate : Ω → ℝ := fun ω => ∑ i, w i * X i ω
    let combinedVariance : ℝ := (∑ i, (σ i ^ 2)⁻¹)⁻¹
    let likelihood : (Fin n → ℝ) → ℝ → ℝ :=
      fun x s => ∏ i, gaussianPDFReal s (Real.toNNReal (σ i ^ 2)) (x i)
    (∀ ω s,
      likelihood (fun i => X i ω) s ≤ likelihood (fun i => X i ω) (estimate ω) ∧
      (likelihood (fun i => X i ω) s = likelihood (fun i => X i ω) (estimate ω) ↔
        s = estimate ω)) ∧
    (∫ ω, estimate ω ∂P) = S ∧
    HasLaw estimate (gaussianReal S (Real.toNNReal combinedVariance)) P ∧
    Var[estimate; P] = combinedVariance ∧
    (2 ≤ n → ∀ i, combinedVariance < σ i ^ 2) ∧
    (n = 2 → ∀ V H : Fin n, V ≠ H →
      combinedVariance = (σ V ^ 2 * σ H ^ 2) / (σ V ^ 2 + σ H ^ 2)) ∧
    (∀ a : Fin n → ℝ, (∑ i, a i) = 1 →
      let linearEstimate : Ω → ℝ := fun ω => ∑ i, a i * X i ω
      (∫ ω, linearEstimate ω ∂P) = S ∧ Var[estimate; P] ≤ Var[linearEstimate; P])

end WantedExt.Biology.GaussianCueCombinationWanted
