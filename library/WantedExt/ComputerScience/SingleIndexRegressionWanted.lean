/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace WantedExt.ComputerScience.SingleIndexRegression

theorem overlap_mem_Icc (d : ℕ) (signal θ : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    inner ℝ (θ : EuclideanSpace ℝ (Fin d)) (signal : EuclideanSpace ℝ (Fin d)) ∈
      Set.Icc (-1) 1 := by
  have h := abs_real_inner_le_norm (θ : EuclideanSpace ℝ (Fin d))
    (signal : EuclideanSpace ℝ (Fin d))
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  have hs : ‖(signal : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using signal.property
  rw [hθ, hs, one_mul] at h
  exact abs_le.mp h

structure SingleIndexRegressionData (d : ℕ) (Ω : Type*) where
  signal : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  link : ℝ → ℝ
  noiseVariance : ℝ
  covariate : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  noise : ℕ → Ω → ℝ
  response : ℕ → Ω → ℝ
  overlap : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ
  populationLoss : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ

/-- The **single-index regression model** is the predicate on data with dimension `d ≥ 1`,
unit signal `θ*`, a measurable link `φ ∈ L²(N(0, 1))`, and i.i.d. observations `(xᵢ, yᵢ)`
indexed by `ℕ` on a probability space `(Ω, μ)`. Each `xᵢ` has law `N(0, I_d)` and
`yᵢ = φ(⟨xᵢ, θ*⟩) + εᵢ` almost surely. Each noise `εᵢ` is square-integrable, independent
of `xᵢ`, and has mean zero and variance `σ² ≥ 0`. For every unit candidate `θ`, the
overlap is `m(θ) = ⟨θ, θ*⟩`, and the population loss is
`L(θ) = (1/2) E[(φ(⟨x₀, θ⟩) - y₀)²]`, using the common observation law and the existing
expected-risk definition. The range `m(θ) ∈ [-1, 1]` follows from `overlap_mem_Icc`;
it is not an additional model condition. This specifies a predicate, without requiring
that every probability space support such observations.

Source: G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent
on non-convex losses from high-dimensional inference*, JMLR 22(106) (2021), 1–51,
Section 1, https://jmlr.org/papers/v22/20-1288.html. -/
def_wanted singleIndexRegressionModel (d : ℕ) (hd : 1 ≤ d)
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    {isModel : SingleIndexRegressionData d Ω → Prop //
      ∀ data, isModel data ↔
        Measurable data.link ∧
        MemLp data.link 2 (gaussianReal 0 1) ∧
        0 ≤ data.noiseVariance ∧
        (∀ i, HasLaw (data.covariate i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ) ∧
        iIndepFun (fun i ω => (data.covariate i ω, data.response i ω)) μ ∧
        (∀ i, IdentDistrib (fun ω => (data.covariate i ω, data.response i ω))
          (fun ω => (data.covariate 0 ω, data.response 0 ω)) μ μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, data.response i ω =
          data.link (inner ℝ (data.covariate i ω)
            (data.signal : EuclideanSpace ℝ (Fin d))) + data.noise i ω) ∧
        (∀ i, MemLp (data.noise i) 2 μ) ∧
        (∀ i, μ[data.noise i] = 0) ∧
        (∀ i, variance (data.noise i) μ = data.noiseVariance) ∧
        (∀ i, IndepFun (data.noise i) (data.covariate i) μ) ∧
        (∀ θ, data.overlap θ = inner ℝ (θ : EuclideanSpace ℝ (Fin d))
          (data.signal : EuclideanSpace ℝ (Fin d))) ∧
        (∀ θ, data.populationLoss θ =
          CSLibExt.MachineLearning.GeneralizationBounds.risk
            (fun (θ : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ω =>
              (1 / 2 : ℝ) * (data.link (inner ℝ (data.covariate 0 ω)
                (θ : EuclideanSpace ℝ (Fin d))) - data.response 0 ω) ^ 2) μ θ)}

end WantedExt.ComputerScience.SingleIndexRegression
