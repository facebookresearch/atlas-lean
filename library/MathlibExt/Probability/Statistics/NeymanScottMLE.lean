/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NeymanScott
public import MathlibExt.Probability.Statistics.NeymanScottConsistency

import Mathlib.Tactic.Ring

/-! # The Neyman–Scott joint variance estimate and the difference-based estimate

The joint maximum-likelihood variance formula is half the difference-based estimate. With
independent Gaussian pairs, this gives a downward bias and an almost-sure limit equal to half
the true variance.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.NeymanScott

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open WantedExt.Probability.Statistics.NeymanScottWanted (mleVariance)

/-- For any finite paired sample, the joint likelihood variance formula is half the
corresponding difference-based variance estimate. For the empty sample both formulas are zero
by totalized division. -/
theorem mleVariance_eq_conditionalVariance_div_two {n : ℕ} (y : Fin n → Fin 2 → ℝ) :
    mleVariance y = conditionalVariance y / 2 := by
  rw [mleVariance, conditionalVariance, div_div]
  congr 1
  ring

/-- **Inconsistency of the maximum-likelihood variance.** Let `μ` be a probability measure and
`y i t`, `i ∈ ℕ`, `t ∈ {0, 1}`, independent real random variables with Gaussian mean `α_i` and
common variance `σ² > 0`. Then the joint maximum-likelihood variance estimate has expectation
`σ² / 2` for every nonempty sample and converges to `σ² / 2` almost surely.

The expectation is the two-observation case of R. Koenker, *Incidental Parameters and Dynamic Bias
in Panel Data*, Economics 508, Lecture 18 (Fall 2012), p. 1. The almost-sure limit follows from
`conditionalVariance_consistent` and the pointwise factor of two. -/
theorem mleVariance_inconsistent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (α : ℕ → ℝ) (σsq : ℝ≥0) (hσ : 0 < σsq) (y : ℕ → Fin 2 → Ω → ℝ)
    (hind : iIndepFun (fun p : ℕ × Fin 2 => y p.1 p.2) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (α i) σsq) :
    (∀ n : ℕ, 0 < n →
      ∫ ω, mleVariance (fun (i : Fin n) t => y i t ω) ∂μ = (σsq : ℝ) / 2) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => mleVariance (fun (i : Fin n) t => y i t ω)) atTop
        (𝓝 ((σsq : ℝ) / 2)) := by
  constructor
  · intro n hn
    have hpair (i : Fin n) : IndepFun (y i 0) (y i 1) μ :=
      hind.indepFun (i := ((i : ℕ), 0)) (j := ((i : ℕ), 1)) (by simp)
    simp_rw [mleVariance_eq_conditionalVariance_div_two]
    rw [integral_div, integral_conditionalVariance μ hn (fun i => α i) σsq hσ
      (fun i t => y i t) hpair (fun i t => hlaw i t)]
  · filter_upwards [conditionalVariance_consistent μ α σsq hσ y hind hlaw] with ω hω
    simpa only [mleVariance_eq_conditionalVariance_div_two] using hω.div_const 2

end MathlibExt.Probability.Statistics.NeymanScott
