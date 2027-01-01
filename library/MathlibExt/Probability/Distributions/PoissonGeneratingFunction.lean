/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.ProbabilityGeneratingFunction

/-! # The generating function of a Poisson count -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MathlibExt.Probability

/-- For a Poisson count of mean `r ≥ 0` and any real argument `x`, including arguments outside
the unit interval, the probability generating function is `exp (r (x - 1))`.

Sources: W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I,
3rd edition, chapter XI (generating functions). -/
theorem pgf_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    pgf id (poissonMeasure r) x = exp (r * (x - 1)) := by
  rw [pgf, integral_poissonMeasure]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * x)).mul_left (exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h.tsum_eq using 1
  · apply tsum_congr
    intro n
    simp only [id_eq, smul_eq_mul, mul_pow]
    ring
  · congr 1
    ring

end MathlibExt.Probability
