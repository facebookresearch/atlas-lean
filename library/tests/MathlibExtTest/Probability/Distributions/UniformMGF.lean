/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.UniformMGF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the moment-generating function of a uniform law

* The moment-generating function of the uniform law on `[0, 1]` at `t = 1` is `e - 1`.
* On `[-1, 1]` it is `sinh t / t`, which at `t = 2` is `sinh 2 / 2`.
-/

open MeasureTheory ProbabilityTheory Set
open MeasureTheory.pdf

namespace MathlibExtTest.Probability.Distributions.UniformMGF

example : mgf (id : ℝ → ℝ) (volume[|Icc (0 : ℝ) 1]) 1 = Real.exp 1 - 1 := by
  rw [IsUniform.mgf_of_Icc (by norm_num) IsUniform.cond one_ne_zero]
  simp

example : mgf (id : ℝ → ℝ) (volume[|Icc (-1 : ℝ) 1]) 2 = Real.sinh 2 / 2 :=
  IsUniform.mgf_of_Icc_neg_one_one IsUniform.cond two_ne_zero

end MathlibExtTest.Probability.Distributions.UniformMGF
