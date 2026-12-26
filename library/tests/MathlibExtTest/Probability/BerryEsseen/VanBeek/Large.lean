/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Large
import MathlibExt.Probability.BerryEsseenConstant

/-!
Test the closed left tail at the negative atom of the symmetric
Bernoulli law and the large-ratio bound at sample size one.
-/

namespace BerryEsseen.VanBeek

open ProbabilityTheory BerryEsseenModel BerryEsseenConstant

example : cdf symmetricBernoulliLaw (-1) ≤ (1 / 2 : ℝ) := by
  convert left_tail symmetricBernoulli_isStandardized (x := 1) zero_le_one using 1
  norm_num

example : kolmogorovError symmetricBernoulliLaw 1 ≤ 7975 / 10000 := by
  have h : 7 / 10 ≤ thirdMoment symmetricBernoulliLaw / Real.sqrt ((1 : ℕ+).val : ℝ) := by
    norm_num [symmetricBernoulli_thirdMoment]
  simpa [symmetricBernoulli_thirdMoment] using
    error_large (n := 1) symmetricBernoulli_isStandardized h

end BerryEsseen.VanBeek
