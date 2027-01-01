/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.UpperBound

/-!
Check the named bound, recover admissibility of its coefficient,
and apply it to the symmetric Bernoulli law at every positive sample size.
-/

open BerryEsseenWanted BerryEsseenModel BerryEsseenConstant

example : vanBeek1972UpperBound := vanBeek1972UpperBound_holds

example (n : ℕ+) : kolmogorovError symmetricBernoulliLaw n ≤
    7975 / 10000 / Real.sqrt (n.val : ℝ) := by
  have h := (isAdmissible_iff_value_le _).mpr vanBeek1972UpperBound_holds
  specialize h _ symmetricBernoulli_isStandardized n
  rw [symmetricBernoulli_thirdMoment, mul_one] at h
  exact h
