/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Envelope
import MathlibExt.Probability.BerryEsseenConstant

/-!
Five normalized Bernoulli terms have standardized ratio `1/√5`
in the range of the estimate. Test the middle frequency.
-/

namespace BerryEsseen.VanBeek

open BerryEsseenModel BerryEsseenConstant
open scoped Real

example : kernel (1 / 2) *
    (charError (normalizedLaw symmetricBernoulliLaw 5) (5 / (2 * (1 / √5)) * (1 / 2)) /
      (1 / 2 * (1 / √5))) ≤ envelope (1 / √5) (1 / 2) := by
  apply scaled_error_le symmetricBernoulli_isStandardized
  · rw [symmetricBernoulli_thirdMoment]
    norm_num
  · have hr : (2 : ℝ) ≤ √5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_iff₀ (by positivity)]
    linarith
  · norm_num
  norm_num

end BerryEsseen.VanBeek
