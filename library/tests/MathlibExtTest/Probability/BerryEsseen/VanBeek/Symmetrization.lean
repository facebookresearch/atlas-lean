/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Symmetrization
import MathlibExt.Probability.BerryEsseenConstant

/-!
For symmetric Bernoulli input the third absolute moment is one.
At frequency minus one, the quadratic and constant terms cancel.
-/

namespace BerryEsseen.VanBeek

open MeasureTheory BerryEsseenConstant

example : ‖charFun symmetricBernoulliLaw (-1)‖ ^ 2 ≤ 2 / 5 := by
  have h := char_sq_le symmetricBernoulli_isStandardized (-1)
  rw [symmetricBernoulli_thirdMoment] at h
  norm_num at h ⊢
  exact h

end BerryEsseen.VanBeek
