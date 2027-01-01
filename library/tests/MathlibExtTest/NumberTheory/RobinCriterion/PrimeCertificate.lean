/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PrimeCertificate

/-! # The bounded prime test and early termination at an invalid entry -/

namespace MetaMathlibExt.Robin

example : smallPrime 1609 = true ∧ smallPrime (37 * 37) = false ∧ smallPrime 1681 = false := by
  decide +kernel

example : lowerSum 30 40 [41, 41, 43] = 480000000 / 41 ^ 2 := by
  decide +kernel

end MetaMathlibExt.Robin
