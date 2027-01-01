/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.TailIntegral

/-! # Cancellation of the two tail integrals at exponent two -/

namespace MetaMathlibExt.Robin

example : HasTailIntegral (fun x => Real.log x - 1) 2 0 := by
  exact ((HasTailIntegral.log (s := 2) (by norm_num)).sub
    (.constant (by norm_num) 1)).congr (fun _ _ => rfl) (by norm_num)

end MetaMathlibExt.Robin
