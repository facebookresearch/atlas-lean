/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.WeightedIdentity

/-! # Tests of the transform and derivative identities at two -/

namespace MetaMathlibExt.Robin

example : errorTransform 2 = tailMellin (fun x => cutPsi x * logWeight x) 2 :=
  weightedPsi_complex (by norm_num)

example : deriv (deriv errorTransform) 2 + deriv (tailMellin cutPsi) 2 = tailMellin cutPsi 2 := by
  rw [errorTransform_second (by norm_num), sub_add_cancel]

end MetaMathlibExt.Robin
