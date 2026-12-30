/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Endpoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The signed endpoint condition at equality -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

-- With h = -1 and S = 2 the left endpoint contribution is exactly one when l = 1.
example (x : ℝ) (hx : 1 ≤ x) (hx2 : x ≤ 2) : x - 1 ≤ 512 := by
  have he := endpoint_bound (l := 1) (x := x) (H := 1) (S := 2) (L := fun t => t - 1)
    (p := fun _ => 0) (h := fun _ => -1)
    le_rfl (by linarith) hx2 zero_le_one (by norm_num)
    (by
      intro t _
      refine ⟨0, 0, ?_, hasDerivAt_const _ _, ?_, ?_⟩
      · simpa using (hasDerivAt_id' t).sub_const 1
      · simpa using hasDerivAt_const t (0 : ℝ)
      · norm_num
        apply le_trans (by norm_num : (-1 : ℝ) ≤ 0)
        positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using he

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
