/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.ExteriorCollar

namespace MathlibExt.Analysis.Complex.HadamardProduct

example : reciprocalDomain (Metric.closedBall 0 1) = Metric.ball 0 1 := by
  ext z
  by_cases hz : z = 0
  · subst z
    exact iff_of_true (reciprocalDomain.zero_mem _) (Metric.mem_ball_self zero_lt_one)
  rw [reciprocalDomain.mem_iff hz, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
    dist_zero_right, norm_inv, not_le, one_lt_inv₀ (norm_pos_iff.mpr hz)]

example : IsSimplyConnected (reciprocalDomain (Metric.closedBall 0 1)) := by
  simpa using reciprocalDomain.isSimplyConnected zero_lt_one (show (1 : ℝ) < 2 by norm_num)
    (f := id) differentiableOn_id (Set.injOn_id _) rfl

end MathlibExt.Analysis.Complex.HadamardProduct
