/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.IntervalGap

/-! # The gap is positive also for a lift in dimension zero -/

namespace MathlibExt.Geometry.TorusCollapse

example {M : Type} [MetricSpace M] [CompactSpace M] [Nonempty M] (B : Lift 0 M)
    {L : ℝ} [Fact (0 ≤ L)] (hL : 0 < L) :
    0 < GromovHausdorff.ghDist M (Set.Icc (0 : ℝ) L) := by
  obtain ⟨_, h, hd⟩ := interval_gap 0 hL
  exact h.trans_le (hd M B)

end MathlibExt.Geometry.TorusCollapse
