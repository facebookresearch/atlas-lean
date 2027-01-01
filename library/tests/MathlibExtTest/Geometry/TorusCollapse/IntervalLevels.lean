/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.IntervalLevels
import Mathlib.Tactic.Linarith

/-! # Two distinct points when the interval length exceeds twice the error -/

namespace MathlibExt.Geometry.TorusCollapse

example {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {L δ : ℝ} [Fact (0 ≤ L)] (hl : 2 * δ < L)
    (hd : GromovHausdorff.ghDist M (Set.Icc (0 : ℝ) L) < δ) :
    ∃ a b : M, a ≠ b := by
  obtain ⟨a, b, h, _⟩ := interval_levels hd
  exact ⟨a, b, dist_pos.mp (by linarith)⟩

end MathlibExt.Geometry.TorusCollapse
