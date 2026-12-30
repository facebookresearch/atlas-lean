/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.SupportChord

/-! # A constant curve with constant upper supports -/

namespace MathlibExt.Geometry.TorusCollapse

example (a : ℝ) (ha : 0 < a) :
    (0 : ℝ) ≤ 0 + deriv (fun _ : ℝ => (0 : ℝ)) 0 + a := by
  apply support_chord (f := fun _ => 0) continuousOn_const _ (differentiableAt_const 0) rfl
    (fun _ => le_rfl)
  exact fun _ _ => ⟨fun _ => 0, contDiff_const, fun _ => le_rfl, rfl, by simp [ha]⟩

end MathlibExt.Geometry.TorusCollapse
