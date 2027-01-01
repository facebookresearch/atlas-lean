/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Mesh

/-! # A one-step mesh and a reversed estimate with zero error -/

namespace MathlibExt.Geometry.TorusCollapse

example (t : ℝ) : slot 1 t = 0 := by simp [slot]

example (Z : ℕ → ℝ) (h : Z 1 = Z 0 + 3) :
    ‖Z 0 - Z 1 - (stamp 1 0 - stamp 1 1) • (3 : ℝ)‖ ≤ 0 * |stamp 1 0 - stamp 1 1| := by
  apply mesh_error (by decide)
  intro k hk hk'
  have : k = 0 := by omega
  simp [this, h]

end MathlibExt.Geometry.TorusCollapse
