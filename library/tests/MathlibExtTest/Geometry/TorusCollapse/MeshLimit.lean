/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.MeshLimit

/-! # Constant states for the zero equation on a nonempty mesh -/

namespace MathlibExt.Geometry.TorusCollapse

example (n : ℕ) (a : ℝ) : Scheme (fun _ _ => 0) 0 (fun _ => a) (n + 1) where
  pos := by omega
  bounded := by simp
  step := by simp

end MathlibExt.Geometry.TorusCollapse
