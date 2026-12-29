/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Minimum

namespace MathlibExt.Geometry.SteinerRatio

example (x : Plane) : ∃ b, Branch.Best {x} x b ∧ b.cost x = 0 := by
  obtain ⟨b, h⟩ := Branch.exists_best {x} (by simp) x
  refine ⟨b, h, le_antisymm ?_ (b.cost_nonneg x)⟩
  simpa using h.2.2 (.tip x) trivial rfl

example (x y : Plane) : ∃ b, Branch.Best {x, y} x b :=
  Branch.exists_best _ (by simp) _

example (x y : Plane) :
    ¬(Branch.fork x (.tip y) (.tip y)).Clean := by simp [Branch.Clean, Branch.leaves]

end MathlibExt.Geometry.SteinerRatio
