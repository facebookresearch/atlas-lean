/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BlockFlow

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

example (a : ℕ → Bool) (gs : List Gate) : wireV 3 gs a 2 (rowBase 3 gs.length) = spin (a 2) := by
  rw [wire_start 3 2 a le_rfl]
  rfl

example (g : Gate) : wireWH 1 [g] 2 8 = 2 :=
  (wire_weights 1 2 (i := 0) (gs := [g]) (by simp)).2 4 (by decide)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
