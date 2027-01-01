/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Split

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def notch : Slit where
  a := ⟨0, 0, 3, 1⟩
  p := [⟨3, 1, 0, 2⟩]
  b := ⟨0, 2, 1, 3⟩
  q := [⟨1, 3, 2, 4⟩, ⟨2, 4, 3, 5⟩, ⟨3, 5, 0, 0⟩]
  face := ⟨⟨(0, 0), by simp [Trace, Step.start, Step.finish]⟩, by decide, Or.inl (by decide)⟩
  right := by decide
  prefix_turn := by decide
  suffix_turn := by decide

example : Face (notch.first 6) ∧ Face (notch.second 6) :=
  notch.faces (by decide)

example : rotation (notch.first 6) + rotation (notch.second 6) = 8 := by
  rw [(notch.turns 6).1, (notch.turns 6).2]
  decide

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
