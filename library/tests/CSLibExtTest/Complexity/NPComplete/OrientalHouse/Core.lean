/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Core

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- First and last outlets of the largest switch and the designated cut leaf.
example : Core.outlet (w := 6) 0 = -30 ∧ Core.outlet (w := 6) 11 = 32 := by decide

example : Core.Inside 6 (-31, -25) ∧ ¬ Core.OnTrack 6 (-31, -25) := by
  have h : Core.Spur (w := 6) 0 true (-31, -25) := by
    exact ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
  exact ⟨(Core.spur le_rfl h).1, fun hh => (Core.clear le_rfl hh true).2 (.inr ⟨_, h⟩)⟩

-- Filler avoids both rows of the seed even in the smallest switch.
example : Core.guide 1 (-7, -20) = (-7, -19) ∧ Core.guide 1 (-7, -21) = (-7, -22) := by
  decide
