/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CutIncidence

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

private def mate : Step := ⟨2, 3, 3, 2⟩

private def rest : List Step := [⟨3, 2, 0, 7⟩, ⟨0, 7, 1, 8⟩, ⟨1, 8, 2, 3⟩]

example : reflexCount (notch.afterCut mate rest 0 6) = 0 := by
  have h := notch.reflex_change mate rest 0 6 rfl
  have h₀ : reflexCount (notch.beforeCut mate rest 0) = 1 := by decide +kernel
  omega

example : (steps (notch.afterCut mate rest 0 6)).bind Step.sectors =
    quadrants 6 + (steps (notch.beforeCut mate rest 0)).bind Step.sectors :=
  notch.sector_change mate rest 0 6 rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
