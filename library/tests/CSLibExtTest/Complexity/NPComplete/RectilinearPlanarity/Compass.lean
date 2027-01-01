/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Compass

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def squareBoundary : List Step :=
  [⟨3, 0, 0, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 2, 2, 3⟩, ⟨2, 3, 3, 0⟩]

private theorem square_face : Face squareBoundary :=
  ⟨⟨(0, 3), by simp [Trace, Step.start, Step.finish, squareBoundary]⟩,
    by decide, Or.inl (by decide)⟩

example : (⟨0, 1, 1, 2⟩ : Step).edge ≠ (⟨3, 0, 0, 1⟩ : Step).edge.rev :=
  square_face.no_reverse (by simp [squareBoundary]) (by simp [squareBoundary])

example : ¬Trace [⟨2, 0, 0, 1⟩] (0, 2) (1, 0) := by
  simp [Trace]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
