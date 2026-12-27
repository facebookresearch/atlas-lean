/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Refinement

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def squareBoundary : List Step :=
  [⟨3, 0, 0, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 2, 2, 3⟩, ⟨2, 3, 3, 0⟩]

private theorem square_face : Face squareBoundary :=
  ⟨⟨(0, 3), by simp [Trace, Step.start, Step.finish, squareBoundary]⟩,
    by decide, Or.inl (by decide)⟩

example : Face (Step.divide ⟨3, 0, 0, 1⟩ 4
    [⟨0, 1, 1, 2⟩, ⟨1, 2, 2, 3⟩, ⟨2, 3, 3, 0⟩]) :=
  Step.face_divide square_face (by decide)

example : EdgeCut ({0, 1, 2}, pairOf ⟨0, 1, 1⟩ + 0)
    (insert 3 {0, 1, 2}, cutDarts ⟨0, 1, 1⟩ 3 2 0 + 0) :=
  .cut (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
