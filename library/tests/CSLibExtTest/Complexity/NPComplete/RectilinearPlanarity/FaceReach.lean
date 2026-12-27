/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.FaceReach

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def squareBoundary : List Step :=
  [⟨3, 0, 0, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 2, 2, 3⟩, ⟨2, 3, 3, 0⟩]

private theorem square_face : Face squareBoundary :=
  ⟨⟨(0, 3), by simp [Trace, Step.start, Step.finish, squareBoundary]⟩,
    by decide, Or.inl (by decide)⟩

example : ∃ a ∈ squareBoundary, a.edge.dir = 2 ∧ a.turn = 1 := by
  apply square_face.left_departure (by decide)
  simp [squareBoundary, Step.turn, StatMech.Onsager.ons_turnPow]

example {V : Finset ℕ} {F : Multiset (List Step)} {o : List Step}
    (h : Disk V F) (hr : Rectangular F) (ho : o ∈ F) (ht : rotation o = -4)
    (hl : squareBoundary ∈ F) : Relation.ReflTransGen (Across F 2) squareBoundary o ∧
      Relation.ReflTransGen (Across F 0) squareBoundary o :=
  ⟨h.reach hr ho ht hl _, h.reach hr ho ht hl _⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
