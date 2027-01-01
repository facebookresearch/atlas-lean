/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Rectangularize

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

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) (hl : notch.original ∈ F) :
    ∃ W G, Disk W G ∧ reflexCount G + 1 = reflexCount F ∧
      EdgeCut (V, darts F) (W, darts G) := by
  apply h.cut
  intro hr
  exact (notch.right).not_ge (hr _ hl (by decide) notch.a (by simp [Slit.original]))

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) :
    ∃ W G, Disk W G ∧ Rectangular G ∧
      Relation.ReflTransGen EdgeCut (V, darts F) (W, darts G) :=
  h.rectangularize

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
