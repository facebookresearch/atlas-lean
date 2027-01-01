/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GeometricSteinerTreeHardness
import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.EmitGrid

/-! # Tests for the reduction to geometric Steiner tree -/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree

open Internal Internal.Routing

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec geometricSteinerTreeDec :=
  satDec_polyManyOneRed_geometricSteinerTree

example : UnitAdj (0, 0) (0, -1) := by norm_num [UnitAdj]

example : ¬ UnitAdj (0, 0) (1, 1) := by norm_num [UnitAdj]

example : budget (1, [[0, 1, 2]]) = 22 := by decide

example : Nat.card (unitGraph (layout (1, [[0, 1, 2]]))).ConnectedComponent = 67 :=
  count_layout (by decide)

example : ∃ s : Finset Pt, s.card ≤ 22 ∧
    (unitGraph (layout (1, [[0, 1, 2]]) ∪ s)).Connected := by
  apply (layout_correct (x := (1, [[0, 1, 2]]))
    (by simp [ExactCoverBy3Sets.WellFormed]) (by decide)).mp
  refine ⟨_, List.Sublist.refl _, fun i hi => ?_⟩
  change i < 3 at hi
  exact ⟨[0, 1, 2], ⟨by simp, by simp; omega⟩, fun t ht => List.mem_singleton.mp ht.1⟩

example : ¬ ∃ s : Finset Pt, s.card ≤ 80 ∧
    (unitGraph (layout (2, [[0, 1, 2], [2, 3, 4]]) ∪ s)).Connected := by
  intro h
  obtain ⟨c, hc, hu⟩ := (layout_correct (x := (2, [[0, 1, 2], [2, 3, 4]]))
    (by simp [ExactCoverBy3Sets.WellFormed]) (by decide)).mpr h
  obtain ⟨t, ⟨ht, h5⟩, _⟩ := hu 5 (by decide)
  have hmem := hc.subset ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> simp at h5

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree
