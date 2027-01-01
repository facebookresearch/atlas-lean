/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetPlanarCubicHardness

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarCubic

open DominatingSet

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec dominatingSetPlanarCubicDec :=
  satDec_polyManyOneRed_dominatingSetPlanarCubic

-- At an isolated site both spare incidences of vertex 6 have their own cap.
private abbrev single : DominatingSetInstance := (1, [], 1)

example : (expand 0 single).1 = 56 ∧ (expand 0 single).2.2 = 17 := ⟨rfl, rfl⟩

example : (Graph (expand 0 single)).Adj (label single (0, 0, 6)) (label single (0, 3, 0)) ∧
    (Graph (expand 0 single)).Adj (label single (0, 0, 6)) (label single (0, 4, 0)) := by
  have h (d) : ¬ Uses 0 single 0 d := fun ⟨w, ha, _⟩ => ha.ne (Subsingleton.elim (α := Fin 1) _ _)
  exact ⟨label_adj.mpr (.inr ⟨2, true, rfl, .inl ⟨rfl, h _, rfl⟩⟩),
    label_adj.mpr (.inr ⟨3, true, rfl, .inl ⟨rfl, h _, rfl⟩⟩)⟩

-- With east and north occupied the two caps connect to their opposite caps instead.
private abbrev corner : DominatingSetInstance := (5, [(1, 0), (1, 4)], 3)

example : (Graph (expand 1 corner)).Adj (label corner (1, 3, 0)) (label corner (0, 1, 0)) ∧
    (Graph (expand 1 corner)).Adj (label corner (1, 4, 0)) (label corner (4, 2, 0)) := by
  have he : (Graph corner).Adj 1 0 := ⟨by decide, .inl (by decide)⟩
  have hn : (Graph corner).Adj 1 4 := ⟨by decide, .inl (by decide)⟩
  exact ⟨label_adj.mpr (.inr ⟨2, false, rfl, .inr ⟨he, rfl, rfl⟩⟩),
    label_adj.mpr (.inr ⟨3, false, rfl, .inr ⟨hn, rfl, rfl⟩⟩)⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarCubic
