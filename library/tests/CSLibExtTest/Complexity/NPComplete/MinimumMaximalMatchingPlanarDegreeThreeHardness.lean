/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the planar matching reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.DenseSAT.ToBinary

-- One literal can satisfy two rows. Reversing its sign in the second row makes this impossible.
example : minimumMaximalMatchingPlanarDegreeThreeDec
    (bitEncode (grid 2 2 [true, false, true, false])) = true := by
  rw [grid_dec (by decide) (by decide)]
  refine ⟨fun _ => true, fun i hi => ⟨0, by decide, ?_, rfl⟩⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide

example : minimumMaximalMatchingPlanarDegreeThreeDec
    (bitEncode (grid 2 2 [true, false, false, true])) = false := by
  rw [Bool.eq_false_iff, ne_eq, grid_dec (by decide) (by decide)]
  rintro ⟨x, h⟩
  obtain ⟨j, hj, hj', hx⟩ := h 0 (by decide)
  obtain ⟨k, hk, hk', hy⟩ := h 1 (by decide)
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact Bool.false_ne_true hk'
    · exact Bool.false_ne_true (hy.symm.trans hx)
  · exact Bool.false_ne_true hj'

-- The source decoder rejects a truncated clause count but accepts the empty conjunction.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumMaximalMatchingPlanarDegreeThreeDec (f [true]) = false ∧
    minimumMaximalMatchingPlanarDegreeThreeDec (f (Cslib.CookLevin.encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumMaximalMatchingPlanarDegreeThree
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree
