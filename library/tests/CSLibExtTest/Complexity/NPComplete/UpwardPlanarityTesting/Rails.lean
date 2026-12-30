/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Rails

/-! # The empty formula and a failed decode under the same grid reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open MetaMathlibExt.BitstringEncoding MonotoneThreeSat

example : ∃ w : List Bool → Grid, (∀ x, Grid.Valid (w x)) ∧
    Grid.Balanced (w (bitEncode ((0, []) : MonotoneThreeSatInstance))) ∧
    ¬Grid.Balanced (w []) := by
  obtain ⟨w, -, h⟩ := exists_grid_reduction
  refine ⟨w, fun x => (h x).1, (h _).2.mp ?_, fun e => ?_⟩
  · simp [monotoneThreeSatDec, bitDecode_bitEncode, WellFormed, MonotoneThreeSatFeasible]
  · exact Bool.false_ne_true ((h []).2.mpr e)

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
