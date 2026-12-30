/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Ear
import Mathlib.Tactic.NormNum

/-!
# Tests of oriented triangulation

The five-vertex polygon has an inward bend at `(1, 2)`. The diagonal
from that point to each endpoint of the left side gives three triangles.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary

private theorem bent : Fill (-1) (0, 4) [(4, 4), (1, 2), (4, 0)] (0, 0) := by
  apply Fill.split (l := [(4, 4)]) (b := (1, 2)) (r := [(4, 0)])
  · exact Fill.split (.nil _ _) (.nil _ _) (by norm_num [turn_eq, term])
  · exact Fill.split (.nil _ _) (.nil _ _) (by norm_num [turn_eq, term])
  · norm_num [turn_eq, term]

example : area (0, 4) [(4, 4), (1, 2), (4, 0)] (0, 0) = -20 := by
  norm_num [area, total, path, term]

example : Filled (-1) [(4, 4), (1, 2), (4, 0), (0, 0), (0, 4)] :=
  Filled.rotate (l := [(0, 4)]) (r := [(4, 4), (1, 2), (4, 0), (0, 0)]) (filled_iff.mpr bent)

example : ¬ Fill 1 (0, 4) [(4, 4), (1, 2), (4, 0)] (0, 0) := by
  intro h
  have hh := h.area_sign
  norm_num [area, total, path, term] at hh

example {l : List (ℝ × ℝ)} (hn : l ≠ []) (hi : ∀ x ∈ l, 0 < x.1)
    (hd : ((0, 0) :: (0, 1) :: l).Nodup) (hg : General ((0, 0) :: (0, 1) :: l))
    (hc : Clear (edges ((0, 0) :: (0, 1) :: l))) : Fill (-1) (0, 1) l (0, 0) := by
  apply clockwise hn hd hg hc
  intro x hx
  simpa [turn_eq, term] using hi x hx
