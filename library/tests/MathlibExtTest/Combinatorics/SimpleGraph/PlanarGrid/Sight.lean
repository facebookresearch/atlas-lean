/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Sight
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

example : ray (0, 0) (1, 1) (1 / 2) ∈ Segment (1, 0) (0, 1) := by
  apply (hit_iff (by norm_num [turn]) (by norm_num)).mpr
  norm_num [score, left, right, turn, det2]

example : ray (0, 0) (1, -1) 1 ∉ Segment (1, 0) (0, 1) := by
  rw [hit_iff (by norm_num [turn]) zero_lt_one]
  norm_num [score, left, right, turn, det2]

example {V : Type*} [Finite V] {p : V → Point} {G : SimpleGraph V} {v w : V}
    (h : Saturated p G) (hw : (p w).2 < (p v).2) :
    ∃ u, G.Adj v u ∧ (p u).2 < (p v).2 := by
  simpa [det2, sub_neg] using h.visible (v := v) (w := w) (d := (-1, 0))
    (by simpa [det2, sub_neg])
