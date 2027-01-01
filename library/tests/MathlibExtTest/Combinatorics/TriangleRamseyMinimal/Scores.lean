/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Scores
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

private noncomputable def moves : Weights Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

private noncomputable def loss (a : Bool) : ℝ := if a then 4 else 0

-- One exceptional move loses four entries. Clipping changes the mean.
example : moves.mean (fun a ↦ min (loss a) 3) < moves.mean loss := by
  norm_num [moves, Weights.mean, Fintype.sum_bool, loss]

example : moves.mean (fun a ↦ charge (1 / 8) (0 + (4 + 1 / 8 * 120))
    ((4 - loss a) / (1 / 2))) ≤ charge (1 / 8) 0 (4 / 1) := by
  apply moves.mixed (fun _ ↦ 0) loss true (e := 1 / 2) (c := 3) (u := 4) (v := 120)
  all_goals first | intro a; cases a <;> norm_num [loss] |
    norm_num [moves, Weights.mean, Fintype.sum_bool, loss]

-- Only the non-exceptional move keeps this cut active.
example : moves.mean (fun a ↦ if a = false then
    charge (1 / 8) (0 + 1 / 8 * 96) (-((4 - loss a) / (1 / 2))) else 0) ≤
    if True then charge (1 / 8) 0 (-(4 / 1)) else 0 := by
  apply moves.cut loss (e := 1 / 2) (c := 3) (v := 96)
  all_goals first | intro a; cases a <;> norm_num [loss] |
    norm_num [moves, Weights.mean, Fintype.sum_bool, loss]

end MathlibExt.Combinatorics.TriangleRamseyMinimal
