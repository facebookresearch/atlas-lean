/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.AdjacentBlockRotationPrimitiveTrades
public meta import MathlibExt.Combinatorics.Words.AdjacentBlockRotationPrimitiveTrades
import Mathlib.Data.Fin.VecNotation

open BlockTrade

example : cross 0 2 4 0 3 = 1 := by decide
example : cross 1 2 4 0 3 = 0 := by decide
example : reading (n := 3) (fun _ => 1) (fun _ => 0) 0 1 0 4 = 1 := by decide
example : reading (n := 3) (fun _ => 0) (fun _ => 1) 1 0 0 4 = 1 := by decide

/-- `survey` on a two-block menu over `Fin 2` at the pair `(0, 4)`: only the second block,
with middle cut `3` and end `5`, crosses it from cut zero, so the survey is its weight `2`. -/
example : survey (E := Fin 2) ![2, 3] ![4, 5] ![1, 2] ![3, 0] 0 4 = 2 := by decide
