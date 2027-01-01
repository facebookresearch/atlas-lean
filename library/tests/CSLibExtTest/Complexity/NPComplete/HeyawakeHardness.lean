/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.HeyawakeHardness
import CSLibExt.Complexity.NPComplete.HeyawakeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# NP-hardness of HEYAWAKE
-/

open MetaMathlibExt.Complexity.NPComplete Heyawake Heyawake.Tiles
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec heyawakeDec :=
  satDec_polyManyOneRed_heyawake

example : NPComplete heyawakeDec :=
  NPComplete.mk heyawake_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_heyawake)

-- The empty formula gives a board of one cell, and a clause with two literals gives a board
-- with no rows.
example : toBoard (5, []) = ([[0]], [(false, 0)]) := by decide
example : toBoard (1, [[(0, true), (0, true)]]) = ([], []) := by decide
example : toBoard (2, [[(0, true), (1, false), (0, true)]]) = ([], []) := by decide

-- The kinds of the tiles of the formula `(¬x₀ ∨ ¬x₁ ∨ ¬x₁) ∧ (x₀ ∨ x₀ ∨ x₀)`, one column per
-- literal: a row starts with kind `3` and ends with kind `4`, the column of the first occurrence
-- of a variable holds kind `1` or `2` where the clause has it positively or negatively, and the
-- column of a later occurrence holds kind `0`.
example : (List.range 8).map (code [[(0, false), (1, false), (1, false)],
    [(0, true), (0, true), (0, true)]] 0) = [3, 2, 2, 0, 0, 0, 0, 4] := by decide
example : (List.range 8).map (code [[(0, false), (1, false), (1, false)],
    [(0, true), (0, true), (0, true)]] 1) = [3, 1, 0, 0, 0, 0, 0, 4] := by decide
