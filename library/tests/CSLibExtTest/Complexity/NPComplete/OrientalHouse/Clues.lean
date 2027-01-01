/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Clues

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- In the west-facing footprint, the lone west clue becomes a south clue.
example : (Paint.seed 3 5).encode (0, 0) = (4, 2) ∧
    (Paint.seed 3 7).encode (0, 0) = (5, 4) := by decide

example (S : Sheet) : WellFormed (S.matrix.stencil.board 1 1 []) :=
  S.valid.wellFormed [] (by decide) (by decide)
