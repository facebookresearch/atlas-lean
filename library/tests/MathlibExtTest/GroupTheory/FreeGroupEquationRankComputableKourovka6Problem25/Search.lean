/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Search

namespace MathlibExt.GroupTheory.WordCompression

example : lists false ([] : List Bool) 3 = [[]] := by decide
example : lists true ([] : List Bool) 1 = [] := by decide
example : lists true [false, true] 2 =
    [[false, false], [false, true], [true, false], [true, true]] := by decide

example : accepts [(0, true), (1, false)] 1
    [[([false, true], true)], [([false, true], true)]] = true := by decide

-- These words agree, but neither column distinguishes the other.
example : accepts [(0, true), (1, false)] 1
    [[([true, true], true)], [([true, true], true)]] = false := by decide

-- Distinct columns do not suffice if the equation fails.
example : accepts [(0, true)] 1 [[([false, true], true)]] = false := by decide

example : accepts [] 0 [] = true := by decide
example : accepts [] 1 [] = false := by decide

example : highest [] 0 = 0 := rfl

example : Primrec fun w : Word ℕ => highest (FreeGroup.reduce w) (FreeGroup.reduce w).length :=
  prim_highest.comp prim_reduce (Primrec.list_length.comp prim_reduce)

end MathlibExt.GroupTheory.WordCompression
