/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Grid
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Grid

/-! Crossing matches do not define a shell; four identical occurrences define only one. -/

namespace Cslib.Algorithms.Lean.CommonPalindrome.TestsGrid

private def check : IO Unit := do
  let x : List ℕ := [1,1]; let ps := matchGrid x x
  unless ps.length == 4 && (shells x ps).length == 1 do throw (IO.userError "wrong shell grid")
  let y : List ℕ := [0,1]; unless (shells y (matchGrid y y)).isEmpty do
    throw (IO.userError "mixed letters are not a shell")
  let corners : List (Pos 2 2) := [(0,0),(1,1)]
  let left : List ℕ := [0,0]; let right : List ℕ := [1,1]
  unless (shells left corners).length == 1 && (matchGrid left right).isEmpty do
    throw (IO.userError "raw position pairs are not necessarily matches")
#eval check

end Cslib.Algorithms.Lean.CommonPalindrome.TestsGrid
