/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import CSLibExt.Computability.Machines.GameOfLife.RLE
namespace Cslib.Computability.GameOfLife.RLE

/-- Kernel regression: a vertical blinker and malformed bodies are distinguished. -/
theorem blinker_checked :
    (decodeBody 3 3 "bo$bo$bo!").map (fun runs =>
      [sample runs ![1, 0], sample runs ![1, 1], sample runs ![1, 2],
       sample runs ![0, 1], sample runs ![2, 1]]) = some [true, true, true, false, false] ∧
    decodeBody 3 3 "0o!" = none ∧
    decodeBody 3 3 "4o!" = none ∧
    decodeBody 3 3 "bo$bo$bo" = none ∧
    decodeBody 3 3 "o!o" = none := by
  decide

/-- Count whitespace and leading zeros are rejected, including a split decimal count. -/
theorem malformed_counts_checked :
    decodeBody 12 1 "3 o!" = none ∧
    decodeBody 12 1 "1 2o!" = none ∧
    decodeBody 12 1 "02o!" = none ∧
    decodeBody 12 1 "3\no!" = none ∧
    decodeBody 12 1 "0o!" = none := by decide

/-- The supported alphabet, wrapping and mandatory terminator are checked explicitly. -/
theorem strict_subset_checked :
    decodeBody 3 3 ".!" = none ∧
    decodeBody 3 3 "A!" = none ∧
    decodeBody 3 3 "o" = none ∧
    ((decodeBody 3 3 " b2o$\n2o$bo!\n").map (fun runs =>
      [sample runs ![1, 0], sample runs ![2, 0], sample runs ![0, 1],
       sample runs ![1, 1], sample runs ![1, 2], sample runs ![0, 0]])) =
      some [true, true, true, true, true, false] := by decide

end Cslib.Computability.GameOfLife.RLE
