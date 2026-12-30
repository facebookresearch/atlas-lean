/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Certify
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.Pipeline
import all CSLibExt.Computability.BusyBeaverOnesFive.Level4
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import all CSLibExt.Computability.BusyBeaverOnesFive.LaneCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.Labels
import all CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Split

/-!
# Part 6 of the search

The machines 1033 to 1219 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_1033 : Part 1033 6 := by search_part

theorem piece_1039 (_ : Known 361038394707651584) (_ : Known 469124785764543488)
    : Part 1039 18 := by search_part

theorem piece_1057 : Part 1057 13 := by search_part

theorem piece_1070 : Part 1070 9 := by search_part

theorem piece_1079 : Part 1079 17 := by search_part

theorem piece_1096 : Part 1096 6 := by search_part

theorem piece_1102 : Part 1102 15 := by search_part

theorem piece_1117 (_ : Known 361043892265790464) (_ : Known 469130283322682368)
    : Part 1117 15 := by search_part

theorem piece_1132 (_ : Known 658659434827295744) : Part 1132 11 := by search_part

theorem piece_1143 (_ : Known 227756601753218048) (_ : Known 705173346593025024)
    : Part 1143 6 := by search_part

theorem piece_1149 : Part 1149 7 := by search_part

theorem piece_1156 : Part 1156 6 := by search_part

theorem piece_1162 : Part 1162 8 := by search_part

theorem piece_1170 : Part 1170 7 := by search_part

theorem piece_1177 : Part 1177 6 := by search_part

theorem piece_1183 : Part 1183 12 := by search_part

theorem piece_1195 : Part 1195 9 := by search_part

theorem piece_1204 : Part 1204 8 := by search_part

theorem piece_1212 : Part 1212 8 := by search_part

/-- All pieces of this part. -/
theorem part6 (h₁ : Known 361038394707651584) (h₂ : Known 469124785764543488)
    (h₃ : Known 361043892265790464) (h₄ : Known 469130283322682368) (h₅ : Known 658659434827295744)
    (h₆ : Known 227756601753218048) (h₇ : Known 705173346593025024) : Part 1033 187 :=
  piece_1033
    |>.append (piece_1039 h₁ h₂)
    |>.append piece_1057
    |>.append piece_1070
    |>.append piece_1079
    |>.append piece_1096
    |>.append piece_1102
    |>.append (piece_1117 h₃ h₄)
    |>.append (piece_1132 h₅)
    |>.append (piece_1143 h₆ h₇)
    |>.append piece_1149
    |>.append piece_1156
    |>.append piece_1162
    |>.append piece_1170
    |>.append piece_1177
    |>.append piece_1183
    |>.append piece_1195
    |>.append piece_1204
    |>.append piece_1212

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
