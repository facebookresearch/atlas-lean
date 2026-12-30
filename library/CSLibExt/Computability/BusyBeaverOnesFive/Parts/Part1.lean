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
# Part 1 of the search

The machines 0 to 247 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_0 : Part 0 23 := by search_part

theorem piece_23 : Part 23 14 := by search_part

theorem piece_37 : Part 37 17 := by search_part

theorem piece_54 : Part 54 14 := by search_part

theorem piece_68 : Part 68 18 := by search_part

theorem piece_86 : Part 86 18 := by search_part

theorem piece_104 : Part 104 18 := by search_part

theorem piece_122 (_ : Known 14801047138118656) : Part 122 5 := by search_part

theorem piece_127 : Part 127 8 := by search_part

theorem piece_135 : Part 135 7 := by search_part

theorem piece_142 : Part 142 10 := by search_part

theorem piece_152 : Part 152 12 := by search_part

theorem piece_164 : Part 164 12 := by search_part

theorem piece_176 : Part 176 11 := by search_part

theorem piece_187 : Part 187 5 := by search_part

theorem piece_192 (_ : Known 149767933397478400) : Part 192 3 := by search_part

theorem piece_195 : Part 195 4 := by search_part

theorem piece_199 : Part 199 6 := by search_part

theorem piece_205 : Part 205 8 := by search_part

theorem piece_213 : Part 213 12 := by search_part

theorem piece_225 : Part 225 23 := by search_part

/-- All pieces of this part. -/
theorem part1 (h₁ : Known 14801047138118656) (h₂ : Known 149767933397478400) : Part 0 248 :=
  piece_0
    |>.append piece_23
    |>.append piece_37
    |>.append piece_54
    |>.append piece_68
    |>.append piece_86
    |>.append piece_104
    |>.append (piece_122 h₁)
    |>.append piece_127
    |>.append piece_135
    |>.append piece_142
    |>.append piece_152
    |>.append piece_164
    |>.append piece_176
    |>.append piece_187
    |>.append (piece_192 h₂)
    |>.append piece_195
    |>.append piece_199
    |>.append piece_205
    |>.append piece_213
    |>.append piece_225

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
