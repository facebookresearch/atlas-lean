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
# Part 10 of the search

The machines 2009 to 2319 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_2009 (_ : Known 266862816797273088) : Part 2009 23 := by search_part

theorem piece_2032 : Part 2032 22 := by search_part

theorem piece_2054 : Part 2054 26 := by search_part

theorem piece_2080 : Part 2080 13 := by search_part

theorem piece_2093 : Part 2093 13 := by search_part

theorem piece_2106 : Part 2106 11 := by search_part

theorem piece_2117 : Part 2117 13 := by search_part

theorem piece_2130 : Part 2130 15 := by search_part

theorem piece_2145 : Part 2145 11 := by search_part

theorem piece_2156 : Part 2156 15 := by search_part

theorem piece_2171 : Part 2171 10 := by search_part

theorem piece_2181 : Part 2181 10 := by search_part

theorem piece_2191 : Part 2191 11 := by search_part

theorem piece_2202 : Part 2202 11 := by search_part

theorem piece_2213 : Part 2213 9 := by search_part

theorem piece_2222 : Part 2222 5 := by search_part

theorem piece_2227 : Part 2227 9 := by search_part

theorem piece_2236 : Part 2236 9 := by search_part

theorem piece_2245 : Part 2245 6 := by search_part

theorem piece_2251 : Part 2251 20 := by search_part

theorem piece_2271 : Part 2271 14 := by search_part

theorem piece_2285 : Part 2285 18 := by search_part

theorem piece_2303 : Part 2303 17 := by search_part

/-- All pieces of this part. -/
theorem part10 (h₁ : Known 266862816797273088) : Part 2009 311 :=
  piece_2009 h₁
    |>.append piece_2032
    |>.append piece_2054
    |>.append piece_2080
    |>.append piece_2093
    |>.append piece_2106
    |>.append piece_2117
    |>.append piece_2130
    |>.append piece_2145
    |>.append piece_2156
    |>.append piece_2171
    |>.append piece_2181
    |>.append piece_2191
    |>.append piece_2202
    |>.append piece_2213
    |>.append piece_2222
    |>.append piece_2227
    |>.append piece_2236
    |>.append piece_2245
    |>.append piece_2251
    |>.append piece_2271
    |>.append piece_2285
    |>.append piece_2303

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
