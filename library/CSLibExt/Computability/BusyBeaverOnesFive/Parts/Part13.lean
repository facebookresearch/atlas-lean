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
# Part 13 of the search

The machines 2963 to 3234 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_2963 : Part 2963 12 := by search_part

theorem piece_2975 : Part 2975 10 := by search_part

theorem piece_2985 : Part 2985 10 := by search_part

theorem piece_2995 : Part 2995 7 := by search_part

theorem piece_3002 : Part 3002 19 := by search_part

theorem piece_3021 : Part 3021 13 := by search_part

theorem piece_3034 : Part 3034 8 := by search_part

theorem piece_3042 : Part 3042 11 := by search_part

theorem piece_3053 : Part 3053 10 := by search_part

theorem piece_3063 : Part 3063 8 := by search_part

theorem piece_3071 : Part 3071 8 := by search_part

theorem piece_3079 : Part 3079 6 := by search_part

theorem piece_3085 : Part 3085 6 := by search_part

theorem piece_3091 : Part 3091 4 := by search_part

theorem piece_3095 (_ : Known 469102829891726336) : Part 3095 7 := by search_part

theorem piece_3102 : Part 3102 9 := by search_part

theorem piece_3111 : Part 3111 7 := by search_part

theorem piece_3118 : Part 3118 11 := by search_part

theorem piece_3129 (_ : Known 20419804891917312) : Part 3129 24 := by search_part

theorem piece_3153 : Part 3153 6 := by search_part

theorem piece_3159 : Part 3159 14 := by search_part

theorem piece_3173 : Part 3173 16 := by search_part

theorem piece_3189 : Part 3189 22 := by search_part

theorem piece_3211 : Part 3211 24 := by search_part

/-- All pieces of this part. -/
theorem part13 (h₁ : Known 469102829891726336) (h₂ : Known 20419804891917312) : Part 2963 272 :=
  piece_2963
    |>.append piece_2975
    |>.append piece_2985
    |>.append piece_2995
    |>.append piece_3002
    |>.append piece_3021
    |>.append piece_3034
    |>.append piece_3042
    |>.append piece_3053
    |>.append piece_3063
    |>.append piece_3071
    |>.append piece_3079
    |>.append piece_3085
    |>.append piece_3091
    |>.append (piece_3095 h₁)
    |>.append piece_3102
    |>.append piece_3111
    |>.append piece_3118
    |>.append (piece_3129 h₂)
    |>.append piece_3153
    |>.append piece_3159
    |>.append piece_3173
    |>.append piece_3189
    |>.append piece_3211

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
