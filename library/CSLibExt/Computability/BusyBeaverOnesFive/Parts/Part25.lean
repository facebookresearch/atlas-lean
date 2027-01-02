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
# Part 25 of the search

The machines 5952 to 6157 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_5952 : Part 5952 8 := by search_part

theorem piece_5960 : Part 5960 3 := by search_part

theorem piece_5963 : Part 5963 7 := by search_part

theorem piece_5970 : Part 5970 9 := by search_part

theorem piece_5979 : Part 5979 10 := by search_part

theorem piece_5989 : Part 5989 8 := by search_part

theorem piece_5997 : Part 5997 5 := by search_part

theorem piece_6002 (_ : Known 546784573042732032) (_ : Known 726928558137551872)
    : Part 6002 6 := by search_part

theorem piece_6008 : Part 6008 6 := by search_part

theorem piece_6014 : Part 6014 9 := by search_part

theorem piece_6023 : Part 6023 16 := by search_part

theorem piece_6039 : Part 6039 16 := by search_part

theorem piece_6055 : Part 6055 12 := by search_part

theorem piece_6067 : Part 6067 5 := by search_part

theorem piece_6072 : Part 6072 7 := by search_part

theorem piece_6079 : Part 6079 9 := by search_part

theorem piece_6088 : Part 6088 7 := by search_part

theorem piece_6095 : Part 6095 10 := by search_part

theorem piece_6105 : Part 6105 8 := by search_part

theorem piece_6113 : Part 6113 11 := by search_part

theorem piece_6124 (_ : Known 728691968932064256) : Part 6124 10 := by search_part

theorem piece_6134 (_ : Known 727952962766253056) (_ : Known 727671625295604736)
    (_ : Known 727953100205206528) (_ : Known 727953100003879936) (_ : Known 727953100138097664)
    : Part 6134 10 := by search_part

theorem piece_6144 : Part 6144 14 := by search_part

/-- All pieces of this part. -/
theorem part25 (h₁ : Known 546784573042732032) (h₂ : Known 726928558137551872)
    (h₃ : Known 728691968932064256) (h₄ : Known 727952962766253056) (h₅ : Known 727671625295604736)
    (h₆ : Known 727953100205206528) (h₇ : Known 727953100003879936) (h₈ : Known 727953100138097664)
    : Part 5952 206 :=
  piece_5952
    |>.append piece_5960
    |>.append piece_5963
    |>.append piece_5970
    |>.append piece_5979
    |>.append piece_5989
    |>.append piece_5997
    |>.append (piece_6002 h₁ h₂)
    |>.append piece_6008
    |>.append piece_6014
    |>.append piece_6023
    |>.append piece_6039
    |>.append piece_6055
    |>.append piece_6067
    |>.append piece_6072
    |>.append piece_6079
    |>.append piece_6088
    |>.append piece_6095
    |>.append piece_6105
    |>.append piece_6113
    |>.append (piece_6124 h₃)
    |>.append (piece_6134 h₄ h₅ h₆ h₇ h₈)
    |>.append piece_6144

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
