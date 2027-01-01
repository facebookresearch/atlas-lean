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
# Part 21 of the search

The machines 5031 to 5330 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_5031 : Part 5031 15 := by search_part

theorem piece_5046 : Part 5046 14 := by search_part

theorem piece_5060 : Part 5060 18 := by search_part

theorem piece_5078 : Part 5078 13 := by search_part

theorem piece_5091 : Part 5091 11 := by search_part

theorem piece_5102 : Part 5102 16 := by search_part

theorem piece_5118 : Part 5118 18 := by search_part

theorem piece_5136 : Part 5136 21 := by search_part

theorem piece_5157 : Part 5157 17 := by search_part

theorem piece_5174 : Part 5174 16 := by search_part

theorem piece_5190 : Part 5190 25 := by search_part

theorem piece_5215 : Part 5215 15 := by search_part

theorem piece_5230 : Part 5230 17 := by search_part

theorem piece_5247 : Part 5247 9 := by search_part

theorem piece_5256 : Part 5256 13 := by search_part

theorem piece_5269 (_ : Known 656847753600150528) : Part 5269 9 := by search_part

theorem piece_5278 : Part 5278 12 := by search_part

theorem piece_5290 : Part 5290 8 := by search_part

theorem piece_5298 : Part 5298 6 := by search_part

theorem piece_5304 : Part 5304 7 := by search_part

theorem piece_5311 : Part 5311 7 := by search_part

theorem piece_5318 (_ : Known 366727162978610176) (_ : Known 368978962792295424)
    (_ : Known 368978962792590336) (_ : Known 411727974880226304) (_ : Known 383615661581249536)
    : Part 5318 5 := by search_part

theorem piece_5323 : Part 5323 8 := by search_part

/-- All pieces of this part. -/
theorem part21 (h₁ : Known 656847753600150528) (h₂ : Known 366727162978610176)
    (h₃ : Known 368978962792295424) (h₄ : Known 368978962792590336) (h₅ : Known 411727974880226304)
    (h₆ : Known 383615661581249536) : Part 5031 300 :=
  piece_5031
    |>.append piece_5046
    |>.append piece_5060
    |>.append piece_5078
    |>.append piece_5091
    |>.append piece_5102
    |>.append piece_5118
    |>.append piece_5136
    |>.append piece_5157
    |>.append piece_5174
    |>.append piece_5190
    |>.append piece_5215
    |>.append piece_5230
    |>.append piece_5247
    |>.append piece_5256
    |>.append (piece_5269 h₁)
    |>.append piece_5278
    |>.append piece_5290
    |>.append piece_5298
    |>.append piece_5304
    |>.append piece_5311
    |>.append (piece_5318 h₂ h₃ h₄ h₅ h₆)
    |>.append piece_5323

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
