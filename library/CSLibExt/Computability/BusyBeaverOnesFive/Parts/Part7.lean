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
# Part 7 of the search

The machines 1220 to 1474 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_1220 : Part 1220 9 := by search_part

theorem piece_1229 (_ : Known 180415860062104576) (_ : Known 252472354588404736)
    (_ : Known 229949958773550080) (_ : Known 777117521921387520) : Part 1229 6 := by search_part

theorem piece_1235 : Part 1235 6 := by search_part

theorem piece_1241 : Part 1241 8 := by search_part

theorem piece_1249 : Part 1249 3 := by search_part

theorem piece_1252 : Part 1252 4 := by search_part

theorem piece_1256 (_ : Known 257854324454370304) : Part 1256 4 := by search_part

theorem piece_1260 (_ : Known 728727189174463488) : Part 1260 7 := by search_part

theorem piece_1267 : Part 1267 5 := by search_part

theorem piece_1272 : Part 1272 3 := by search_part

theorem piece_1275 : Part 1275 11 := by search_part

theorem piece_1286 : Part 1286 18 := by search_part

theorem piece_1304 : Part 1304 10 := by search_part

theorem piece_1314 : Part 1314 16 := by search_part

theorem piece_1330 (_ : Known 432670557171592192) : Part 1330 17 := by search_part

theorem piece_1347 : Part 1347 23 := by search_part

theorem piece_1370 : Part 1370 24 := by search_part

theorem piece_1394 : Part 1394 15 := by search_part

theorem piece_1409 : Part 1409 17 := by search_part

theorem piece_1426 : Part 1426 10 := by search_part

theorem piece_1436 : Part 1436 11 := by search_part

theorem piece_1447 : Part 1447 16 := by search_part

theorem piece_1463 : Part 1463 12 := by search_part

/-- All pieces of this part. -/
theorem part7 (h₁ : Known 180415860062104576) (h₂ : Known 252472354588404736)
    (h₃ : Known 229949958773550080) (h₄ : Known 777117521921387520) (h₅ : Known 257854324454370304)
    (h₆ : Known 728727189174463488) (h₇ : Known 432670557171592192) : Part 1220 255 :=
  piece_1220
    |>.append (piece_1229 h₁ h₂ h₃ h₄)
    |>.append piece_1235
    |>.append piece_1241
    |>.append piece_1249
    |>.append piece_1252
    |>.append (piece_1256 h₅)
    |>.append (piece_1260 h₆)
    |>.append piece_1267
    |>.append piece_1272
    |>.append piece_1275
    |>.append piece_1286
    |>.append piece_1304
    |>.append piece_1314
    |>.append (piece_1330 h₇)
    |>.append piece_1347
    |>.append piece_1370
    |>.append piece_1394
    |>.append piece_1409
    |>.append piece_1426
    |>.append piece_1436
    |>.append piece_1447
    |>.append piece_1463

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
