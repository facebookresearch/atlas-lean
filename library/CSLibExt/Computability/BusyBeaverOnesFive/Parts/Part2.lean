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
# Part 2 of the search

The machines 248 to 495 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_248 : Part 248 11 := by search_part

theorem piece_259 : Part 259 16 := by search_part

theorem piece_275 : Part 275 21 := by search_part

theorem piece_296 (_ : Known 836974124697037824) : Part 296 14 := by search_part

theorem piece_310 : Part 310 10 := by search_part

theorem piece_320 : Part 320 17 := by search_part

theorem piece_337 : Part 337 6 := by search_part

theorem piece_343 : Part 343 7 := by search_part

theorem piece_350 : Part 350 17 := by search_part

theorem piece_367 : Part 367 7 := by search_part

theorem piece_374 : Part 374 14 := by search_part

theorem piece_388 : Part 388 15 := by search_part

theorem piece_403 : Part 403 6 := by search_part

theorem piece_409 : Part 409 16 := by search_part

theorem piece_425 : Part 425 5 := by search_part

theorem piece_430 : Part 430 6 := by search_part

theorem piece_436 : Part 436 17 := by search_part

theorem piece_453 : Part 453 20 := by search_part

theorem piece_473 : Part 473 9 := by search_part

theorem piece_482 : Part 482 6 := by search_part

theorem piece_488 : Part 488 8 := by search_part

/-- All pieces of this part. -/
theorem part2 (h₁ : Known 836974124697037824) : Part 248 248 :=
  piece_248
    |>.append piece_259
    |>.append piece_275
    |>.append (piece_296 h₁)
    |>.append piece_310
    |>.append piece_320
    |>.append piece_337
    |>.append piece_343
    |>.append piece_350
    |>.append piece_367
    |>.append piece_374
    |>.append piece_388
    |>.append piece_403
    |>.append piece_409
    |>.append piece_425
    |>.append piece_430
    |>.append piece_436
    |>.append piece_453
    |>.append piece_473
    |>.append piece_482
    |>.append piece_488

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
