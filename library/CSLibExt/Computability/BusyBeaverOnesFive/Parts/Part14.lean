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
# Part 14 of the search

The machines 3235 to 3606 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_3235 : Part 3235 28 := by search_part

theorem piece_3263 (_ : Known 7260836845857792) : Part 3263 20 := by search_part

theorem piece_3283 : Part 3283 13 := by search_part

theorem piece_3296 : Part 3296 17 := by search_part

theorem piece_3313 : Part 3313 21 := by search_part

theorem piece_3334 : Part 3334 17 := by search_part

theorem piece_3351 : Part 3351 15 := by search_part

theorem piece_3366 : Part 3366 16 := by search_part

theorem piece_3382 : Part 3382 9 := by search_part

theorem piece_3391 : Part 3391 15 := by search_part

theorem piece_3406 : Part 3406 13 := by search_part

theorem piece_3419 : Part 3419 23 := by search_part

theorem piece_3442 : Part 3442 14 := by search_part

theorem piece_3456 : Part 3456 6 := by search_part

theorem piece_3462 : Part 3462 13 := by search_part

theorem piece_3475 : Part 3475 11 := by search_part

theorem piece_3486 : Part 3486 20 := by search_part

theorem piece_3506 : Part 3506 13 := by search_part

theorem piece_3519 : Part 3519 13 := by search_part

theorem piece_3532 : Part 3532 19 := by search_part

theorem piece_3551 : Part 3551 25 := by search_part

theorem piece_3576 : Part 3576 14 := by search_part

theorem piece_3590 : Part 3590 17 := by search_part

/-- All pieces of this part. -/
theorem part14 (h₁ : Known 7260836845857792) : Part 3235 372 :=
  piece_3235
    |>.append (piece_3263 h₁)
    |>.append piece_3283
    |>.append piece_3296
    |>.append piece_3313
    |>.append piece_3334
    |>.append piece_3351
    |>.append piece_3366
    |>.append piece_3382
    |>.append piece_3391
    |>.append piece_3406
    |>.append piece_3419
    |>.append piece_3442
    |>.append piece_3456
    |>.append piece_3462
    |>.append piece_3475
    |>.append piece_3486
    |>.append piece_3506
    |>.append piece_3519
    |>.append piece_3532
    |>.append piece_3551
    |>.append piece_3576
    |>.append piece_3590

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
