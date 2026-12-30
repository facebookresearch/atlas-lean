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
# Part 11 of the search

The machines 2320 to 2662 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_2320 : Part 2320 18 := by search_part

theorem piece_2338 : Part 2338 19 := by search_part

theorem piece_2357 : Part 2357 9 := by search_part

theorem piece_2366 : Part 2366 12 := by search_part

theorem piece_2378 : Part 2378 11 := by search_part

theorem piece_2389 : Part 2389 14 := by search_part

theorem piece_2403 : Part 2403 14 := by search_part

theorem piece_2417 : Part 2417 12 := by search_part

theorem piece_2429 : Part 2429 10 := by search_part

theorem piece_2439 : Part 2439 8 := by search_part

theorem piece_2447 : Part 2447 5 := by search_part

theorem piece_2452 : Part 2452 9 := by search_part

theorem piece_2461 : Part 2461 5 := by search_part

theorem piece_2466 : Part 2466 20 := by search_part

theorem piece_2486 : Part 2486 16 := by search_part

theorem piece_2502 : Part 2502 8 := by search_part

theorem piece_2510 : Part 2510 22 := by search_part

theorem piece_2532 : Part 2532 22 := by search_part

theorem piece_2554 : Part 2554 26 := by search_part

theorem piece_2580 : Part 2580 35 := by search_part

theorem piece_2615 : Part 2615 21 := by search_part

theorem piece_2636 : Part 2636 17 := by search_part

theorem piece_2653 : Part 2653 10 := by search_part

/-- All pieces of this part. -/
theorem part11 : Part 2320 343 :=
  piece_2320
    |>.append piece_2338
    |>.append piece_2357
    |>.append piece_2366
    |>.append piece_2378
    |>.append piece_2389
    |>.append piece_2403
    |>.append piece_2417
    |>.append piece_2429
    |>.append piece_2439
    |>.append piece_2447
    |>.append piece_2452
    |>.append piece_2461
    |>.append piece_2466
    |>.append piece_2486
    |>.append piece_2502
    |>.append piece_2510
    |>.append piece_2532
    |>.append piece_2554
    |>.append piece_2580
    |>.append piece_2615
    |>.append piece_2636
    |>.append piece_2653

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
