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
# Part 3 of the search

The machines 496 to 665 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_496 : Part 496 10 := by search_part

theorem piece_506 (_ : Known 7183574073027584) : Part 506 8 := by search_part

theorem piece_514 : Part 514 10 := by search_part

theorem piece_524 : Part 524 7 := by search_part

theorem piece_531 : Part 531 7 := by search_part

theorem piece_538 : Part 538 7 := by search_part

theorem piece_545 : Part 545 7 := by search_part

theorem piece_552 : Part 552 8 := by search_part

theorem piece_560 : Part 560 7 := by search_part

theorem piece_567 : Part 567 8 := by search_part

theorem piece_575 : Part 575 6 := by search_part

theorem piece_581 : Part 581 6 := by search_part

theorem piece_587 : Part 587 7 := by search_part

theorem piece_594 : Part 594 13 := by search_part

theorem piece_607 : Part 607 10 := by search_part

theorem piece_617 : Part 617 12 := by search_part

theorem piece_629 : Part 629 9 := by search_part

theorem piece_638 : Part 638 7 := by search_part

theorem piece_645 : Part 645 6 := by search_part

theorem piece_651 : Part 651 7 := by search_part

theorem piece_658 : Part 658 8 := by search_part

/-- All pieces of this part. -/
theorem part3 (h₁ : Known 7183574073027584) : Part 496 170 :=
  piece_496
    |>.append (piece_506 h₁)
    |>.append piece_514
    |>.append piece_524
    |>.append piece_531
    |>.append piece_538
    |>.append piece_545
    |>.append piece_552
    |>.append piece_560
    |>.append piece_567
    |>.append piece_575
    |>.append piece_581
    |>.append piece_587
    |>.append piece_594
    |>.append piece_607
    |>.append piece_617
    |>.append piece_629
    |>.append piece_638
    |>.append piece_645
    |>.append piece_651
    |>.append piece_658

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
