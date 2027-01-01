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
# Part 23 of the search

The machines 5524 to 5734 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_5524 : Part 5524 8 := by search_part

theorem piece_5532 : Part 5532 9 := by search_part

theorem piece_5541 : Part 5541 13 := by search_part

theorem piece_5554 (_ : Known 289047505974471680) : Part 5554 10 := by search_part

theorem piece_5564 : Part 5564 11 := by search_part

theorem piece_5575 : Part 5575 13 := by search_part

theorem piece_5588 : Part 5588 9 := by search_part

theorem piece_5597 : Part 5597 10 := by search_part

theorem piece_5607 : Part 5607 11 := by search_part

theorem piece_5618 : Part 5618 11 := by search_part

theorem piece_5629 : Part 5629 8 := by search_part

theorem piece_5637 : Part 5637 8 := by search_part

theorem piece_5645 : Part 5645 12 := by search_part

theorem piece_5657 : Part 5657 10 := by search_part

theorem piece_5667 : Part 5667 12 := by search_part

theorem piece_5679 : Part 5679 10 := by search_part

theorem piece_5689 : Part 5689 14 := by search_part

theorem piece_5703 : Part 5703 11 := by search_part

theorem piece_5714 : Part 5714 10 := by search_part

theorem piece_5724 : Part 5724 11 := by search_part

/-- All pieces of this part. -/
theorem part23 (h₁ : Known 289047505974471680) : Part 5524 211 :=
  piece_5524
    |>.append piece_5532
    |>.append piece_5541
    |>.append (piece_5554 h₁)
    |>.append piece_5564
    |>.append piece_5575
    |>.append piece_5588
    |>.append piece_5597
    |>.append piece_5607
    |>.append piece_5618
    |>.append piece_5629
    |>.append piece_5637
    |>.append piece_5645
    |>.append piece_5657
    |>.append piece_5667
    |>.append piece_5679
    |>.append piece_5689
    |>.append piece_5703
    |>.append piece_5714
    |>.append piece_5724

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
