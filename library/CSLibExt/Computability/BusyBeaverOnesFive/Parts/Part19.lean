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
# Part 19 of the search

The machines 4599 to 4777 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_4599 : Part 4599 7 := by search_part

theorem piece_4606 : Part 4606 7 := by search_part

theorem piece_4613 : Part 4613 12 := by search_part

theorem piece_4625 : Part 4625 10 := by search_part

theorem piece_4635 : Part 4635 11 := by search_part

theorem piece_4646 : Part 4646 12 := by search_part

theorem piece_4658 : Part 4658 8 := by search_part

theorem piece_4666 : Part 4666 11 := by search_part

theorem piece_4677 : Part 4677 11 := by search_part

theorem piece_4688 : Part 4688 10 := by search_part

theorem piece_4698 : Part 4698 11 := by search_part

theorem piece_4709 : Part 4709 12 := by search_part

theorem piece_4721 : Part 4721 12 := by search_part

theorem piece_4733 : Part 4733 7 := by search_part

theorem piece_4740 : Part 4740 5 := by search_part

theorem piece_4745 : Part 4745 5 := by search_part

theorem piece_4750 : Part 4750 5 := by search_part

theorem piece_4755 : Part 4755 9 := by search_part

theorem piece_4764 : Part 4764 7 := by search_part

theorem piece_4771 : Part 4771 7 := by search_part

/-- All pieces of this part. -/
theorem part19 : Part 4599 179 :=
  piece_4599
    |>.append piece_4606
    |>.append piece_4613
    |>.append piece_4625
    |>.append piece_4635
    |>.append piece_4646
    |>.append piece_4658
    |>.append piece_4666
    |>.append piece_4677
    |>.append piece_4688
    |>.append piece_4698
    |>.append piece_4709
    |>.append piece_4721
    |>.append piece_4733
    |>.append piece_4740
    |>.append piece_4745
    |>.append piece_4750
    |>.append piece_4755
    |>.append piece_4764
    |>.append piece_4771

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
