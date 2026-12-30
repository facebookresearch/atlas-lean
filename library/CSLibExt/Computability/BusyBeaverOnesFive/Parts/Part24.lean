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
# Part 24 of the search

The machines 5735 to 5951 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_5735 : Part 5735 8 := by search_part

theorem piece_5743 : Part 5743 7 := by search_part

theorem piece_5750 : Part 5750 8 := by search_part

theorem piece_5758 : Part 5758 10 := by search_part

theorem piece_5768 : Part 5768 8 := by search_part

theorem piece_5776 : Part 5776 6 := by search_part

theorem piece_5782 : Part 5782 5 := by search_part

theorem piece_5787 : Part 5787 4 := by search_part

theorem piece_5791 : Part 5791 5 := by search_part

theorem piece_5796 (_ : Known 18301735427255296) : Part 5796 4 := by search_part

theorem piece_5800 : Part 5800 6 := by search_part

theorem piece_5806 : Part 5806 10 := by search_part

theorem piece_5816 : Part 5816 10 := by search_part

theorem piece_5826 : Part 5826 6 := by search_part

theorem piece_5832 (_ : Known 19464195201543168) : Part 5832 6 := by search_part

theorem piece_5838 : Part 5838 8 := by search_part

theorem piece_5846 : Part 5846 12 := by search_part

theorem piece_5858 : Part 5858 11 := by search_part

theorem piece_5869 : Part 5869 8 := by search_part

theorem piece_5877 : Part 5877 11 := by search_part

theorem piece_5888 : Part 5888 9 := by search_part

theorem piece_5897 : Part 5897 8 := by search_part

theorem piece_5905 : Part 5905 9 := by search_part

theorem piece_5914 : Part 5914 19 := by search_part

theorem piece_5933 : Part 5933 19 := by search_part

/-- All pieces of this part. -/
theorem part24 (h₁ : Known 18301735427255296) (h₂ : Known 19464195201543168) : Part 5735 217 :=
  piece_5735
    |>.append piece_5743
    |>.append piece_5750
    |>.append piece_5758
    |>.append piece_5768
    |>.append piece_5776
    |>.append piece_5782
    |>.append piece_5787
    |>.append piece_5791
    |>.append (piece_5796 h₁)
    |>.append piece_5800
    |>.append piece_5806
    |>.append piece_5816
    |>.append piece_5826
    |>.append (piece_5832 h₂)
    |>.append piece_5838
    |>.append piece_5846
    |>.append piece_5858
    |>.append piece_5869
    |>.append piece_5877
    |>.append piece_5888
    |>.append piece_5897
    |>.append piece_5905
    |>.append piece_5914
    |>.append piece_5933

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
