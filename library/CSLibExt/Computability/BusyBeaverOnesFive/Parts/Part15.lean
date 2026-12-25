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
# Part 15 of the search

The machines 3607 to 3847 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_3607 : Part 3607 17 := by search_part

theorem piece_3624 : Part 3624 11 := by search_part

theorem piece_3635 : Part 3635 10 := by search_part

theorem piece_3645 : Part 3645 9 := by search_part

theorem piece_3654 (_ : Known 726752636277107712) : Part 3654 13 := by search_part

theorem piece_3667 : Part 3667 10 := by search_part

theorem piece_3677 : Part 3677 15 := by search_part

theorem piece_3692 : Part 3692 9 := by search_part

theorem piece_3701 : Part 3701 9 := by search_part

theorem piece_3710 : Part 3710 13 := by search_part

theorem piece_3723 : Part 3723 6 := by search_part

theorem piece_3729 : Part 3729 8 := by search_part

theorem piece_3737 : Part 3737 5 := by search_part

theorem piece_3742 : Part 3742 10 := by search_part

theorem piece_3752 (_ : Known 540738211632753664) : Part 3752 8 := by search_part

theorem piece_3760 : Part 3760 5 := by search_part

theorem piece_3765 : Part 3765 11 := by search_part

theorem piece_3776 : Part 3776 13 := by search_part

theorem piece_3789 : Part 3789 10 := by search_part

theorem piece_3799 : Part 3799 13 := by search_part

theorem piece_3812 (_ : Known 381373310585711616) : Part 3812 14 := by search_part

theorem piece_3826 : Part 3826 7 := by search_part

theorem piece_3833 : Part 3833 8 := by search_part

theorem piece_3841 : Part 3841 7 := by search_part

/-- All pieces of this part. -/
theorem part15 (h₁ : Known 726752636277107712) (h₂ : Known 540738211632753664)
    (h₃ : Known 381373310585711616) : Part 3607 241 :=
  piece_3607
    |>.append piece_3624
    |>.append piece_3635
    |>.append piece_3645
    |>.append (piece_3654 h₁)
    |>.append piece_3667
    |>.append piece_3677
    |>.append piece_3692
    |>.append piece_3701
    |>.append piece_3710
    |>.append piece_3723
    |>.append piece_3729
    |>.append piece_3737
    |>.append piece_3742
    |>.append (piece_3752 h₂)
    |>.append piece_3760
    |>.append piece_3765
    |>.append piece_3776
    |>.append piece_3789
    |>.append piece_3799
    |>.append (piece_3812 h₃)
    |>.append piece_3826
    |>.append piece_3833
    |>.append piece_3841

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
