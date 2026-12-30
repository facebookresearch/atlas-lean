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
# Part 4 of the search

The machines 666 to 803 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_666 : Part 666 7 := by search_part

theorem piece_673 : Part 673 6 := by search_part

theorem piece_679 : Part 679 5 := by search_part

theorem piece_684 : Part 684 4 := by search_part

theorem piece_688 : Part 688 4 := by search_part

theorem piece_692 (_ : Known 366608772643302400) : Part 692 4 := by search_part

theorem piece_696 (_ : Known 180518286511451136) : Part 696 4 := by search_part

theorem piece_700 : Part 700 3 := by search_part

theorem piece_703 : Part 703 3 := by search_part

theorem piece_706 : Part 706 3 := by search_part

theorem piece_709 : Part 709 3 := by search_part

theorem piece_712 (_ : Known 180308348676385792) : Part 712 4 := by search_part

theorem piece_716 : Part 716 6 := by search_part

theorem piece_722 (_ : Known 402674163555380224) : Part 722 7 := by search_part

theorem piece_729 : Part 729 4 := by search_part

theorem piece_733 : Part 733 4 := by search_part

theorem piece_737 : Part 737 4 := by search_part

theorem piece_741 (_ : Known 222109065004198912) (_ : Known 222601646213442560)
    : Part 741 3 := by search_part

theorem piece_744 (_ : Known 329914188718844928) : Part 744 10 := by search_part

theorem piece_754 (_ : Known 587725846146132992) : Part 754 17 := by search_part

theorem piece_771 (_ : Known 216781368625703936) (_ : Known 9329820235901952)
    : Part 771 21 := by search_part

theorem piece_792 : Part 792 12 := by search_part

/-- All pieces of this part. -/
theorem part4 (h₁ : Known 366608772643302400) (h₂ : Known 180518286511451136)
    (h₃ : Known 180308348676385792) (h₄ : Known 402674163555380224) (h₅ : Known 222109065004198912)
    (h₆ : Known 222601646213442560) (h₇ : Known 329914188718844928) (h₈ : Known 587725846146132992)
    (h₉ : Known 216781368625703936) (h₁₀ : Known 9329820235901952) : Part 666 138 :=
  piece_666
    |>.append piece_673
    |>.append piece_679
    |>.append piece_684
    |>.append piece_688
    |>.append (piece_692 h₁)
    |>.append (piece_696 h₂)
    |>.append piece_700
    |>.append piece_703
    |>.append piece_706
    |>.append piece_709
    |>.append (piece_712 h₃)
    |>.append piece_716
    |>.append (piece_722 h₄)
    |>.append piece_729
    |>.append piece_733
    |>.append piece_737
    |>.append (piece_741 h₅ h₆)
    |>.append (piece_744 h₇)
    |>.append (piece_754 h₈)
    |>.append (piece_771 h₉ h₁₀)
    |>.append piece_792

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
