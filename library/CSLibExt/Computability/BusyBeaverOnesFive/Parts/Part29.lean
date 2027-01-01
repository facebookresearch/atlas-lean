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
# Part 29 of the search

The machines 6569 to 6800 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_6569 (_ : Known 836971925673782272) : Part 6569 4 := by search_part

theorem piece_6573 (_ : Known 440513854580665344) : Part 6573 3 := by search_part

theorem piece_6576 : Part 6576 8 := by search_part

theorem piece_6584 (_ : Known 16122697022057472) : Part 6584 7 := by search_part

theorem piece_6591 : Part 6591 9 := by search_part

theorem piece_6600 : Part 6600 12 := by search_part

theorem piece_6612 : Part 6612 6 := by search_part

theorem piece_6618 : Part 6618 10 := by search_part

theorem piece_6628 : Part 6628 12 := by search_part

theorem piece_6640 (_ : Known 273890019885722624) : Part 6640 15 := by search_part

theorem piece_6655 : Part 6655 10 := by search_part

theorem piece_6665 : Part 6665 16 := by search_part

theorem piece_6681 : Part 6681 11 := by search_part

theorem piece_6692 : Part 6692 15 := by search_part

theorem piece_6707 : Part 6707 12 := by search_part

theorem piece_6719 : Part 6719 24 := by search_part

theorem piece_6743 : Part 6743 5 := by search_part

theorem piece_6748 : Part 6748 8 := by search_part

theorem piece_6756 : Part 6756 9 := by search_part

theorem piece_6765 : Part 6765 8 := by search_part

theorem piece_6773 : Part 6773 10 := by search_part

theorem piece_6783 : Part 6783 9 := by search_part

theorem piece_6792 : Part 6792 9 := by search_part

/-- All pieces of this part. -/
theorem part29 (h₁ : Known 836971925673782272) (h₂ : Known 440513854580665344)
    (h₃ : Known 16122697022057472) (h₄ : Known 273890019885722624) : Part 6569 232 :=
  piece_6569 h₁
    |>.append (piece_6573 h₂)
    |>.append piece_6576
    |>.append (piece_6584 h₃)
    |>.append piece_6591
    |>.append piece_6600
    |>.append piece_6612
    |>.append piece_6618
    |>.append piece_6628
    |>.append (piece_6640 h₄)
    |>.append piece_6655
    |>.append piece_6665
    |>.append piece_6681
    |>.append piece_6692
    |>.append piece_6707
    |>.append piece_6719
    |>.append piece_6743
    |>.append piece_6748
    |>.append piece_6756
    |>.append piece_6765
    |>.append piece_6773
    |>.append piece_6783
    |>.append piece_6792

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
