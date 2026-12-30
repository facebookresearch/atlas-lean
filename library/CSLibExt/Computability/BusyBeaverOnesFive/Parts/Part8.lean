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
# Part 8 of the search

The machines 1475 to 1762 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_1475 (_ : Known 512591689019304960) : Part 1475 15 := by search_part

theorem piece_1490 : Part 1490 15 := by search_part

theorem piece_1505 : Part 1505 13 := by search_part

theorem piece_1518 (_ : Known 513434002604370944) : Part 1518 8 := by search_part

theorem piece_1526 : Part 1526 7 := by search_part

theorem piece_1533 : Part 1533 9 := by search_part

theorem piece_1542 (_ : Known 295750520840367104) : Part 1542 9 := by search_part

theorem piece_1551 : Part 1551 17 := by search_part

theorem piece_1568 : Part 1568 14 := by search_part

theorem piece_1582 : Part 1582 13 := by search_part

theorem piece_1595 : Part 1595 8 := by search_part

theorem piece_1603 : Part 1603 13 := by search_part

theorem piece_1616 : Part 1616 12 := by search_part

theorem piece_1628 : Part 1628 17 := by search_part

theorem piece_1645 : Part 1645 18 := by search_part

theorem piece_1663 : Part 1663 16 := by search_part

theorem piece_1679 : Part 1679 15 := by search_part

theorem piece_1694 : Part 1694 20 := by search_part

theorem piece_1714 : Part 1714 11 := by search_part

theorem piece_1725 : Part 1725 9 := by search_part

theorem piece_1734 (_ : Known 512858112016788480) : Part 1734 11 := by search_part

theorem piece_1745 : Part 1745 10 := by search_part

theorem piece_1755 : Part 1755 8 := by search_part

/-- All pieces of this part. -/
theorem part8 (h₁ : Known 512591689019304960) (h₂ : Known 513434002604370944)
    (h₃ : Known 295750520840367104) (h₄ : Known 512858112016788480) : Part 1475 288 :=
  piece_1475 h₁
    |>.append piece_1490
    |>.append piece_1505
    |>.append (piece_1518 h₂)
    |>.append piece_1526
    |>.append piece_1533
    |>.append (piece_1542 h₃)
    |>.append piece_1551
    |>.append piece_1568
    |>.append piece_1582
    |>.append piece_1595
    |>.append piece_1603
    |>.append piece_1616
    |>.append piece_1628
    |>.append piece_1645
    |>.append piece_1663
    |>.append piece_1679
    |>.append piece_1694
    |>.append piece_1714
    |>.append piece_1725
    |>.append (piece_1734 h₄)
    |>.append piece_1745
    |>.append piece_1755

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
