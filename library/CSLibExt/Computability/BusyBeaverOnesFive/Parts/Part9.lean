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
# Part 9 of the search

The machines 1763 to 2008 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_1763 : Part 1763 8 := by search_part

theorem piece_1771 : Part 1771 8 := by search_part

theorem piece_1779 : Part 1779 9 := by search_part

theorem piece_1788 : Part 1788 13 := by search_part

theorem piece_1801 : Part 1801 11 := by search_part

theorem piece_1812 : Part 1812 8 := by search_part

theorem piece_1820 : Part 1820 11 := by search_part

theorem piece_1831 : Part 1831 10 := by search_part

theorem piece_1841 : Part 1841 9 := by search_part

theorem piece_1850 : Part 1850 9 := by search_part

theorem piece_1859 : Part 1859 6 := by search_part

theorem piece_1865 : Part 1865 6 := by search_part

theorem piece_1871 : Part 1871 5 := by search_part

theorem piece_1876 : Part 1876 6 := by search_part

theorem piece_1882 (_ : Known 442502116275661824) : Part 1882 5 := by search_part

theorem piece_1887 : Part 1887 8 := by search_part

theorem piece_1895 : Part 1895 9 := by search_part

theorem piece_1904 : Part 1904 5 := by search_part

theorem piece_1909 : Part 1909 5 := by search_part

theorem piece_1914 : Part 1914 5 := by search_part

theorem piece_1919 : Part 1919 24 := by search_part

theorem piece_1943 : Part 1943 10 := by search_part

theorem piece_1953 : Part 1953 17 := by search_part

theorem piece_1970 : Part 1970 16 := by search_part

theorem piece_1986 : Part 1986 23 := by search_part

/-- All pieces of this part. -/
theorem part9 (h₁ : Known 442502116275661824) : Part 1763 246 :=
  piece_1763
    |>.append piece_1771
    |>.append piece_1779
    |>.append piece_1788
    |>.append piece_1801
    |>.append piece_1812
    |>.append piece_1820
    |>.append piece_1831
    |>.append piece_1841
    |>.append piece_1850
    |>.append piece_1859
    |>.append piece_1865
    |>.append piece_1871
    |>.append piece_1876
    |>.append (piece_1882 h₁)
    |>.append piece_1887
    |>.append piece_1895
    |>.append piece_1904
    |>.append piece_1909
    |>.append piece_1914
    |>.append piece_1919
    |>.append piece_1943
    |>.append piece_1953
    |>.append piece_1970
    |>.append piece_1986

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
