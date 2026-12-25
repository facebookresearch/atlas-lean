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
# Part 5 of the search

The machines 804 to 1032 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_804 : Part 804 18 := by search_part

theorem piece_822 : Part 822 20 := by search_part

theorem piece_842 (_ : Known 432808683386907648) : Part 842 17 := by search_part

theorem piece_859 : Part 859 10 := by search_part

theorem piece_869 : Part 869 9 := by search_part

theorem piece_878 (_ : Known 16437992752655360) : Part 878 10 := by search_part

theorem piece_888 : Part 888 11 := by search_part

theorem piece_899 : Part 899 14 := by search_part

theorem piece_913 : Part 913 13 := by search_part

theorem piece_926 : Part 926 10 := by search_part

theorem piece_936 : Part 936 6 := by search_part

theorem piece_942 : Part 942 6 := by search_part

theorem piece_948 : Part 948 7 := by search_part

theorem piece_955 : Part 955 8 := by search_part

theorem piece_963 : Part 963 18 := by search_part

theorem piece_981 (_ : Known 433021235846622208) : Part 981 10 := by search_part

theorem piece_991 (_ : Known 433092724570434560) (_ : Known 469086337217309696)
    (_ : Known 469086344733502464) : Part 991 14 := by search_part

theorem piece_1005 : Part 1005 15 := by search_part

theorem piece_1020 : Part 1020 13 := by search_part

/-- All pieces of this part. -/
theorem part5 (h₁ : Known 432808683386907648) (h₂ : Known 16437992752655360)
    (h₃ : Known 433021235846622208) (h₄ : Known 433092724570434560) (h₅ : Known 469086337217309696)
    (h₆ : Known 469086344733502464) : Part 804 229 :=
  piece_804
    |>.append piece_822
    |>.append (piece_842 h₁)
    |>.append piece_859
    |>.append piece_869
    |>.append (piece_878 h₂)
    |>.append piece_888
    |>.append piece_899
    |>.append piece_913
    |>.append piece_926
    |>.append piece_936
    |>.append piece_942
    |>.append piece_948
    |>.append piece_955
    |>.append piece_963
    |>.append (piece_981 h₃)
    |>.append (piece_991 h₄ h₅ h₆)
    |>.append piece_1005
    |>.append piece_1020

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
