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
# Part 30 of the search

The machines 6801 to 7012 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_6801 : Part 6801 9 := by search_part

theorem piece_6810 : Part 6810 15 := by search_part

theorem piece_6825 : Part 6825 16 := by search_part

theorem piece_6841 : Part 6841 13 := by search_part

theorem piece_6854 : Part 6854 6 := by search_part

theorem piece_6860 : Part 6860 8 := by search_part

theorem piece_6868 : Part 6868 10 := by search_part

theorem piece_6878 : Part 6878 6 := by search_part

theorem piece_6884 : Part 6884 15 := by search_part

theorem piece_6899 : Part 6899 14 := by search_part

theorem piece_6913 : Part 6913 16 := by search_part

theorem piece_6929 : Part 6929 14 := by search_part

theorem piece_6943 : Part 6943 7 := by search_part

theorem piece_6950 : Part 6950 4 := by search_part

theorem piece_6954 : Part 6954 3 := by search_part

theorem piece_6957 : Part 6957 5 := by search_part

theorem piece_6962 : Part 6962 5 := by search_part

theorem piece_6967 : Part 6967 6 := by search_part

theorem piece_6973 : Part 6973 5 := by search_part

theorem piece_6978 (_ : Known 835427102107577344) : Part 6978 6 := by search_part

theorem piece_6984 : Part 6984 8 := by search_part

theorem piece_6992 : Part 6992 4 := by search_part

theorem piece_6996 : Part 6996 4 := by search_part

theorem piece_7000 : Part 7000 7 := by search_part

theorem piece_7007 : Part 7007 6 := by search_part

/-- All pieces of this part. -/
theorem part30 (h₁ : Known 835427102107577344) : Part 6801 212 :=
  piece_6801
    |>.append piece_6810
    |>.append piece_6825
    |>.append piece_6841
    |>.append piece_6854
    |>.append piece_6860
    |>.append piece_6868
    |>.append piece_6878
    |>.append piece_6884
    |>.append piece_6899
    |>.append piece_6913
    |>.append piece_6929
    |>.append piece_6943
    |>.append piece_6950
    |>.append piece_6954
    |>.append piece_6957
    |>.append piece_6962
    |>.append piece_6967
    |>.append piece_6973
    |>.append (piece_6978 h₁)
    |>.append piece_6984
    |>.append piece_6992
    |>.append piece_6996
    |>.append piece_7000
    |>.append piece_7007

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
