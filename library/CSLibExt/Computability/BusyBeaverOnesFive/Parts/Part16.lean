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
# Part 16 of the search

The machines 3848 to 4156 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_3848 : Part 3848 14 := by search_part

theorem piece_3862 : Part 3862 8 := by search_part

theorem piece_3870 : Part 3870 9 := by search_part

theorem piece_3879 : Part 3879 11 := by search_part

theorem piece_3890 : Part 3890 20 := by search_part

theorem piece_3910 : Part 3910 11 := by search_part

theorem piece_3921 : Part 3921 13 := by search_part

theorem piece_3934 : Part 3934 9 := by search_part

theorem piece_3943 : Part 3943 11 := by search_part

theorem piece_3954 : Part 3954 16 := by search_part

theorem piece_3970 : Part 3970 14 := by search_part

theorem piece_3984 : Part 3984 15 := by search_part

theorem piece_3999 : Part 3999 20 := by search_part

theorem piece_4019 (_ : Known 433021235842427904) : Part 4019 10 := by search_part

theorem piece_4029 : Part 4029 13 := by search_part

theorem piece_4042 : Part 4042 14 := by search_part

theorem piece_4056 : Part 4056 17 := by search_part

theorem piece_4073 : Part 4073 10 := by search_part

theorem piece_4083 : Part 4083 7 := by search_part

theorem piece_4090 : Part 4090 10 := by search_part

theorem piece_4100 : Part 4100 12 := by search_part

theorem piece_4112 : Part 4112 19 := by search_part

theorem piece_4131 : Part 4131 13 := by search_part

theorem piece_4144 : Part 4144 13 := by search_part

/-- All pieces of this part. -/
theorem part16 (h₁ : Known 433021235842427904) : Part 3848 309 :=
  piece_3848
    |>.append piece_3862
    |>.append piece_3870
    |>.append piece_3879
    |>.append piece_3890
    |>.append piece_3910
    |>.append piece_3921
    |>.append piece_3934
    |>.append piece_3943
    |>.append piece_3954
    |>.append piece_3970
    |>.append piece_3984
    |>.append piece_3999
    |>.append (piece_4019 h₁)
    |>.append piece_4029
    |>.append piece_4042
    |>.append piece_4056
    |>.append piece_4073
    |>.append piece_4083
    |>.append piece_4090
    |>.append piece_4100
    |>.append piece_4112
    |>.append piece_4131
    |>.append piece_4144

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
