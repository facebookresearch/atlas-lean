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
# Part 20 of the search

The machines 4778 to 5030 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_4778 : Part 4778 8 := by search_part

theorem piece_4786 : Part 4786 15 := by search_part

theorem piece_4801 : Part 4801 8 := by search_part

theorem piece_4809 : Part 4809 9 := by search_part

theorem piece_4818 : Part 4818 9 := by search_part

theorem piece_4827 (_ : Known 159561580086012928) (_ : Known 411763159218760704)
    (_ : Known 419644458566659072) : Part 4827 7 := by search_part

theorem piece_4834 (_ : Known 9162717417581568) : Part 4834 11 := by search_part

theorem piece_4845 : Part 4845 8 := by search_part

theorem piece_4853 : Part 4853 11 := by search_part

theorem piece_4864 (_ : Known 159903358081641472) (_ : Known 324529935741430784)
    (_ : Known 806161109086710784) : Part 4864 11 := by search_part

theorem piece_4875 : Part 4875 10 := by search_part

theorem piece_4885 : Part 4885 8 := by search_part

theorem piece_4893 : Part 4893 16 := by search_part

theorem piece_4909 : Part 4909 14 := by search_part

theorem piece_4923 : Part 4923 8 := by search_part

theorem piece_4931 : Part 4931 13 := by search_part

theorem piece_4944 : Part 4944 12 := by search_part

theorem piece_4956 : Part 4956 16 := by search_part

theorem piece_4972 : Part 4972 12 := by search_part

theorem piece_4984 : Part 4984 16 := by search_part

theorem piece_5000 : Part 5000 21 := by search_part

theorem piece_5021 : Part 5021 10 := by search_part

/-- All pieces of this part. -/
theorem part20 (h₁ : Known 159561580086012928) (h₂ : Known 411763159218760704)
    (h₃ : Known 419644458566659072) (h₄ : Known 9162717417581568) (h₅ : Known 159903358081641472)
    (h₆ : Known 324529935741430784) (h₇ : Known 806161109086710784) : Part 4778 253 :=
  piece_4778
    |>.append piece_4786
    |>.append piece_4801
    |>.append piece_4809
    |>.append piece_4818
    |>.append (piece_4827 h₁ h₂ h₃)
    |>.append (piece_4834 h₄)
    |>.append piece_4845
    |>.append piece_4853
    |>.append (piece_4864 h₅ h₆ h₇)
    |>.append piece_4875
    |>.append piece_4885
    |>.append piece_4893
    |>.append piece_4909
    |>.append piece_4923
    |>.append piece_4931
    |>.append piece_4944
    |>.append piece_4956
    |>.append piece_4972
    |>.append piece_4984
    |>.append piece_5000
    |>.append piece_5021

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
