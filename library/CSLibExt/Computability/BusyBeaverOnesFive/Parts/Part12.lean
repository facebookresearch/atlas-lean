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
# Part 12 of the search

The machines 2663 to 2962 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_2663 : Part 2663 12 := by search_part

theorem piece_2675 : Part 2675 17 := by search_part

theorem piece_2692 : Part 2692 13 := by search_part

theorem piece_2705 : Part 2705 15 := by search_part

theorem piece_2720 (_ : Known 439897372724571136) : Part 2720 19 := by search_part

theorem piece_2739 : Part 2739 9 := by search_part

theorem piece_2748 : Part 2748 7 := by search_part

theorem piece_2755 : Part 2755 11 := by search_part

theorem piece_2766 : Part 2766 13 := by search_part

theorem piece_2779 : Part 2779 13 := by search_part

theorem piece_2792 : Part 2792 21 := by search_part

theorem piece_2813 : Part 2813 6 := by search_part

theorem piece_2819 (_ : Known 144719527940631552) (_ : Known 396533804471593984)
    (_ : Known 576677789599968256) : Part 2819 9 := by search_part

theorem piece_2828 : Part 2828 16 := by search_part

theorem piece_2844 : Part 2844 14 := by search_part

theorem piece_2858 : Part 2858 13 := by search_part

theorem piece_2871 : Part 2871 14 := by search_part

theorem piece_2885 : Part 2885 24 := by search_part

theorem piece_2909 : Part 2909 22 := by search_part

theorem piece_2931 : Part 2931 20 := by search_part

theorem piece_2951 : Part 2951 12 := by search_part

/-- All pieces of this part. -/
theorem part12 (h₁ : Known 439897372724571136) (h₂ : Known 144719527940631552)
    (h₃ : Known 396533804471593984) (h₄ : Known 576677789599968256) : Part 2663 300 :=
  piece_2663
    |>.append piece_2675
    |>.append piece_2692
    |>.append piece_2705
    |>.append (piece_2720 h₁)
    |>.append piece_2739
    |>.append piece_2748
    |>.append piece_2755
    |>.append piece_2766
    |>.append piece_2779
    |>.append piece_2792
    |>.append piece_2813
    |>.append (piece_2819 h₂ h₃ h₄)
    |>.append piece_2828
    |>.append piece_2844
    |>.append piece_2858
    |>.append piece_2871
    |>.append piece_2885
    |>.append piece_2909
    |>.append piece_2931
    |>.append piece_2951

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
