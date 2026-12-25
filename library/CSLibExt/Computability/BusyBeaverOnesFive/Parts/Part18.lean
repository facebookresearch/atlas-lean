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
# Part 18 of the search

The machines 4380 to 4598 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_4380 : Part 4380 8 := by search_part

theorem piece_4388 : Part 4388 11 := by search_part

theorem piece_4399 : Part 4399 12 := by search_part

theorem piece_4411 (_ : Known 5250358390107136) : Part 4411 8 := by search_part

theorem piece_4419 : Part 4419 11 := by search_part

theorem piece_4430 : Part 4430 9 := by search_part

theorem piece_4439 : Part 4439 7 := by search_part

theorem piece_4446 : Part 4446 7 := by search_part

theorem piece_4453 : Part 4453 10 := by search_part

theorem piece_4463 : Part 4463 10 := by search_part

theorem piece_4473 : Part 4473 9 := by search_part

theorem piece_4482 : Part 4482 13 := by search_part

theorem piece_4495 : Part 4495 9 := by search_part

theorem piece_4504 : Part 4504 12 := by search_part

theorem piece_4516 : Part 4516 9 := by search_part

theorem piece_4525 : Part 4525 9 := by search_part

theorem piece_4534 : Part 4534 10 := by search_part

theorem piece_4544 : Part 4544 11 := by search_part

theorem piece_4555 : Part 4555 8 := by search_part

theorem piece_4563 : Part 4563 11 := by search_part

theorem piece_4574 : Part 4574 11 := by search_part

theorem piece_4585 : Part 4585 6 := by search_part

theorem piece_4591 (_ : Known 5934289050381312) : Part 4591 8 := by search_part

/-- All pieces of this part. -/
theorem part18 (h₁ : Known 5250358390107136) (h₂ : Known 5934289050381312) : Part 4380 219 :=
  piece_4380
    |>.append piece_4388
    |>.append piece_4399
    |>.append (piece_4411 h₁)
    |>.append piece_4419
    |>.append piece_4430
    |>.append piece_4439
    |>.append piece_4446
    |>.append piece_4453
    |>.append piece_4463
    |>.append piece_4473
    |>.append piece_4482
    |>.append piece_4495
    |>.append piece_4504
    |>.append piece_4516
    |>.append piece_4525
    |>.append piece_4534
    |>.append piece_4544
    |>.append piece_4555
    |>.append piece_4563
    |>.append piece_4574
    |>.append piece_4585
    |>.append (piece_4591 h₂)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
