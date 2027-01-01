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
# Part 28 of the search

The machines 6439 to 6568 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_6439 : Part 6439 9 := by search_part

theorem piece_6448 : Part 6448 7 := by search_part

theorem piece_6455 : Part 6455 6 := by search_part

theorem piece_6461 : Part 6461 3 := by search_part

theorem piece_6464 : Part 6464 5 := by search_part

theorem piece_6469 : Part 6469 5 := by search_part

theorem piece_6474 : Part 6474 5 := by search_part

theorem piece_6479 : Part 6479 6 := by search_part

theorem piece_6485 : Part 6485 6 := by search_part

theorem piece_6491 : Part 6491 6 := by search_part

theorem piece_6497 : Part 6497 4 := by search_part

theorem piece_6501 : Part 6501 4 := by search_part

theorem piece_6505 : Part 6505 5 := by search_part

theorem piece_6510 : Part 6510 6 := by search_part

theorem piece_6516 (_ : Known 762502538722618368) : Part 6516 6 := by search_part

theorem piece_6522 (_ : Known 762398717482609664) (_ : Known 762645008087231488)
    : Part 6522 7 := by search_part

theorem piece_6529 (_ : Known 764685069506325504) : Part 6529 7 := by search_part

theorem piece_6536 : Part 6536 5 := by search_part

theorem piece_6541 : Part 6541 6 := by search_part

theorem piece_6547 : Part 6547 7 := by search_part

theorem piece_6554 : Part 6554 8 := by search_part

theorem piece_6562 : Part 6562 7 := by search_part

/-- All pieces of this part. -/
theorem part28 (h₁ : Known 762502538722618368) (h₂ : Known 762398717482609664)
    (h₃ : Known 762645008087231488) (h₄ : Known 764685069506325504) : Part 6439 130 :=
  piece_6439
    |>.append piece_6448
    |>.append piece_6455
    |>.append piece_6461
    |>.append piece_6464
    |>.append piece_6469
    |>.append piece_6474
    |>.append piece_6479
    |>.append piece_6485
    |>.append piece_6491
    |>.append piece_6497
    |>.append piece_6501
    |>.append piece_6505
    |>.append piece_6510
    |>.append (piece_6516 h₁)
    |>.append (piece_6522 h₂ h₃)
    |>.append (piece_6529 h₄)
    |>.append piece_6536
    |>.append piece_6541
    |>.append piece_6547
    |>.append piece_6554
    |>.append piece_6562

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
