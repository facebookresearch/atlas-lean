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
# Part 22 of the search

The machines 5331 to 5523 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_5331 : Part 5331 7 := by search_part

theorem piece_5338 : Part 5338 6 := by search_part

theorem piece_5344 (_ : Known 555094224846564352) : Part 5344 7 := by search_part

theorem piece_5351 : Part 5351 8 := by search_part

theorem piece_5359 : Part 5359 8 := by search_part

theorem piece_5367 : Part 5367 6 := by search_part

theorem piece_5373 : Part 5373 8 := by search_part

theorem piece_5381 : Part 5381 9 := by search_part

theorem piece_5390 : Part 5390 8 := by search_part

theorem piece_5398 : Part 5398 12 := by search_part

theorem piece_5410 : Part 5410 9 := by search_part

theorem piece_5419 : Part 5419 7 := by search_part

theorem piece_5426 : Part 5426 8 := by search_part

theorem piece_5434 : Part 5434 9 := by search_part

theorem piece_5443 : Part 5443 10 := by search_part

theorem piece_5453 : Part 5453 8 := by search_part

theorem piece_5461 : Part 5461 11 := by search_part

theorem piece_5472 : Part 5472 9 := by search_part

theorem piece_5481 : Part 5481 10 := by search_part

theorem piece_5491 : Part 5491 10 := by search_part

theorem piece_5501 : Part 5501 14 := by search_part

theorem piece_5515 : Part 5515 9 := by search_part

/-- All pieces of this part. -/
theorem part22 (h₁ : Known 555094224846564352) : Part 5331 193 :=
  piece_5331
    |>.append piece_5338
    |>.append (piece_5344 h₁)
    |>.append piece_5351
    |>.append piece_5359
    |>.append piece_5367
    |>.append piece_5373
    |>.append piece_5381
    |>.append piece_5390
    |>.append piece_5398
    |>.append piece_5410
    |>.append piece_5419
    |>.append piece_5426
    |>.append piece_5434
    |>.append piece_5443
    |>.append piece_5453
    |>.append piece_5461
    |>.append piece_5472
    |>.append piece_5481
    |>.append piece_5491
    |>.append piece_5501
    |>.append piece_5515

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
