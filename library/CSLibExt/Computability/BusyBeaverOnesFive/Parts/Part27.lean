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
# Part 27 of the search

The machines 6289 to 6438 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_6289 : Part 6289 5 := by search_part

theorem piece_6294 : Part 6294 4 := by search_part

theorem piece_6298 : Part 6298 5 := by search_part

theorem piece_6303 : Part 6303 7 := by search_part

theorem piece_6310 : Part 6310 10 := by search_part

theorem piece_6320 : Part 6320 8 := by search_part

theorem piece_6328 : Part 6328 8 := by search_part

theorem piece_6336 : Part 6336 7 := by search_part

theorem piece_6343 : Part 6343 6 := by search_part

theorem piece_6349 : Part 6349 4 := by search_part

theorem piece_6353 : Part 6353 4 := by search_part

theorem piece_6357 : Part 6357 6 := by search_part

theorem piece_6363 : Part 6363 6 := by search_part

theorem piece_6369 : Part 6369 8 := by search_part

theorem piece_6377 : Part 6377 7 := by search_part

theorem piece_6384 : Part 6384 7 := by search_part

theorem piece_6391 : Part 6391 5 := by search_part

theorem piece_6396 : Part 6396 5 := by search_part

theorem piece_6401 : Part 6401 4 := by search_part

theorem piece_6405 : Part 6405 4 := by search_part

theorem piece_6409 : Part 6409 5 := by search_part

theorem piece_6414 : Part 6414 7 := by search_part

theorem piece_6421 (_ : Known 258980500278586368) : Part 6421 10 := by search_part

theorem piece_6431 : Part 6431 8 := by search_part

/-- All pieces of this part. -/
theorem part27 (h₁ : Known 258980500278586368) : Part 6289 150 :=
  piece_6289
    |>.append piece_6294
    |>.append piece_6298
    |>.append piece_6303
    |>.append piece_6310
    |>.append piece_6320
    |>.append piece_6328
    |>.append piece_6336
    |>.append piece_6343
    |>.append piece_6349
    |>.append piece_6353
    |>.append piece_6357
    |>.append piece_6363
    |>.append piece_6369
    |>.append piece_6377
    |>.append piece_6384
    |>.append piece_6391
    |>.append piece_6396
    |>.append piece_6401
    |>.append piece_6405
    |>.append piece_6409
    |>.append piece_6414
    |>.append (piece_6421 h₁)
    |>.append piece_6431

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
