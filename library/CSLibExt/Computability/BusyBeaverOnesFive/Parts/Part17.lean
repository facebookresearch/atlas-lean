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
# Part 17 of the search

The machines 4157 to 4379 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_4157 : Part 4157 19 := by search_part

theorem piece_4176 : Part 4176 16 := by search_part

theorem piece_4192 : Part 4192 19 := by search_part

theorem piece_4211 : Part 4211 20 := by search_part

theorem piece_4231 (_ : Known 577207544354941952) : Part 4231 9 := by search_part

theorem piece_4240 (_ : Known 585086440065149952) : Part 4240 6 := by search_part

theorem piece_4246 : Part 4246 9 := by search_part

theorem piece_4255 : Part 4255 11 := by search_part

theorem piece_4266 : Part 4266 9 := by search_part

theorem piece_4275 : Part 4275 8 := by search_part

theorem piece_4283 : Part 4283 7 := by search_part

theorem piece_4290 : Part 4290 9 := by search_part

theorem piece_4299 : Part 4299 10 := by search_part

theorem piece_4309 : Part 4309 11 := by search_part

theorem piece_4320 : Part 4320 9 := by search_part

theorem piece_4329 : Part 4329 6 := by search_part

theorem piece_4335 : Part 4335 8 := by search_part

theorem piece_4343 : Part 4343 6 := by search_part

theorem piece_4349 : Part 4349 10 := by search_part

theorem piece_4359 : Part 4359 7 := by search_part

theorem piece_4366 : Part 4366 7 := by search_part

theorem piece_4373 : Part 4373 7 := by search_part

/-- All pieces of this part. -/
theorem part17 (h₁ : Known 577207544354941952) (h₂ : Known 585086440065149952) : Part 4157 223 :=
  piece_4157
    |>.append piece_4176
    |>.append piece_4192
    |>.append piece_4211
    |>.append (piece_4231 h₁)
    |>.append (piece_4240 h₂)
    |>.append piece_4246
    |>.append piece_4255
    |>.append piece_4266
    |>.append piece_4275
    |>.append piece_4283
    |>.append piece_4290
    |>.append piece_4299
    |>.append piece_4309
    |>.append piece_4320
    |>.append piece_4329
    |>.append piece_4335
    |>.append piece_4343
    |>.append piece_4349
    |>.append piece_4359
    |>.append piece_4366
    |>.append piece_4373

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
