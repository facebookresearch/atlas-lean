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
# Part 26 of the search

The machines 6158 to 6288 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_6158 : Part 6158 11 := by search_part

theorem piece_6169 : Part 6169 4 := by search_part

theorem piece_6173 : Part 6173 4 := by search_part

theorem piece_6177 : Part 6177 4 := by search_part

theorem piece_6181 : Part 6181 4 := by search_part

theorem piece_6185 : Part 6185 4 := by search_part

theorem piece_6189 : Part 6189 2 := by search_part

theorem piece_6191 : Part 6191 5 := by search_part

theorem piece_6196 : Part 6196 4 := by search_part

theorem piece_6200 : Part 6200 7 := by search_part

theorem piece_6207 : Part 6207 7 := by search_part

theorem piece_6214 : Part 6214 4 := by search_part

theorem piece_6218 (_ : Known 8102908400348160) : Part 6218 4 := by search_part

theorem piece_6222 : Part 6222 5 := by search_part

theorem piece_6227 : Part 6227 4 := by search_part

theorem piece_6231 : Part 6231 5 := by search_part

theorem piece_6236 : Part 6236 5 := by search_part

theorem piece_6241 : Part 6241 6 := by search_part

theorem piece_6247 : Part 6247 7 := by search_part

theorem piece_6254 : Part 6254 7 := by search_part

theorem piece_6261 : Part 6261 6 := by search_part

theorem piece_6267 : Part 6267 5 := by search_part

theorem piece_6272 : Part 6272 5 := by search_part

theorem piece_6277 : Part 6277 7 := by search_part

theorem piece_6284 : Part 6284 5 := by search_part

/-- All pieces of this part. -/
theorem part26 (h₁ : Known 8102908400348160) : Part 6158 131 :=
  piece_6158
    |>.append piece_6169
    |>.append piece_6173
    |>.append piece_6177
    |>.append piece_6181
    |>.append piece_6185
    |>.append piece_6189
    |>.append piece_6191
    |>.append piece_6196
    |>.append piece_6200
    |>.append piece_6207
    |>.append piece_6214
    |>.append (piece_6218 h₁)
    |>.append piece_6222
    |>.append piece_6227
    |>.append piece_6231
    |>.append piece_6236
    |>.append piece_6241
    |>.append piece_6247
    |>.append piece_6254
    |>.append piece_6261
    |>.append piece_6267
    |>.append piece_6272
    |>.append piece_6277
    |>.append piece_6284

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
