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
# Part 32 of the search

The machines 7172 to 7323 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_7172 (_ : Known 440851026492861440) : Part 7172 6 := by search_part

theorem piece_7178 : Part 7178 7 := by search_part

theorem piece_7185 : Part 7185 7 := by search_part

theorem piece_7192 : Part 7192 7 := by search_part

theorem piece_7199 (_ : Known 331040293741898752) (_ : Known 258982699301317632)
    (_ : Known 186925105263389696) (_ : Known 763385857566813184) (_ : Known 258982699301841920)
    : Part 7199 7 := by search_part

theorem piece_7206 : Part 7206 5 := by search_part

theorem piece_7211 : Part 7211 12 := by search_part

theorem piece_7223 : Part 7223 10 := by search_part

theorem piece_7233 : Part 7233 6 := by search_part

theorem piece_7239 : Part 7239 5 := by search_part

theorem piece_7244 : Part 7244 5 := by search_part

theorem piece_7249 : Part 7249 5 := by search_part

theorem piece_7254 : Part 7254 5 := by search_part

theorem piece_7259 : Part 7259 3 := by search_part

theorem piece_7262 : Part 7262 6 := by search_part

theorem piece_7268 : Part 7268 10 := by search_part

theorem piece_7278 : Part 7278 9 := by search_part

theorem piece_7287 : Part 7287 6 := by search_part

theorem piece_7293 : Part 7293 8 := by search_part

theorem piece_7301 (_ : Known 834315076757793792) : Part 7301 9 := by search_part

theorem piece_7310 : Part 7310 9 := by search_part

theorem piece_7319 : Part 7319 5 := by search_part

/-- All pieces of this part. -/
theorem part32 (h₁ : Known 440851026492861440) (h₂ : Known 331040293741898752)
    (h₃ : Known 258982699301317632) (h₄ : Known 186925105263389696) (h₅ : Known 763385857566813184)
    (h₆ : Known 258982699301841920) (h₇ : Known 834315076757793792) : Part 7172 152 :=
  piece_7172 h₁
    |>.append piece_7178
    |>.append piece_7185
    |>.append piece_7192
    |>.append (piece_7199 h₂ h₃ h₄ h₅ h₆)
    |>.append piece_7206
    |>.append piece_7211
    |>.append piece_7223
    |>.append piece_7233
    |>.append piece_7239
    |>.append piece_7244
    |>.append piece_7249
    |>.append piece_7254
    |>.append piece_7259
    |>.append piece_7262
    |>.append piece_7268
    |>.append piece_7278
    |>.append piece_7287
    |>.append piece_7293
    |>.append (piece_7301 h₇)
    |>.append piece_7310
    |>.append piece_7319

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
