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
# Part 31 of the search

The machines 7013 to 7171 that wait after the first four levels.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

theorem piece_7013 : Part 7013 7 := by search_part

theorem piece_7020 : Part 7020 7 := by search_part

theorem piece_7027 : Part 7027 8 := by search_part

theorem piece_7035 (_ : Known 360865822853508096) : Part 7035 5 := by search_part

theorem piece_7040 : Part 7040 7 := by search_part

theorem piece_7047 : Part 7047 10 := by search_part

theorem piece_7057 : Part 7057 7 := by search_part

theorem piece_7064 : Part 7064 9 := by search_part

theorem piece_7073 : Part 7073 6 := by search_part

theorem piece_7079 : Part 7079 7 := by search_part

theorem piece_7086 : Part 7086 8 := by search_part

theorem piece_7094 : Part 7094 4 := by search_part

theorem piece_7098 : Part 7098 9 := by search_part

theorem piece_7107 : Part 7107 11 := by search_part

theorem piece_7118 : Part 7118 9 := by search_part

theorem piece_7127 : Part 7127 5 := by search_part

theorem piece_7132 (_ : Known 797831253821762560) : Part 7132 4 := by search_part

theorem piece_7136 : Part 7136 5 := by search_part

theorem piece_7141 : Part 7141 4 := by search_part

theorem piece_7145 : Part 7145 5 := by search_part

theorem piece_7150 (_ : Known 360946733722020864) : Part 7150 3 := by search_part

theorem piece_7153 (_ : Known 295785586126498816) : Part 7153 4 := by search_part

theorem piece_7157 : Part 7157 8 := by search_part

theorem piece_7165 : Part 7165 7 := by search_part

/-- All pieces of this part. -/
theorem part31 (h₁ : Known 360865822853508096) (h₂ : Known 797831253821762560)
    (h₃ : Known 360946733722020864) (h₄ : Known 295785586126498816) : Part 7013 159 :=
  piece_7013
    |>.append piece_7020
    |>.append piece_7027
    |>.append (piece_7035 h₁)
    |>.append piece_7040
    |>.append piece_7047
    |>.append piece_7057
    |>.append piece_7064
    |>.append piece_7073
    |>.append piece_7079
    |>.append piece_7086
    |>.append piece_7094
    |>.append piece_7098
    |>.append piece_7107
    |>.append piece_7118
    |>.append piece_7127
    |>.append (piece_7132 h₂)
    |>.append piece_7136
    |>.append piece_7141
    |>.append piece_7145
    |>.append (piece_7150 h₃)
    |>.append (piece_7153 h₄)
    |>.append piece_7157
    |>.append piece_7165

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
