/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import CSLibExt.Computability.Machines.GameOfLife.RLEScanChunks

public section
namespace Cslib.Computability.GameOfLife.RLEScanChunksTests
open RLE

/-- The first character chunk ends after the dead cell of the second row. -/
theorem first_chars : RLEScanChunks.Prefix "bo$b".toList 0 false 0 false
    [.dead 1, .live 1, .rows 1, .dead 1] := by
  change RLEScanChunks.Prefix ['b', 'o', '$', 'b'] 0 false 0 false _
  exact .dead (by decide) (.live (by decide) (.rows (by decide)
    (.dead (by decide) (.nil 0 false))))

/-- The second character chunk completes the second and third live runs. -/
theorem second_chars : RLEScanChunks.Prefix "o$bo".toList 0 false 0 false
    [.live 1, .rows 1, .dead 1, .live 1] := by
  change RLEScanChunks.Prefix ['o', '$', 'b', 'o'] 0 false 0 false _
  exact .live (by decide) (.rows (by decide) (.dead (by decide)
    (.live (by decide) (.nil 0 false))))

/-- Joining actual character certificates retains every token in order. -/
theorem joined_chars : RLEScanChunks.Prefix ("bo$b".toList ++ "o$bo".toList)
    0 false 0 false [.dead 1, .live 1, .rows 1, .dead 1,
      .live 1, .rows 1, .dead 1, .live 1] := by
  simpa only [List.cons_append, List.nil_append] using first_chars.append second_chars

/-- Decode the joined character chunks to all three explicitly bounded horizontal runs. -/
theorem split_blinker : decodeBody 3 3 "bo$bo$bo!" = some
    [⟨⟨1, by decide⟩, ⟨0, by decide⟩, 1, by decide, by decide⟩,
     ⟨⟨1, by decide⟩, ⟨1, by decide⟩, 1, by decide, by decide⟩,
     ⟨⟨1, by decide⟩, ⟨2, by decide⟩, 1, by decide, by decide⟩] := by
  apply RLEScanChunks.decodeBody_of_prefix
    (chars := "bo$b".toList ++ "o$bo".toList)
    (tokens := [.dead 1, .live 1, .rows 1, .dead 1,
      .live 1, .rows 1, .dead 1, .live 1]) (outX := 2) (outY := 2)
  · decide
  · exact joined_chars
  · exact .dead (by decide) (.live (by decide) (.rows (by decide)
      (.dead (by decide) (.live (by decide) (.rows (by decide)
        (.dead (by decide) (.live (by decide) (.nil 2 2))))))))

/-- A decimal count can be split across chunks while retaining its pending state. -/
theorem first_count : RLEScanChunks.Prefix ['1'] 0 false 1 true [] := by
  exact .digit (by decide) (by decide) (.nil 1 true)

/-- A zero digit after a nonzero first digit is valid, even at a chunk boundary. -/
theorem second_count : RLEScanChunks.Prefix ['0', 'o'] 1 true 0 false [.live 10] := by
  exact .digit (by decide) (by decide) (.live (by decide) (.nil 0 false))

theorem joined_count : RLEScanChunks.Prefix ['1', '0', 'o']
    0 false 0 false [.live 10] := by
  simpa only [List.cons_append, List.nil_append] using first_count.append second_count

/-- Whitespace between complete operators has no pending decimal count. -/
theorem operator_space : RLEScanChunks.Prefix [' ', 'b'] 0 false 0 false [.dead 1] := by
  exact .space (by decide) (by decide) rfl (.dead (by decide) (.nil 0 false))

/-- A certificate cannot start a count with zero. -/
theorem no_leading_zero : ¬RLEScanChunks.Prefix ['0', '2', 'o']
    0 false 0 false [.live 2] := by
  intro h
  cases h with
  | digit bounds noLeadingZero rest => exact noLeadingZero ⟨rfl, rfl⟩
  | space notDigit white noPendingCount rest => exact notDigit (by decide)

/-- A certificate cannot insert whitespace while a decimal count is pending. -/
theorem no_count_space : ¬RLEScanChunks.Prefix [' '] 3 true 3 true [] := by
  intro h
  cases h with
  | digit bounds noLeadingZero rest =>
    exact (by decide : ¬('0' ≤ ' ' ∧ ' ' ≤ '9')) bounds
  | space notDigit white noPendingCount rest => cases noPendingCount

end Cslib.Computability.GameOfLife.RLEScanChunksTests
