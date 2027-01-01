/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineHardness

/-! # Boundary cases for the one-register reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine

open BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    codeGenerationOnAOneRegisterMachineDec :=
  satDec_polyManyOneRed_codeGenerationOnAOneRegisterMachine

-- Missing header, truncated pair bits and an oversized exact cover.
example : convertVC [] = [] := by decide
example : convertVC (encodeKG 1 2 []) = [] := by decide
example : convertVC (encodeKG 2 1 []) = [] := by decide

private def edge := matrix (bitEncode ([(0, 1)] : List (ℕ × ℕ)))

example : target 2 1 edge = (13,
    [(2, 0), (4, 2), (6, 4), (8, 6), (10, 8), (6, 2), (10, 3),
     (3, 1), (5, 3), (7, 5), (9, 7), (11, 9), (7, 3), (9, 2)], 17) := by decide

-- With one edge, precisely one extra instruction is necessary.
example : CodeGenerationOnAOneRegisterMachineFeasible (target 2 1 edge) := by
  obtain ⟨_, ⟨L⟩⟩ := layout_target (by decide : 0 < 2) 1 edge
  apply feasible_of_cover L {0}
  · unfold Covered
    decide
  · decide

example : ¬ CodeGenerationOnAOneRegisterMachineFeasible (target 2 0 edge) := by
  intro h
  obtain ⟨_, ⟨L⟩⟩ := layout_target (by decide : 0 < 2) 0 edge
  have sym (v w : ℕ) : edge v w = edge w v := by
    rw [edge, Bool.eq_iff_iff, matrix_iff, matrix_iff, or_comm]
  have loop (v : ℕ) : edge v v = false := by
    rw [edge, Bool.eq_false_iff, ne_eq, matrix_iff]
    simp
    omega
  obtain ⟨S, hS, hc⟩ := cover_of_feasible (k := 0) L sym loop rfl h
  have := hc 0 1 (by decide)
  simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)] at this

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine
