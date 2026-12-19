/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.DecimalDiagonalEscape

/-! # Diagonalization in the presence of two spellings of one half -/

namespace MathlibExtTest.DecimalDiagonalEscape

open Real DecimalDiagonal

private def recurring : ℕ → Fin 10 := fun n => if n = 0 then 4 else 9
private def terminating : ℕ → Fin 10 := fun n => if n = 0 then 5 else 0
private def rows (i : ℕ) : ℕ → Fin 10 := if i = 0 then recurring else terminating

example : ofDigits recurring = ofDigits terminating := by
  have h₉ : ofDigits (fun _ => (9 : Fin 10)) = 1 := ofDigits_const_last_eq_one 9
  have h₀ : ofDigits (fun _ => (0 : Fin 10)) = 0 := by simp [ofDigits, ofDigitsTerm]
  rw [ofDigits_eq_sum_add_ofDigits recurring 1, ofDigits_eq_sum_add_ofDigits terminating 1]
  norm_num [recurring, terminating, ofDigitsTerm, h₉, h₀]

example : escapeDigits rows 0 = 5 ∧ escapeDigits rows 1 = 4 := by decide

example : ofDigits (escapeDigits rows) ≠ ofDigits recurring ∧
    ofDigits (escapeDigits rows) ≠ ofDigits terminating :=
  ⟨(escape_value rows).2 0, (escape_value rows).2 1⟩

end MathlibExtTest.DecimalDiagonalEscape
