/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinesweeperHardness
import CSLibExt.Complexity.NPComplete.MinesweeperMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to MINESWEEPER CONSISTENCY
-/

namespace CSLibExtTest.Complexity.NPComplete.MinesweeperHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.Minesweeper

example : PolyManyOneRed satDec minesweeperDec := satDec_polyManyOneRed_minesweeper

-- One map sends `(x₀ ∨ ¬x₁) ∧ x₁`, which holds when both variables are true, to a consistent
-- board, and it sends `(x₀ ∨ x₁) ∧ ¬x₀ ∧ ¬x₁`, which has no satisfying assignment, and the empty
-- bit string, which encodes no formula, to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    minesweeperDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    minesweeperDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) = false ∧
    minesweeperDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minesweeper
  have hf' (x : List Bool) : minesweeperDec (f x) = true ↔ ∃ φ, encodeCNF φ = x ∧ CNFSat φ := by
    change _ ↔ x ∈ SATLang
    simp [← h, satDec]
  refine ⟨f, hf, (hf' _).2 ⟨_, rfl, fun _ => true, by simp⟩, ?_, ?_⟩
  · rw [← Bool.not_eq_true, hf']
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have h₀ := hv [(0, false)] (by simp)
    have h₁ := hv [(1, false)] (by simp)
    have h₂ := hv [(0, true), (1, true)] (by simp)
    grind
  · rw [← Bool.not_eq_true, hf']
    rintro ⟨φ, he, -⟩
    simp [encodeCNF] at he

-- With its membership in NP, MINESWEEPER CONSISTENCY is NP-complete.
example : NPComplete minesweeperDec :=
  .mk minesweeper_mem_NP (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_minesweeper)

end CSLibExtTest.Complexity.NPComplete.MinesweeperHardness
