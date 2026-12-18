/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PureNashGraphicalGamesMemNP
import Mathlib.Tactic.FinCases

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PureNashGraphicalGames

example : pureNashGraphicalGamesDec ∈ Cslib.Complexity.NP := pureNashGraphicalGames_mem_NP

-- One player with two actions and utilities `1` and `0`.
private def game₁ : PureNashGraphicalGamesInstance := [(2, [], [([0], 1), ([1], 0)])]

-- The same table without the cell of action `1`.
private def game₂ : PureNashGraphicalGamesInstance := [(2, [], [([0], 1)])]

private theorem wellFormed₁ : WellFormed game₁ := by
  unfold WellFormed
  decide

-- Action `0` is a pure Nash equilibrium of `game₁`.
private theorem feasible₁ : PureNashGraphicalGamesFeasible game₁ := by
  have h : ∀ p : Fin game₁.length, 0 < numActions game₁ p := by decide
  refine ⟨h, fun p => ⟨0, h p⟩, ?_⟩
  rw [MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le]
  intro p t
  fin_cases p
  fin_cases t <;> simp [game, utility, profileActions, game₁, scope, neighbours, table] <;>
    decide +revert

example : pureNashGraphicalGamesDec (bitEncode game₁) = true := by
  simp only [pureNashGraphicalGamesDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨wellFormed₁, feasible₁⟩

-- A table that misses a combined strategy makes a no-instance.
example : pureNashGraphicalGamesDec (bitEncode game₂) = false := by
  simp only [pureNashGraphicalGamesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  have := h.1
  unfold WellFormed at this
  revert this
  decide

-- The input may write the number of actions `2` as `[false]` instead of its canonical code: it
-- decodes to the same instance, so the answer is the same.
example : pureNashGraphicalGamesDec (delimit (delimit [false] ++
    (delimit (bitEncode ([] : List ℕ)) ++ bitEncode [(([0] : List ℕ), 1), ([1], 0)]))) = true := by
  have h : bitDecode (α := PureNashGraphicalGamesInstance) (delimit (delimit [false] ++
      (delimit (bitEncode ([] : List ℕ)) ++ bitEncode [(([0] : List ℕ), 1), ([1], 0)]))) =
        some game₁ := by
    decide
  simp only [pureNashGraphicalGamesDec, h, decide_eq_true_eq]
  exact ⟨wellFormed₁, feasible₁⟩
