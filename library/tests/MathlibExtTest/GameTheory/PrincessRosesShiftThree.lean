/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.PrincessAndRosesSimplification

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- Independent outcome check using the public finite move sets of ordinary P&R.
-- The empty board is terminal. Every move from 1110 leaves one or two objects,
-- and in either case the next player can remove all the remaining objects.
example :
    let G : ImpartialGame := {
      Pos := Fin 4 → ℕ
      eqDec := inferInstance
      moves := slowANimMoves {1, 2}
      rank := fun p => ∑ i, p i
      rank_lt := fun _ _ h => sum_lt_of_mem_slowANimMoves {1, 2} _ _ h
      start := ![0, 0, 0, 0] }
    IsP G ![0, 0, 0, 0] ∧ IsP G ![1, 1, 1, 0] := by
  intro G
  have hzero : IsP G ![0, 0, 0, 0] := by
    apply (isP_iff _ _).mpr
    intro q hq
    have hlo := (mem_slowANimMoves_one_two_iff.mp hq).2.1
    simp [Fin.sum_univ_succ] at hlo
  refine ⟨hzero, (isP_iff _ _).mpr ?_⟩
  intro q hq hn
  obtain ⟨hb, hlo, hhi⟩ := mem_slowANimMoves_one_two_iff.mp hq
  have hreply : (![0, 0, 0, 0] : Fin 4 → ℕ) ∈ slowANimMoves {1, 2} q := by
    apply mem_slowANimMoves_one_two_iff.mpr
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · fin_cases i <;> exact Nat.zero_le _
    · exact (hb i).1.trans (by fin_cases i <;> decide)
    · norm_num [Fin.sum_univ_succ] at hlo hhi ⊢
      omega
  exact (isP_iff G q).mp hn _ hreply hzero

example : SpragueGrundy.Equiv (princessRoses ![0, 0, 0, 0]) (princessRoses ![1, 1, 1, 0]) :=
  princessRoses_four_piles_equiv_add_three_largest 0 0 0 0 1 le_rfl le_rfl le_rfl
