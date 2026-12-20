/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleyOrderTables
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory.ShapleyValue

/-! ### Marginal vectors of a table with a nonzero empty entry -/

-- The two orders of two players: `0` then `1`, and `1` then `0`.
private def ord01 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)

private def ord10 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := ord01.trans (Equiv.swap 0 1)

open Classical in
-- The table `w(∅) = 5`, `w({0}) = 7`, `w({1}) = 6`, `w({0, 1}) = 10`.
private noncomputable def table (S : Set (Fin 2)) : ℝ :=
  5 + (if (0 : Fin 2) ∈ S then 2 else 0) + (if (1 : Fin 2) ∈ S then 1 else 0) +
    (if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then 2 else 0)

example : table ∅ = 5 ∧ table {0} = 7 ∧ table {1} = 6 ∧ table Set.univ = 10 := by
  norm_num [table]

-- Order `0, 1` pays `7 - 5 = 2` and `10 - 7 = 3`.
example : tableMarginalVector table ord01 0 = 2 ∧ tableMarginalVector table ord01 1 = 3 := by
  have h0 : predecessors ord01 0 = ∅ := by decide
  have h1 : predecessors ord01 1 = {0} := by decide
  have h01 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = univ := by decide
  simp only [tableMarginalVector, h0, h1, h01]
  norm_num [table]

-- Order `1, 0` pays `6 - 5 = 1` and `10 - 6 = 4`.
example : tableMarginalVector table ord10 1 = 1 ∧ tableMarginalVector table ord10 0 = 4 := by
  have h0 : predecessors ord10 0 = {1} := by decide
  have h1 : predecessors ord10 1 = ∅ := by decide
  have h10 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = univ := by decide
  simp only [tableMarginalVector, h0, h1, h10]
  norm_num [table]

-- Both orders pay `w(N) - w(∅) = 5` in total, not `w(N) = 10`.
example (e : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    ∑ i, tableMarginalVector table e i = 5 ∧
      ∑ i, tableMarginalVector table e i ≠ table Set.univ := by
  rw [sum_tableMarginalVector]
  norm_num [table]

-- The same totals by direct computation for the two orders.
example : ∑ i, tableMarginalVector table ord01 i = 5 ∧
    ∑ i, tableMarginalVector table ord10 i = 5 := by
  have a0 : predecessors ord01 0 = ∅ := by decide
  have a1 : predecessors ord01 1 = {0} := by decide
  have b0 : predecessors ord10 0 = {1} := by decide
  have b1 : predecessors ord10 1 = ∅ := by decide
  have h01 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = univ := by decide
  have h10 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = univ := by decide
  simp only [Fin.sum_univ_two, tableMarginalVector, a0, a1, b0, b1, h01, h10]
  norm_num [table]

-- Shifting the whole table by `-5` gives a game with the same marginal vectors, whose
-- marginal payments now add up to the grand worth.
example (e : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    tableMarginalVector (fun S => table S + (-5)) e = tableMarginalVector table e ∧
      ∑ i, marginalVector (normalizeTable table) e i =
        (normalizeTable table).charFun Set.univ ∧
      (normalizeTable table).charFun Set.univ = 5 := by
  refine ⟨tableMarginalVector_add_const table (-5) e, sum_marginalVector _ e, ?_⟩
  norm_num [normalizeTable, table]

-- A proper prefix of an order of a three-player table telescopes to its worth minus `w(∅)`.
example (w : Set (Fin 3) → ℝ) :
    ∑ i ∈ ({0, 1} : Finset (Fin 3)), tableMarginalVector w (finCongr (Fintype.card_fin 3)) i =
      w ↑({0, 1} : Finset (Fin 3)) - w ∅ := by
  have h : orderPrefix (finCongr (Fintype.card_fin 3)) 2 = {0, 1} := by decide
  rw [← h]
  exact sum_tableMarginalVector_orderPrefix w _ (by decide)

-- With no players the total is `w(∅) - w(∅) = 0`, whatever `w(∅)` is.
example (w : Set (Fin 0) → ℝ) (e : Fin (Fintype.card (Fin 0)) ≃ Fin 0) :
    ∑ i, tableMarginalVector w e i = 0 := by
  rw [sum_tableMarginalVector]
  have : (Set.univ : Set (Fin 0)) = ∅ := Set.univ_eq_empty_iff.mpr inferInstance
  rw [this, sub_self]

/-! ### The order-count identity -/

-- Three players: the coalitions without player `0` are `∅, {1}, {2}, {1, 2}`, with counts
-- `2, 1, 1, 2` adding up to `3! = 6`.
example : ∑ S ∈ ((univ : Finset (Fin 3)).erase 0).powerset,
    S.card.factorial * (Fintype.card (Fin 3) - 1 - S.card).factorial = 6 := by
  decide

example : ∑ S ∈ ((univ : Finset (Fin 3)).erase 0).powerset,
    S.card.factorial * (Fintype.card (Fin 3) - 1 - S.card).factorial =
      (Fintype.card (Fin 3)).factorial :=
  sum_factorial_mul_factorial 0

-- The frequencies `1/3, 1/6, 1/6, 1/3` add up to one, by the theorem.
example : ∑ S ∈ ((univ : Finset (Fin 3)).erase 0).powerset,
    (S.card.factorial * (Fintype.card (Fin 3) - 1 - S.card).factorial : ℝ) /
      (Fintype.card (Fin 3)).factorial = 1 :=
  sum_factorial_mul_factorial_div 0

-- Summing the factorial expression over all coalitions, including those containing the
-- player, overcounts: the expression does not count orders when `i ∈ S`.
example : ∑ S ∈ (univ : Finset (Fin 3)).powerset,
    S.card.factorial * (Fintype.card (Fin 3) - 1 - S.card).factorial ≠
      (Fintype.card (Fin 3)).factorial := by
  decide

-- A single player: only `S = ∅`, with count `0! 0! = 1 = 1!`.
example : ∑ S ∈ ((univ : Finset (Fin 1)).erase 0).powerset,
    S.card.factorial * (Fintype.card (Fin 1) - 1 - S.card).factorial = 1 := by
  decide
