/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BraessDemandThresholds
import Mathlib.Tactic

/-! # Demand regimes in a Braess network

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 8.1.1, pp. 148–149 (unit-demand example). The distinct nonunit-demand optima and equilibrium costs, threshold equalities and zero-demand checks below are proved here. -/

open MathlibExt.GameTheory.SelfishRouting RoutingInstance BraessDemand Finset

-- With demand 3/2, all three paths carry positive equilibrium flow; assigning no traffic to
-- the shortcut strictly improves total travel time.
example : braessAfter.IsWardrop ![1 / 2, 1 / 2, 1 / 2] ∧
    (∀ g, braessAfter.IsFeasible (fun _ => 3 / 2) g → braessAfter.cost ![3 / 4, 3 / 4, 0] ≤
      braessAfter.cost g) ∧
    braessAfter.cost ![3 / 4, 3 / 4, 0] < braessAfter.cost ![1 / 2, 1 / 2, 1 / 2] := by
  have h := after_splits (by norm_num : (0 : ℝ) ≤ 3 / 2)
  norm_num at h
  refine ⟨((h.2.2 _ h.1).1).mpr rfl, ((h.2.2 _ h.2.1).2).mpr rfl, ?_⟩
  simp only [cost, braessAfter_edgeFlow]; norm_num [braessAfter, braessLatency, Fin.sum_univ_five]

-- At demand 3/4 the socially optimal flow uses all three paths, unlike at unit demand.
example : (∀ g, braessAfter.IsFeasible (fun _ => 3 / 4) g →
    braessAfter.cost ![1 / 4, 1 / 4, 1 / 4] ≤ braessAfter.cost g) ∧
    braessAfter.IsWardrop ![0, 0, 3 / 4] := by
  have h := after_splits (by norm_num : (0 : ℝ) ≤ 3 / 4)
  norm_num at h
  exact ⟨((h.2.2 _ h.2.1).2).mpr rfl, ((h.2.2 _ h.1).1).mpr rfl⟩

-- At the *lower* endpoint, selfish flow changes route but has identical total cost.
example : braessBefore.IsWardrop ![1 / 3, 1 / 3] ∧ braessAfter.IsWardrop ![0, 0, 2 / 3] ∧
    braessBefore.cost ![1 / 3, 1 / 3] = braessAfter.cost ![0, 0, 2 / 3] := by
  have old : braessBefore.IsFeasible (fun _ => 2 / 3) ![1 / 3, 1 / 3] := by
    norm_num [IsFeasible, braessBefore, Fin.forall_fin_two, Fin.sum_univ_two]
  have eq := (before_split (by norm_num) old).1
  have h := after_splits (by norm_num : (0 : ℝ) ≤ 2 / 3)
  norm_num at h eq
  refine ⟨eq, ((h.2.2 _ h.1).1).mpr rfl, ?_⟩
  simp only [cost, braessBefore_edgeFlow, braessAfter_edgeFlow]
  norm_num [braessBefore, braessAfter, braessLatency, Fin.sum_univ_five]

-- With demand zero the feasible routing is both optimal and Wardrop; the cost comparison
-- makes no assertion about a ratio of zero costs.
example : braessAfter.IsFeasible (fun _ => 0) ![0, 0, 0] ∧
    braessAfter.IsWardrop ![0, 0, 0] ∧ braessAfter.cost ![0, 0, 0] = 0 := by
  have h := after_splits (r := 0) le_rfl
  norm_num at h
  refine ⟨h.1, ((h.2 _ h.1).1).mpr rfl, ?_⟩
  simp only [cost, braessAfter_edgeFlow]; norm_num [braessAfter, braessLatency, Fin.sum_univ_five]
