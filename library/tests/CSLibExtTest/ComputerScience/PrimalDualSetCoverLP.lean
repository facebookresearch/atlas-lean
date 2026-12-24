/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PrimalDualSetCoverLP
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the primal–dual set-cover LP guarantee

An overlapping family on three elements includes two distinct indices for the same set.
A zero-weight set gives a zero-slack first step, followed by a tie between two sets.
The examples check fractional feasibility and infeasibility, objective and Lagrange
values, continuation, and the bounds for a completed run.

## Main results

* `CSLibExtTest.ComputerScience.PrimalDualSetCoverLP.completed_run_guarantee`
  exhibits a completed two-step run with cost and dual value one and the integral optimum bound.
-/

namespace CSLibExtTest.ComputerScience.PrimalDualSetCoverLP

open Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
open scoped BigOperators

private def sample : Problem (Fin 3) (Fin 4) where
  family := ![{0, 1}, {1, 2}, {0, 2}, {1, 2}]
  weight := ![1, 1, 1, 0]

private theorem sample_cover : ∀ i, ∃ j, i ∈ sample.family j := by
  intro i
  fin_cases i
  · exact ⟨0, by norm_num [sample]⟩
  · exact ⟨0, by norm_num [sample]⟩
  · exact ⟨1, by norm_num [sample]⟩

private theorem sample_weights : ∀ j, 0 ≤ sample.weight j := by
  norm_num [Fin.forall_fin_succ, sample]

private noncomputable def first : State (Fin 3) (Fin 4) :=
  sample.advance State.initial 2 3

private noncomputable def last : State (Fin 3) (Fin 4) := sample.advance first 0 0

private theorem first_admissible : sample.Admissible State.initial 2 3 := by
  norm_num [Problem.Admissible, Problem.Covered, Problem.slack, State.initial,
    sample, Fin.forall_fin_succ]

private theorem second_tie : sample.Admissible first 0 0 ∧ sample.Admissible first 0 2 := by
  norm_num [Problem.Admissible, Problem.Covered, Problem.slack, State.initial,
    Problem.advance, first, sample, Fin.forall_fin_succ, Function.update_apply]

private theorem first_run : sample.Run 1 first :=
  Problem.Run.step Problem.Run.initial ⟨2, 3, first_admissible, rfl⟩

private theorem last_run : sample.Run 2 last :=
  Problem.Run.step first_run ⟨0, 0, second_tie.1, rfl⟩

example : first.dual = fun _ => 0 := by
  funext i
  fin_cases i <;>
    norm_num [first, Problem.advance, State.initial, Problem.slack, sample]

private theorem first_unfinished : ¬sample.Covers first.chosen := by
  norm_num [Problem.Covers, Problem.Covered, first, Problem.advance, State.initial,
    sample, Fin.forall_fin_succ]

private theorem last_covers : sample.Covers last.chosen := by
  norm_num [Problem.Covers, Problem.Covered, last, first, Problem.advance, State.initial,
    sample, Fin.forall_fin_succ]

example : ∃ t, sample.Step first t ∧ sample.Run 2 t := by
  have hg := sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights
  exact (hg.2.2.2.2.2 1 first first_run).2.2.2.1 first_unfinished

example : sample.FractionalCover ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 0] ∧
    ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 0] ∈ sample.relaxationProgram.feasible := by
  have hg := sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights
  have hx : sample.FractionalCover ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 0] := by
    simp only [Problem.FractionalCover, Finset.sum_filter, Fin.sum_univ_succ]
    norm_num [sample, Fin.forall_fin_succ]
  exact ⟨hx, (hg.1 _).mpr hx⟩

example : ![(0 : ℝ), 0, 1 / 2, 0] ∉ sample.relaxationProgram.feasible := by
  have hg := sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights
  rw [hg.1]
  simp only [Problem.FractionalCover, Finset.sum_filter, Fin.sum_univ_succ]
  norm_num [sample, Fin.forall_fin_succ]

example : -sample.relaxationProgram.objective ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 0] = 3 / 2 := by
  have hg := sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights
  calc
    _ = ∑ j, sample.weight j * ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 0] j := hg.2.1 _
    _ = 3 / 2 := by norm_num [sample, Fin.sum_univ_succ]

example : MathlibExt.Analysis.Convex.LagrangeDuality.primalValue
    {x : Fin 4 → ℝ | 0 ≤ x} (fun x => -sample.relaxationProgram.objective x)
    sample.coveringConstraints = (sample.relaxationValue : EReal) := by
  exact (sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights).2.2.1

example : MathlibExt.Analysis.Convex.LagrangeDuality.dualFunction
    {x : Fin 4 → ℝ | 0 ≤ x} (fun x => -sample.relaxationProgram.objective x)
    sample.coveringConstraints ![(1 : ℝ), 0, 0] = 1 := by
  have hg := sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights
  have hy : sample.DualFeasible ![(1 : ℝ), 0, 0] := by
    norm_num [Problem.DualFeasible, Problem.slack, sample, Fin.forall_fin_succ]
  rw [hg.2.2.2.1 _ hy]
  norm_num [Problem.dualValue, Fin.sum_univ_succ]

example : ∃ k s, sample.Run k s ∧ sample.Covers s.chosen := by
  exact (sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights).2.2.2.2.1

example : 2 ≤ 3 ∧ sample.DualFeasible last.dual ∧
    (∀ j ∈ last.chosen, sample.slack last.dual j = 0) ∧
    sample.cost last.chosen ≤ (sample.frequency : ℝ) * Problem.dualValue last.dual ∧
    (sample.frequency : ℝ) * Problem.dualValue last.dual ≤
      (sample.frequency : ℝ) * sample.relaxationValue ∧
    (sample.frequency : ℝ) * sample.relaxationValue ≤ (sample.frequency : ℝ) * sample.optimum := by
  have hg := sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights
  obtain ⟨hk, hy, ht, _, hc⟩ := hg.2.2.2.2.2 2 last last_run
  exact ⟨hk, hy, ht, hc last_covers⟩

private theorem last_values : sample.cost last.chosen = 1 ∧ Problem.dualValue last.dual = 1 := by
  norm_num [Problem.cost, Problem.dualValue, last, first, Problem.advance,
    State.initial, Problem.slack, sample, Fin.sum_univ_succ]

/-- `CSLibExtTest.ComputerScience.PrimalDualSetCoverLP.completed_run_guarantee`
exhibits a completed run with positive cost and dual value and the integral optimum bound. -/
public theorem completed_run_guarantee :
    ∃ (p : Problem (Fin 3) (Fin 4)) (s : State (Fin 3) (Fin 4)),
      p.Run 2 s ∧ p.Covers s.chosen ∧ p.cost s.chosen = 1 ∧ Problem.dualValue s.dual = 1 ∧
        p.cost s.chosen ≤ (p.frequency : ℝ) * p.optimum := by
  have hg := sample.primalDual_lp_guarantee (by norm_num) sample_cover sample_weights
  have hc := (hg.2.2.2.2.2 2 last last_run).2.2.2.2 last_covers
  exact ⟨sample, last, last_run, last_covers, last_values.1, last_values.2,
    hc.1.trans (hc.2.1.trans hc.2.2)⟩

end CSLibExtTest.ComputerScience.PrimalDualSetCoverLP
