/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BenchmarkSmoothWelfare
import Mathlib.Tactic

/-! # Tests of welfare smoothness at one benchmark

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 8.11–8.13, pp. 168–169 (welfare and deviation questions). The unequal-reward game, failure of all-benchmark smoothness and sharp finite-prefix losses in these tests are proved here. -/

open MathlibExt.GameTheory BenchmarkWelfare NoRegretDynamics Finset

private abbrev P := Fin 2 → Bool
private def utility (i : Fin 2) (s : P) : ℝ := if s i then (if i = 0 then 2 else 3) else 0
private def welfare (s : P) : ℝ := utility 0 s + utility 1 s + (if s 0 = s 1 then 0 else 1)
private def topAction : P := fun _ => true
private def off : P := fun _ => false
private def alt : P := fun i => decide (i = 0)

private lemma smoothTop : SmoothAt utility welfare topAction 1 0 := by
  constructor
  · intro s; rw [Fin.sum_univ_two]; unfold welfare; split_ifs <;> linarith
  · intro s; norm_num [welfare, utility, topAction, Fin.sum_univ_two]

-- Actual strict welfare cover at (true,false); smoothness at the all-true optimum does not
-- require smoothness at that alternative benchmark.
example : (∀ s, welfare s ≤ welfare topAction) ∧
    (∑ i, utility i alt) < welfare alt ∧ ¬ SmoothAt utility welfare alt 1 0 := by
  refine ⟨?_, by norm_num [utility, alt, welfare, Fin.sum_univ_two], ?_⟩
  · intro s
    cases h : s 0 <;> cases h' : s 1 <;> norm_num [welfare, utility, topAction, h, h']
  · intro h; have hh := h.2 off
    norm_num [welfare, utility, off, alt, Fin.sum_univ_two] at hh

-- Two all-false rounds followed by an all-true round. The two cumulative regrets against
-- the benchmark actions are four and six. The welfare shortfall is exactly (4+6)/3.
private def rounds (t : Fin 3) : P := if t = 2 then topAction else off
private def budget (i : Fin 2) : ℝ := if i = 0 then 4 else 6
private lemma regrets (i : Fin 2) (a : Bool) :
    regret (fun j s => -utility j s) rounds i a ≤ budget i := by
  fin_cases i <;> cases a <;>
    norm_num [regret, rounds, budget, utility, topAction, off, Fin.sum_univ_three]

example : let avg := (∑ t, welfare (rounds t)) / 3
    (welfare topAction - (∑ i, budget i) / 3 ≤ avg) ∧
      avg = 5 / 3 ∧ welfare topAction - avg = (budget 0 + budget 1) / 3 := by
  refine ⟨?_, ?_⟩
  · have h := mean_welfare smoothTop (by norm_num) (by decide : 0 < 3) rounds budget regrets
    simpa using h
  · norm_num [Fin.sum_univ_three, welfare, rounds, budget, topAction, off, utility]

-- The empirical law is not an exact coarse correlated equilibrium: a constant deviation to
-- true is profitable. Benchmark-only expectation with two distinct error budgets still applies.
example : ¬IsCoarseCorrelatedEq (fun i s => -utility i s) (empirical rounds) 0 ∧
    (welfare topAction - (∑ i, budget i / 3)) ≤ ∑ s, empirical rounds s * welfare s := by
  constructor
  · intro h; have hh := h.2 0 true
    rw [sum_empirical_mul, sum_empirical_mul] at hh
    norm_num [rounds, utility, topAction, off, Fin.sum_univ_three] at hh
  · have dev (i : Fin 2) : (∑ s, empirical rounds s *
        (utility i (Function.update s i (topAction i)) - utility i s)) ≤ budget i / 3 := by
      rw [sum_empirical_mul]; apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3)).mpr
      simpa only [regret, sum_sub_distrib, sum_neg_distrib, neg_sub_neg] using regrets i (topAction i)
    simpa using expected_welfare smoothTop (by norm_num) (empirical rounds)
      (isDistribution_empirical _) (fun i => budget i / 3) dev
