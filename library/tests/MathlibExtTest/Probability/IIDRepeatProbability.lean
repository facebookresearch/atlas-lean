/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.IIDRepeatProbability

open scoped ENNReal

-- The empty tuple has probability one, regardless of the sampling law.
example (p : PMF Bool) (x : Fin 0 → Bool) : p.iidTuple 0 x = 1 := by simp

-- Sampling twice from a point mass never gives two distinct values.
example : (PMF.pure true).iidDistinctProbability 2 = 0 := by
  classical
  rw [PMF.iidDistinctProbability_eq_sum]
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Finset.mem_filter] at hx
  have hn : x 0 ≠ x 1 := hx.2.ne (by decide)
  rw [Fin.prod_univ_two]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp_all [PMF.pure_apply]

-- Any three draws from two possible values contain a repeat, even under a uniform law.
example : (PMF.uniformFintype (Fin 2)).iidRepeatProbability 3 = 1 := by
  rw [PMF.iidRepeatProbability_eq_one_sub, PMF.iidDistinctProbability_uniformFintype]
  norm_num [Nat.descFactorial]

-- Two draws from three uniform values differ with probability 2/3.
example : (PMF.uniformFintype (Fin 3)).iidDistinctProbability 2 = 2 / 3 := by
  rw [PMF.iidDistinctProbability_uniformFintype]
  norm_num [Nat.descFactorial]
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- The extremal bound is one for the empty sample, and the uniform law has no repeats.
example (p : PMF Bool) :
    p.iidDistinctProbability 0 ≤ 1 ∧ (PMF.uniformFintype Bool).iidRepeatProbability 0 = 0 := by
  obtain ⟨hle, heq, _⟩ := PMF.iidRepeatProbability_uniform_minimizes Bool p 0
  refine ⟨by simpa using hle, ?_⟩
  have h : (PMF.uniformFintype Bool).iidDistinctProbability 0 = 1 := by simpa using heq
  rw [PMF.iidRepeatProbability_eq_one_sub, h, tsub_self]

-- The bound forces distinctness probability zero for every law when there are too many draws.
example (p : PMF (Fin 2)) : p.iidDistinctProbability 3 = 0 := by
  apply le_antisymm _ bot_le
  simpa [Nat.descFactorial] using (PMF.iidRepeatProbability_uniform_minimizes (Fin 2) p 3).1

-- In particular the comparison specializes to a nonuniform law on a two-point alphabet.
example :
    (PMF.uniformFintype Bool).iidRepeatProbability 2 ≤ (PMF.pure true).iidRepeatProbability 2 :=
  (PMF.iidRepeatProbability_uniform_minimizes Bool (PMF.pure true) 2).2.2
