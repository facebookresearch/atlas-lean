/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.FiniteMemoryAutomaton
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the learner with finite memory between two actions

The last example assumes $N \ge 1$; every other hypothesis of the theorems is proved.

* Penalty probabilities $(1/5, 3/5)$: the share of action $0$ is $3/4$, $9/10$ and $567/586$, and
  the mean penalty $3/10$, $6/25$ and $312/1465$, with $1$, $2$ and $3$ depths; the mean penalty
  decreases from $2$ to $3$ depths and stays below $2/5$; it tends to $1/5$.
* With $2$ depths the stationary law gives $9/50$, $18/25$, $3/50$ and $1/25$ to the states
  $(0, 0)$, $(0, 1)$, $(1, 0)$ and $(1, 1)$, and this vector is fixed by the transition matrix.
* With $1$ depth, the probability of a penalty in round $n$ from the state $(0, 0)$ tends to
  $3/10$.
* Penalty probabilities $(3/5, 4/5)$: the mean penalty tends to $13/20$, not to $3/5$.
* Equal penalty probabilities $(1/2, 1/2)$: the mean penalty is $1/2$ for every $N \ge 1$.
-/

open Filter Topology Matrix
open Cslib.MachineLearning.Bandit.FiniteMemoryAutomaton

-- Penalty probabilities $1/5$ and $3/5$.
private noncomputable abbrev cA : Fin 2 → ℝ := ![1 / 5, 3 / 5]

-- Penalty probabilities $3/5$ and $4/5$.
private noncomputable abbrev cB : Fin 2 → ℝ := ![3 / 5, 4 / 5]

-- Equal penalty probabilities $1/2$.
private noncomputable abbrev cC : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- The probabilities of `cA` lie in $(0, 1)$.
private lemma cA_mem : ∀ a, cA a ∈ Set.Ioo (0 : ℝ) 1 := by
  intro a
  fin_cases a <;> norm_num

-- The probabilities of `cB` lie in $(0, 1)$.
private lemma cB_mem : ∀ a, cB a ∈ Set.Ioo (0 : ℝ) 1 := by
  intro a
  fin_cases a <;> norm_num

-- The probabilities of `cC` lie in $(0, 1)$.
private lemma cC_mem : ∀ a, cC a ∈ Set.Ioo (0 : ℝ) 1 := by
  intro a
  fin_cases a <;> norm_num

/-! ### Penalty probabilities $1/5$ and $3/5$ -/

example : actionShare cA 1 0 = 3 / 4 := by
  norm_num [actionShare, weight, Finset.sum_range_succ]

example : actionShare cA 2 0 = 9 / 10 := by
  norm_num [actionShare, weight, Finset.sum_range_succ]

example : actionShare cA 3 0 = 567 / 586 := by
  norm_num [actionShare, weight, Finset.sum_range_succ]

example : meanPenalty cA 1 = 3 / 10 := by
  norm_num [meanPenalty, actionShare, weight, Finset.sum_range_succ]

example : meanPenalty cA 2 = 6 / 25 := by
  norm_num [meanPenalty, actionShare, weight, Finset.sum_range_succ]

example : meanPenalty cA 3 = 312 / 1465 := by
  norm_num [meanPenalty, actionShare, weight, Finset.sum_range_succ]

-- One state per action: the harmonic mean of $1/5$ and $3/5$.
example : meanPenalty cA 1 = 2 * (1 / 5) * (3 / 5) / (1 / 5 + 3 / 5) := by
  have h := ((unique_stationary_law (N := 1) cA_mem one_pos).2.2.2.2.2.2) rfl
  norm_num at h ⊢
  exact h

-- The mean penalty decreases from $2$ to $3$ depths and stays below $2/5$.
example : meanPenalty cA 3 < meanPenalty cA 2 ∧ meanPenalty cA 2 < 2 / 5 := by
  have h := more_memory_helps (N := 2) cA_mem (by norm_num) (by norm_num)
  refine ⟨h.2.1, ?_⟩
  have h2 := h.2.2
  norm_num at h2
  exact h2

example : Tendsto (meanPenalty cA) atTop (𝓝 (1 / 5)) := by
  have h := (long_memory_limit cA_mem).1 (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### The stationary law with two depths -/

-- The stationary law with two depths, written out.
private noncomputable def lawTwo : Fin 2 × Fin 2 → ℝ :=
  fun s => ![![9 / 50, 18 / 25], ![3 / 50, 1 / 25]] s.1 s.2

-- `lawTwo` is the stationary law of `cA` with two depths.
private lemma lawTwo_eq : lawTwo = stationaryLaw cA 2 := by
  funext s
  obtain ⟨a, k⟩ := s
  fin_cases a <;> fin_cases k <;> norm_num [lawTwo, stationaryLaw, weight, Finset.sum_range_succ]

example : lawTwo ᵥ* transition cA = lawTwo := by
  rw [lawTwo_eq]
  exact (unique_stationary_law cA_mem (by norm_num : 0 < 2)).1.2.2

example : ∑ s, lawTwo s = 1 := by
  rw [lawTwo_eq]
  exact (unique_stationary_law cA_mem (by norm_num : 0 < 2)).1.2.1

/-! ### The long run from one state -/

example : Tendsto (fun n => ∑ t, (transition cA ^ n) ((0, 0) : Fin 2 × Fin 1) t * cA t.1) atTop
    (𝓝 (3 / 10)) := by
  have h := (unique_stationary_law (N := 1) cA_mem one_pos).2.2.2.2.2.1 (0, 0)
  have hv : meanPenalty cA 1 = 3 / 10 := by
    norm_num [meanPenalty, actionShare, weight, Finset.sum_range_succ]
  rwa [hv] at h

/-! ### Penalty probabilities $3/5$ and $4/5$ -/

example : Tendsto (meanPenalty cB) atTop (𝓝 (13 / 20)) := by
  have h := ((long_memory_limit cB_mem).2.1 (by norm_num) (by norm_num)).1
  norm_num at h
  exact h

example : ¬ Tendsto (meanPenalty cB) atTop (𝓝 (3 / 5)) := by
  have h := (long_memory_limit cB_mem).2.2.1 (by norm_num)
  norm_num at h
  exact h

/-! ### Equal penalty probabilities -/

example (N : ℕ) (hN : 0 < N) : meanPenalty cC N = 1 / 2 := by
  have h := (long_memory_limit cC_mem).2.2.2 (by norm_num) N hN
  norm_num at h
  exact h
