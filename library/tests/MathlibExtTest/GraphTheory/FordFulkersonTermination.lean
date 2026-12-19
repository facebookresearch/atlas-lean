/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.FordFulkersonTermination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for integral Ford–Fulkerson termination

Checks a positive-capacity run, its terminal staying steps, a bound for every run on the
same network, and backward cancellation on a four-vertex network.
-/

namespace MathlibExtTest.GraphTheory.FordFulkersonTermination

open MathlibExt.GraphTheory.FordFulkersonTermination
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

private def capacity (a b : Fin 2) : ℝ := if a = 0 ∧ b = 1 then 2 else 0

private def vertices (i : ℕ) : Fin 2 := if i = 0 then 0 else 1

private def run (i : ℕ) : Fin 2 → Fin 2 → ℝ := if i = 0 then 0 else capacity

private theorem capacity_feasible : IsFeasibleFlow capacity 0 1 capacity := by
  refine ⟨?_, fun _ _ => le_refl _, ?_⟩
  · intro a b
    simp only [capacity]
    split <;> norm_num
  · intro a h0 h1
    fin_cases a <;> contradiction

private theorem capacity_integral : IsIntegralCap capacity := by
  intro a b
  by_cases h : a = 0 ∧ b = 1
  · exact ⟨2, by simp [capacity, h]⟩
  · exact ⟨0, by simp [capacity, h]⟩

private theorem capacity_terminal : ¬∃ n vv, IsResidualPath capacity 0 1 capacity n vv := by
  rintro ⟨n, vv, h0, hstep, hn⟩
  have hpos : 0 < n := by
    by_contra h
    have heq : n = 0 := by omega
    rw [heq, h0] at hn
    norm_num at hn
  have h := hstep 0 hpos
  rw [h0] at h
  simp [IsResidualStep, capacity] at h

private theorem direct_step : IsFFStep capacity 0 1 0 capacity := by
  refine ⟨1, vertices, fun _ => true, 2, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, by decide, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      norm_num [vertices, capacity]
    · intro i j hi hj heq
      interval_cases i <;> interval_cases j <;> norm_num [vertices] at heq <;> rfl
  · refine ⟨by norm_num, by decide, ?_, 0, by decide, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      norm_num [gap, vertices, capacity]
    · norm_num [gap, vertices, capacity]
  · funext a b
    fin_cases a <;> fin_cases b <;> norm_num [augment, vertices, capacity, Finset.sum_range_succ]

private theorem run_valid : IsFFRun capacity 0 1 run := by
  refine ⟨rfl, ?_⟩
  intro i
  by_cases hi : i = 0
  · subst i
    exact Or.inr direct_step
  · exact Or.inl ⟨by simpa [run, hi] using capacity_terminal, by simp [run, hi]⟩

private theorem direct_run_stays : run 1 0 1 = 2 ∧ ∀ j, 1 ≤ j → run j = run 1 := by
  refine ⟨rfl, ?_⟩
  intro j hj
  have hj0 : j ≠ 0 := by omega
  rw [run, ite_eq_right hj0]
  rfl

private theorem every_run_has_value_two (fs : ℕ → Fin 2 → Fin 2 → ℝ)
    (hr : IsFFRun capacity 0 1 fs) :
    ∃ k, k ≤ 2 ∧ flowValue 0 (fs k) = 2 ∧
      (¬∃ n vv, IsResidualPath capacity 0 1 (fs k) n vv) ∧
      ∀ j, k ≤ j → fs j = fs k := by
  obtain ⟨F, hF⟩ := ford_fulkerson_terminates_integral capacity 0 1
    (by norm_num) (by decide) capacity_feasible.1 capacity_integral
  obtain ⟨k, hk, hf, _, hvalue, hmax, hn, hstay⟩ := hF fs hr
  have hv : flowValue 0 capacity = 2 := by norm_num [flowValue, capacity, Fin.sum_univ_succ]
  have hlow : 2 ≤ flowValue 0 (fs k) := by simpa only [hv] using hmax capacity capacity_feasible
  have hhigh : flowValue 0 (fs k) ≤ 2 := by
    have h := flowValue_le_cutCapacity capacity 0 1 (fs k) hf {0} (by simp [IsSTCut])
    simpa [cutCapacity, capacity, Fin.sum_univ_succ] using h
  have heq : flowValue 0 (fs k) = 2 := le_antisymm hhigh hlow
  have hFtwo : F = 2 := by
    have : (F : ℝ) = (2 : ℝ) := hvalue.symm.trans heq
    exact_mod_cast this
  exact ⟨k, by simpa [hFtwo] using hk, heq, hn, hstay⟩

private def cancellationCapacity (a b : Fin 4) : ℝ :=
  if (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨
    (a = 2 ∧ b = 3) then 1 else 0

private def cancellationFlow (a b : Fin 4) : ℝ :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) then 1 else 0

private def cancellationVertices (i : ℕ) : Fin 4 :=
  if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else 3

private def cancellationDirections (i : ℕ) : Bool := decide (i ≠ 1)

private theorem cancellation_feasible :
    IsFeasibleFlow cancellationCapacity 0 3 cancellationFlow := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [cancellationFlow]
    split <;> norm_num
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num [cancellationFlow, cancellationCapacity]
  · intro a h0 h3
    fin_cases a
    · exact False.elim (h0 rfl)
    · norm_num [cancellationFlow, Fin.sum_univ_succ]
    · norm_num [cancellationFlow, Fin.sum_univ_succ]
    · exact False.elim (h3 rfl)

private theorem cancellation_path :
    IsDirectedResidualPath cancellationCapacity 0 3 cancellationFlow 3
      cancellationVertices cancellationDirections := by
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · intro i hi
    interval_cases i <;>
      norm_num [cancellationVertices, cancellationDirections, cancellationCapacity,
        cancellationFlow]
  · intro i j hi hj heq
    interval_cases i <;> interval_cases j <;> norm_num [cancellationVertices] at heq <;> rfl

private theorem cancellation_bottleneck :
    IsBottleneck cancellationCapacity cancellationFlow 3 cancellationVertices
      cancellationDirections 1 := by
  refine ⟨by norm_num, by decide, ?_, 1, by decide, ?_⟩
  · intro i hi
    interval_cases i <;>
      norm_num [gap, cancellationVertices, cancellationDirections, cancellationCapacity,
        cancellationFlow]
  · norm_num [gap, cancellationVertices, cancellationDirections, cancellationFlow]

private theorem backward_cancellation :
    IsFFStep cancellationCapacity 0 3 cancellationFlow
      (augment cancellationFlow 3 cancellationVertices cancellationDirections 1) ∧
    augment cancellationFlow 3 cancellationVertices cancellationDirections 1 1 2 = 0 ∧
    augment cancellationFlow 3 cancellationVertices cancellationDirections 1 0 2 = 1 ∧
    augment cancellationFlow 3 cancellationVertices cancellationDirections 1 1 3 = 1 := by
  refine ⟨⟨3, cancellationVertices, cancellationDirections, 1,
    cancellation_path, cancellation_bottleneck, rfl⟩, ?_⟩
  simp only [augment, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [cancellationVertices, cancellationDirections, cancellationFlow]

end MathlibExtTest.GraphTheory.FordFulkersonTermination
