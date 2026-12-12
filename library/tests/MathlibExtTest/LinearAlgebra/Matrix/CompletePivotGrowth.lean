/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CompletePivotGrowth
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace CompletePivotGrowthTest
open Matrix

private noncomputable def entry (i j : ℕ) : ℝ :=
  if i < 2 ∧ j < 2 then if i = 1 ∧ j = 1 then -1 else 1
  else if i = 2 ∧ j = 2 then 1 / 2 else 0

private noncomputable def input : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ entry i.val j.val

-- A tied maximum is chosen in the leading Hadamard block. Padding the final array with
-- large numbers must not affect the growth factor: only its upper left entry is active.
private noncomputable def stages (k i j : ℕ) : ℝ :=
  if k = 0 then entry i j
  else if k = 1 then if i = 0 ∧ j = 0 then -2 else if i = 1 ∧ j = 1 then 1 / 2 else 0
  else if i = 0 ∧ j = 0 then 1 / 2 else 1000

private theorem trace_ok : input.IsCompletePivotTrace stages := by
  refine ⟨⟨1, 1, ?_⟩, ?_, ?_, ?_⟩
  · intro i j; rfl
  · intro k i j hi hj
    have h₁ : k ≤ 2 := by omega
    have h₂ : i ≤ 2 := by omega
    have h₃ : j ≤ 2 := by omega
    interval_cases k <;> interval_cases i <;> interval_cases j <;> norm_num [stages, entry] at *
  · intro k hk; have : k ≤ 1 := by omega
    interval_cases k <;> norm_num [stages, entry]
  · intro k i j hi hj
    have h₁ : k ≤ 1 := by omega
    have h₂ : i ≤ 1 := by omega
    have h₃ : j ≤ 1 := by omega
    interval_cases k <;> interval_cases i <;> interval_cases j <;> norm_num [stages, entry] at *

-- The largest intermediate entry has magnitude two, but the last pivot is only one half.
example : input.eliminationGrowthFactor stages = 2 ∧ |stages 2 0 0| = 1 / 2 := by
  have top : IsGreatest {x : ℝ | ∃ k i j : ℕ, k + i < 3 ∧ k + j < 3 ∧ |stages k i j| = x} 2 := by
    refine ⟨⟨1, 0, 0, by decide, by decide, by norm_num [stages]⟩, ?_⟩
    rintro _ ⟨k, i, j, hi, hj, rfl⟩; apply (trace_ok.2.1 k i j hi hj).trans
    have hk : k ≤ 2 := by omega
    interval_cases k <;> norm_num [stages, entry]
  have initial : IsGreatest (Set.range fun ij : Fin 3 × Fin 3 ↦ |input ij.1 ij.2|) 1 := by
    refine ⟨⟨(0, 0), by norm_num [input, entry]⟩, ?_⟩
    rintro _ ⟨⟨i, j⟩, rfl⟩; fin_cases i <;> fin_cases j <;> norm_num [input, entry]
  unfold eliminationGrowthFactor; rw [top.csSup_eq, initial.csSup_eq]; norm_num [stages]

example : input.eliminationGrowthFactor stages ≤ Real.sqrt 3 * Real.sqrt
    (∏ j ∈ Finset.Icc 2 (3 : ℕ), (j : ℝ) ^ (1 / ((j : ℝ) - 1))) := by
  exact eliminationGrowthFactor_le_wilkinson (by decide)
    (by norm_num [input, entry, det_fin_three]) trace_ok

end CompletePivotGrowthTest
