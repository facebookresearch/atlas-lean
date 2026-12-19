/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScalingConvergence
import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScalingTriangular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests of alternating row and column scaling, including sparse and infeasible supports. -/

open SinkhornMargins Filter Topology

-- Unequal targets and a disconnected support on a genuinely rectangular matrix.
example : MarginScalingConverges (!![1, 1, 0; 0, 0, 2] : Matrix (Fin 2) (Fin 3) ℝ)
    ![3, 4] ![1, 2, 4] := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 0, 0, 2]
  let B : Matrix (Fin 2) (Fin 3) ℝ := !![1, 2, 0; 0, 0, 4]
  have h := prescribedMarginScaling_tfae (A := A) (r := ![3, 4]) (c := ![1, 2, 4])
    (by decide) (by decide) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A])
    (fun i => by fin_cases i <;> norm_num) (fun j => by fin_cases j <;> norm_num)
  apply (h.1.out 2 3).mp
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [A,B]
  · funext i; fin_cases i <;> norm_num [B, rowTotals, Fin.sum_univ_succ]
  · funext j; fin_cases j <;> norm_num [B, colTotals, Fin.sum_univ_two]

-- The triangular tables converge to the identity, but the accumulated factors cannot
-- both converge to strictly positive limits: unit targets force the upper-right entry to zero.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    Tendsto (marginScalingTable A (fun _ => 1) (fun _ => 1)) atTop (𝓝 1) ∧
    ¬ MarginScalingConverges A (fun _ => 1) (fun _ => 1) := by
  intro A
  refine ⟨marginScalingTable_upperTriangular_tendsto_one, ?_⟩
  have h := prescribedMarginScaling_tfae (A := A) (r := fun _ => 1) (c := fun _ => 1)
    (by decide) (by decide) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A])
    (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  intro hconv
  obtain ⟨B,hB,hs,hrow,hcol⟩ := (h.1.out 3 2).mp hconv
  have h₁ := congrFun hrow 1
  have h₂ := congrFun hcol 1
  have hz : B 1 0 = 0 := le_antisymm (le_of_not_gt (by simpa [A] using (hs 1 0).mp)) (hB ..)
  have hp : 0 < B 0 1 := (hs ..).mpr (by norm_num [A])
  simp only [rowTotals, colTotals, Fin.sum_univ_two, hz, zero_add] at h₁ h₂
  linarith
