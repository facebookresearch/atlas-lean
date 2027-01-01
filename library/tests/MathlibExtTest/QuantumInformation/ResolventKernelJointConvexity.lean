/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.ResolventKernelJointConvexity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for nonnegative weighted sums of resolvent kernels -/

open Matrix
open scoped ComplexOrder

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- Both pairs are singular and the weights sum to five. -/
example :
    let P : Mat := diagonal ![1, 0]
    resolventKernel ((2 : ℝ) • P) ((3 : ℝ) • P) 1 ≤
      2 * resolventKernel P 0 1 + 3 * resolventKernel 0 P 1 := by
  intro P
  have hP : P.PosSemidef := by
    rw [show P = diagonal ![1, 0] from rfl, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  simpa [Fin.sum_univ_two] using JointResolvent.weighted ![P, 0] ![0, P] ![2, 3]
    (by intro j; fin_cases j <;> norm_num)
    (by intro j; fin_cases j; exact hP; exact PosSemidef.zero)
    (by intro j; fin_cases j; exact PosSemidef.zero; exact hP) 1 one_pos

/-- A zero weight is allowed even when it is the only weight. -/
example : resolventKernel (0 : Mat) 0 2 ≤ 0 := by
  simpa using JointResolvent.weighted (fun _ : Fin 1 => (1 : Mat)) (fun _ => 1)
    (fun _ => 0) (fun _ => le_rfl) (fun _ => PosSemidef.one) (fun _ => PosSemidef.one)
    2 (by norm_num)

/-- The family and the matrix index type can both be empty. -/
example : resolventKernel (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 1 ≤ 0 := by
  simpa using JointResolvent.weighted (ι := Fin 0) (J := Fin 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => PosSemidef.zero) (fun _ => PosSemidef.zero)
    1 one_pos
