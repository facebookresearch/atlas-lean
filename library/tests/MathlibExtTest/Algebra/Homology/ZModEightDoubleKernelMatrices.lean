/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.ZModEightDoubleOperatorData
meta import Mathlib.Tactic.FinCases

/-!
# Noncommuting original matrix coefficients on an actual double kernel

The original within-block `E01,E10` coefficients preserve both independent
operators. Their earned native double-kernel maps remain noncommuting,
detected by the original value-four kernel vector. Neither a model action
nor a nonzero-kernel outcome is supplied as a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ZModEightDoubleOperator

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CommutingOperators

/-- The first original matrix gives its earned native double-kernel map. -/
def kernelUpper : K ⟶ K :=
  doubleKernelMap b c operators_commute b c operators_commute u01 upper_first upper_second

/-- The second original matrix gives its earned native double-kernel map. -/
def kernelLower : K ⟶ K :=
  doubleKernelMap b c operators_commute b c operators_commute u10 lower_first lower_second

/-- The first native map retains the original coefficient value after inclusion. -/
theorem kernelUpper_value (x : K) :
    doubleKernelι b c operators_commute (kernelUpper x) =
      u01 (doubleKernelι b c operators_commute x) :=
  congrArg (fun f : K ⟶ V => f x)
    (doubleKernelMap_ι b c operators_commute b c operators_commute
      u01 upper_first upper_second)

/-- The second native map retains the original coefficient value after inclusion. -/
theorem kernelLower_value (x : K) :
    doubleKernelι b c operators_commute (kernelLower x) =
      u10 (doubleKernelι b c operators_commute x) :=
  congrArg (fun f : K ⟶ V => f x)
    (doubleKernelMap_ι b c operators_commute b c operators_commute
      u10 lower_first lower_second)

/-- The actual lower matrix carries the original first kernel vector to its companion. -/
theorem kernelLower_k0 : kernelLower k0 = k1 := by
  apply (ModuleCat.mono_iff_injective (doubleKernelι b c operators_commute)).mp inferInstance
  rw [kernelLower_value, k0_inclusion, k1_inclusion]
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The actual upper matrix carries the companion back to the original kernel vector. -/
theorem kernelUpper_k1 : kernelUpper k1 = k0 := by
  apply (ModuleCat.mono_iff_injective (doubleKernelι b c operators_commute)).mp inferInstance
  rw [kernelUpper_value, k1_inclusion, k0_inclusion]
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The actual upper matrix kills the original first kernel vector. -/
theorem kernelUpper_k0 : kernelUpper k0 = 0 := by
  apply (ModuleCat.mono_iff_injective (doubleKernelι b c operators_commute)).mp inferInstance
  rw [kernelUpper_value, k0_inclusion, map_zero]
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Noncommutative matrix order survives in the actual double-kernel maps. -/
theorem doubleKernel_matrix_order_noncommutes :
    kernelLower ≫ kernelUpper ≠ kernelUpper ≫ kernelLower := by
  intro h
  have hx := congrArg (fun f : K ⟶ K => f k0) h
  change kernelUpper (kernelLower k0) = kernelLower (kernelUpper k0) at hx
  rw [kernelLower_k0, kernelUpper_k1, kernelUpper_k0, map_zero] at hx
  exact k0_nonzero hx

end MathlibExtTest.ZModEightDoubleOperator
