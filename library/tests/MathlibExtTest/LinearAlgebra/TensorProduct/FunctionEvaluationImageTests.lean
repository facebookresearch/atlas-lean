/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationImage
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for the range of tensor evaluation

The scalar function algebra consists of the integer functions on two Boolean coordinates
that depend only on the first coordinate. The two coefficient functions are independent
indicators of that first coordinate. Varying the second coordinate alone detects failure
of range membership.
-/

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationImageTest

private abbrev Point := Bool × Bool
private abbrev Coeff := Fin 2 → ℤ

private def S : Subalgebra ℤ (Point → ℤ) where
  carrier := { f | ∀ x y : Point, x.1 = y.1 → f x = f y }
  mul_mem' ha hb x y h := by
    rw [Pi.mul_apply, Pi.mul_apply, ha x y h, hb x y h]
  add_mem' ha hb x y h := by
    rw [Pi.add_apply, Pi.add_apply, ha x y h, hb x y h]
  algebraMap_mem' _ _ _ _ := rfl

private def indicator (bit : Bool) (x : Point) : ℤ := if x.1 = bit then 1 else 0

private def leftIndicator : S := ⟨indicator false, fun x y h ↦ by simp only [indicator, h]⟩
private def rightIndicator : S := ⟨indicator true, fun x y h ↦ by simp only [indicator, h]⟩

private theorem indicators_independent (a b : ℤ)
    (h : ∀ x, a * leftIndicator.val x + b * rightIndicator.val x = 0) : a = 0 ∧ b = 0 := by
  exact ⟨by simpa [leftIndicator, rightIndicator, indicator] using h (false, false),
    by simpa [leftIndicator, rightIndicator, indicator] using h (true, false)⟩

example : leftIndicator.val (false, false) ≠ leftIndicator.val (true, false) ∧
    rightIndicator.val (false, false) ≠ rightIndicator.val (true, false) := by decide

private abbrev basis : Module.Basis (Fin 2) ℤ Coeff := Pi.basisFun ℤ (Fin 2)

private def good (x : Point) (i : Fin 2) : ℤ :=
  if i = 0 then leftIndicator.val x else rightIndicator.val x

private theorem good_mem : good ∈ (S.tensorEvalPi Coeff).range := by
  apply (S.mem_tensorEvalPi_range_iff basis good).mpr
  intro i
  by_cases hi : i = 0
  · simpa only [Pi.basisFun_repr, good, ite_eq_left hi] using leftIndicator.property
  · simpa only [Pi.basisFun_repr, good, ite_eq_right hi] using rightIndicator.property

private def goodRange : (S.tensorEvalPi Coeff).range := ⟨good, good_mem⟩

private def expectedTensor : S ⊗[ℤ] Coeff :=
  leftIndicator ⊗ₜ[ℤ] basis 0 + rightIndicator ⊗ₜ[ℤ] basis 1

-- The actual inverse is the tensor sum of the two linearly independent indicator functions.
private theorem inverse_value :
    (S.tensorEvalPiRangeEquiv basis).symm goodRange = expectedTensor := by
  rw [S.tensorEvalPiRangeEquiv_symm_apply, Fin.sum_univ_two, expectedTensor]
  have hleft : (⟨fun x ↦ basis.repr (goodRange.val x) 0,
      (S.mem_tensorEvalPi_range_iff basis goodRange.val).mp goodRange.property 0⟩ : S) =
      leftIndicator := by
    apply Subtype.ext
    funext x
    simp only [goodRange, Pi.basisFun_repr, good, ite_true]
  have hright : (⟨fun x ↦ basis.repr (goodRange.val x) 1,
      (S.mem_tensorEvalPi_range_iff basis goodRange.val).mp goodRange.property 1⟩ : S) =
      rightIndicator := by
    apply Subtype.ext
    funext x
    simp only [goodRange, Pi.basisFun_repr, good, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rw [hleft, hright]

example : S.tensorEvalPiRangeEquiv basis expectedTensor = goodRange := by
  rw [← inverse_value, AlgEquiv.apply_symm_apply]

-- Evaluating the actual forward map of the reconstructed tensor gives distinguishable values.
example : (S.tensorEvalPiRangeEquiv basis expectedTensor).val (false, true) 0 = 1 ∧
    (S.tensorEvalPiRangeEquiv basis expectedTensor).val (false, true) 1 = 0 ∧
    (S.tensorEvalPiRangeEquiv basis expectedTensor).val (true, false) 0 = 0 ∧
    (S.tensorEvalPiRangeEquiv basis expectedTensor).val (true, false) 1 = 1 := by
  rw [← inverse_value, AlgEquiv.apply_symm_apply]
  decide

private def excluded (x : Point) (i : Fin 2) : ℤ :=
  if i = 0 then (if x.2 then 1 else 0) else rightIndicator.val x

-- The coefficient of basis index zero detects failure of range membership.
example : excluded ∉ (S.tensorEvalPi Coeff).range := by
  intro h
  have hc := (S.mem_tensorEvalPi_range_iff basis excluded).mp h 0
  change ∀ x y : Point, x.1 = y.1 → basis.repr (excluded x) 0 = basis.repr (excluded y) 0 at hc
  have hbad := hc (false, false) (false, true) rfl
  simp [excluded] at hbad

end FunctionEvaluationImageTest
