/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Module.TensorOuterMiddleNaturality
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A torsion-middle matrix coefficient map

The algebra map interchanges the two matrix indices and the coefficient map
doubles the middle `ℤ/3` factor. An independently constructed entry reader
sends the mapped enveloping action to `2`. Reversing the right multiplication
gives `0` under the same reader. All tensors and actions are the original
ones, before any coordinate or homology comparison.
-/

noncomputable section

open scoped TensorProduct
open MulOpposite TensorProduct.OuterMiddleAction

namespace TensorOuterMiddleNaturalityTorsion

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private abbrev V := ZMod 3
private abbrev M := A ⊗[ℤ] (V ⊗[ℤ] A)

local instance instOuterModule : Module (A ⊗[ℤ] Aᵐᵒᵖ) M := outerModule ℤ A V

private def r : A := fun i j => if i = 0 ∧ j = 1 then 1 else 0
private def s : A := fun i j => if i = 1 ∧ j = 0 then 1 else 0

private def φ : A →ₐ[ℤ] A :=
  (Matrix.reindexAlgEquiv ℤ ℤ (Equiv.swap (0 : Fin 2) 1)).toAlgHom

private theorem φ_r : φ r = s := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem φ_s : φ s = r := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def doubleCoefficient : V →ₗ[ℤ] V := (2 : ℤ) • LinearMap.id

private theorem doubleCoefficient_one : doubleCoefficient (1 : V) = 2 := by
  norm_num [doubleCoefficient, LinearMap.smul_apply, LinearMap.id_apply, two_zsmul]

private def entry11 : A →ₗ[ℤ] ℤ where
  toFun a := a 1 1
  map_add' _ _ := rfl
  map_smul' _ _ := by simp only [Matrix.smul_apply, RingHom.id_apply]

private def reader : M →ₗ[ℤ] V :=
  (TensorProduct.lid ℤ V).toLinearMap.comp
    (TensorProduct.map entry11
      ((TensorProduct.rid ℤ V).toLinearMap.comp
        (TensorProduct.map (LinearMap.id : V →ₗ[ℤ] V) entry11)))

private theorem reader_tmul (a b : A) (x : V) :
    reader (a ⊗ₜ[ℤ] (x ⊗ₜ[ℤ] b)) = (a 1 1) • ((b 1 1) • x) := by
  change (TensorProduct.lid ℤ V)
    (entry11 a ⊗ₜ[ℤ] ((TensorProduct.rid ℤ V) (x ⊗ₜ[ℤ] entry11 b))) = _
  have hEntry (c : A) : entry11 c = c 1 1 := rfl
  simp only [TensorProduct.lid_tmul, TensorProduct.rid_tmul, hEntry]

private def scalar : A ⊗[ℤ] Aᵐᵒᵖ := r ⊗ₜ[ℤ] op s
private def point : M := s ⊗ₜ[ℤ] ((1 : V) ⊗ₜ[ℤ] r)

private theorem mapped_action_value :
    letI := outerModule ℤ A V
    reader (coefficientMap φ doubleCoefficient (scalar • point)) = 2 := by
  letI := outerModule ℤ A V
  have hAction : scalar • point = (r * s) ⊗ₜ[ℤ] ((1 : V) ⊗ₜ[ℤ] (r * s)) :=
    TensorProduct.OuterMiddleAction.smul_tmul ℤ A V r s s r (1 : V)
  have hMap :
      coefficientMap φ doubleCoefficient ((r * s) ⊗ₜ[ℤ] ((1 : V) ⊗ₜ[ℤ] (r * s))) =
        φ (r * s) ⊗ₜ[ℤ] (doubleCoefficient (1 : V) ⊗ₜ[ℤ] φ (r * s)) :=
    coefficientMap_tmul φ doubleCoefficient (r * s) (r * s) (1 : V)
  have hRead :
      reader (φ (r * s) ⊗ₜ[ℤ] (doubleCoefficient (1 : V) ⊗ₜ[ℤ] φ (r * s))) =
        (φ (r * s) 1 1) • ((φ (r * s) 1 1) • doubleCoefficient (1 : V)) :=
    reader_tmul (φ (r * s)) (φ (r * s)) (doubleCoefficient (1 : V))
  have hEntry : φ (r * s) 1 1 = 1 := by
    norm_num [map_mul, φ_r, φ_s, r, s, Matrix.mul_apply, Fin.sum_univ_two]
  have hValue : (φ (r * s) 1 1) • ((φ (r * s) 1 1) • doubleCoefficient (1 : V)) = 2 := by
    simp only [hEntry, one_smul, doubleCoefficient_one]
  exact Eq.trans (congrArg (fun y : M => reader (coefficientMap φ doubleCoefficient y)) hAction)
    (Eq.trans (congrArg (fun y : M => reader y) hMap) (Eq.trans hRead hValue))

private def reversedRightProduct : M :=
  (φ r * φ s) ⊗ₜ[ℤ] ((2 : V) ⊗ₜ[ℤ] (φ s * φ r))

private theorem reversedRightProduct_value : reader reversedRightProduct = 0 := by
  norm_num [reversedRightProduct, reader_tmul, φ_r, φ_s, r, s,
    Matrix.mul_apply, Fin.sum_univ_two]

example :
    letI := outerModule ℤ A V
    coefficientMap φ doubleCoefficient (scalar • point) =
        (Algebra.TensorProduct.map φ φ.op) scalar • coefficientMap φ doubleCoefficient point ∧
      reader (coefficientMap φ doubleCoefficient (scalar • point)) = 2 ∧
      reader reversedRightProduct = 0 ∧
      coefficientMap φ doubleCoefficient (scalar • point) ≠ 0 ∧
      (3 : ℕ) • (1 : V) = 0 := by
  letI := outerModule ℤ A V
  refine ⟨coefficientMap_smul φ doubleCoefficient scalar point,
    mapped_action_value, reversedRightProduct_value, ?_, ?_⟩
  · intro h
    have hv := mapped_action_value
    rw [h] at hv
    have hz : reader (0 : M) = 0 := reader.map_zero
    exact (by decide : (0 : V) ≠ 2) (hz.symm.trans hv)
  · exact (by decide : (3 : ℕ) • (1 : V) = 0)

end TensorOuterMiddleNaturalityTorsion
