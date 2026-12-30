/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricScalarSimplicial
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Scalar actions and normalization over ZMod 6

The degree-zero projector preserves the nonzero coefficient 2, and the degree-one
projector kills the actual degeneracy of the coefficient 2.
-/

noncomputable section

open CategoryTheory ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct Simplicial

local notation "coefficientScalarBar" => ModuleCat.Algebra.Hochschild.coefficientBar
local notation "coefficientScalarBarObjIso" =>
  ModuleCat.Algebra.Hochschild.coefficientBarObjIso

namespace MathlibExtTest.Algebra.Homology.Hochschild.ScalarDoldKanNormalizationValues

private abbrev R := ZMod 6

local instance fixtureOppositeModule : Module Rᵐᵒᵖ R :=
  Module.oppositeOfCommutingAction R R

local instance fixtureOppositeComm : SMulCommClass R Rᵐᵒᵖ R :=
  Module.oppositeOfCommutingAction_smulComm R R (R := R)

local instance fixtureOppositeTower : IsScalarTower R Rᵐᵒᵖ R :=
  ⟨fun r a z => smul_assoc r (MulOpposite.unop a) z⟩

private def coefficientWord (n : ℕ) (a : R) : R ⊗[R] TensorPower R n R :=
  a ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin n => (1 : R))

private def evaluateWord (n : ℕ) : R ⊗[R] TensorPower R n R →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map LinearMap.id
      (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin n) R)))

private theorem evaluateWord_apply (n : ℕ) (a : R) : evaluateWord n (coefficientWord n a) = a := by
  simp [evaluateWord, coefficientWord]

example :
    evaluateWord 0
      (rawNativeNormalizationProjector R R R 0 (scalarTensorMap R R R 2 0 (coefficientWord 0 1))) =
      2 := by
  rw [scalarTensorMap_apply, rawNativeNormalizationProjector_smul, ← scalarTensorMap_apply]
  have h : (rawNativeNormalizationProjector R R R 0) (coefficientWord 0 1) =
      coefficientWord 0 1 := by
    rw [rawNativeNormalizationProjector, AlgebraicTopology.DoldKan.PInfty_f_0]
    simp only [LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (coefficientScalarBarObjIso R R R 0).inv_hom_id) (coefficientWord 0 1)
  rw [h, scalarTensorMap_apply, map_smul, evaluateWord_apply, smul_eq_mul, mul_one]

example :
    evaluateWord 1 (coefficientWord 1 2) = 2 ∧
      rawNativeNormalizationProjector R R R 1 (coefficientWord 1 2) = 0 := by
  refine ⟨evaluateWord_apply 1 2, ?_⟩
  let X := coefficientScalarBar R R R
  let e₀ := coefficientScalarBarObjIso R R R 0
  let e₁ := coefficientScalarBarObjIso R R R 1
  let x : X _⦋0⦌ := e₀.inv.hom (coefficientWord 0 2)
  have hdeg : e₁.hom.hom ((X.σ (0 : Fin 1)).hom x) = coefficientWord 1 2 := by
    have h := ModuleCat.Algebra.Hochschild.degeneracy_tprod R R R 0 0 (2 : R)
      (fun _ : Fin 0 => (1 : R))
    change e₁.hom.hom ((X.σ (0 : Fin 1)).hom x) = _ at h
    exact h.trans
      (congrArg (fun t : Fin 1 → R => (2 : R) ⊗ₜ[R] PiTensorProduct.tprod R t) (by
        funext j
        have hj : j = 0 := by
          apply Fin.ext
          have hj_bound := j.isLt
          change j.val = 0
          omega
        subst j
        rfl))
  let P : X _⦋1⦌ ⟶ X _⦋1⦌ := (AlgebraicTopology.DoldKan.PInfty (X := X)).f 1
  have hP : X.σ (0 : Fin 1) ≫ P = 0 :=
    AlgebraicTopology.DoldKan.σ_comp_PInfty X 0
  have hEval : P.hom ((X.σ (0 : Fin 1)).hom x) = 0 := by
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hP) x
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using h
  have hBack : e₁.inv.hom (coefficientWord 1 2) = (X.σ (0 : Fin 1)).hom x := by
    have h := congrArg (fun y => e₁.inv.hom y) hdeg
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e₁.hom_inv_id)
      ((X.σ (0 : Fin 1)).hom x)
    exact h.symm.trans (by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] using he)
  change e₁.hom.hom (P.hom (e₁.inv.hom (coefficientWord 1 2))) = 0
  rw [hBack, hEval, map_zero]

end MathlibExtTest.Algebra.Homology.Hochschild.ScalarDoldKanNormalizationValues
