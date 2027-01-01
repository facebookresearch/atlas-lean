/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Homology.Hochschild.CoefficientMapFunctoriality.Raw
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Two genuine scalar maps on the actual polynomial torsion coefficient

Polynomial Z acts by evaluation at zero on ULift¹(ZMod4). The independent
coefficient maps2·id and3·id compose to a map sending1 to2≠0. The actual
bar and raw chain maps use the public composition rules.
-/
noncomputable section
open CategoryTheory
open scoped TensorProduct MonoidalCategory
namespace CoefficientMapFunctorialityTest
private abbrev A := Polynomial ℤ
private abbrev M := ULift.{1} (ZMod 4)
local instance : Module A M :=
  Module.compHom M (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) 0)
local instance : MonoidalCategoryStruct (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 1} (R := ℤ)
local instance : MonoidalCategory (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 1} (R := ℤ)
local instance : MonoidalPreadditive (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 1} (R := ℤ)

private def doubleA : M →ₗ[A] M := (2 : A) • LinearMap.id
private def tripleA : M →ₗ[A] M := (3 : A) • LinearMap.id
private def double : M →ₗ[ℤ] M := doubleA.restrictScalars ℤ
private def triple : M →ₗ[ℤ] M := tripleA.restrictScalars ℤ
private theorem double_compatible (a : A) (m : M) :
    double (a • m) = (AlgHom.id ℤ A) a • double m := doubleA.map_smul a m
private theorem triple_compatible (a : A) (m : M) :
    triple (a • m) = (AlgHom.id ℤ A) a • triple m := tripleA.map_smul a m

private theorem double_one : double (ULift.up (1 : ZMod 4)) = ULift.up (2 : ZMod 4) := by
  change (2 : A) • (ULift.up (1 : ZMod 4) : M) = ULift.up (2 : ZMod 4)
  rw [two_smul]
  decide
private theorem triple_two : triple (ULift.up (2 : ZMod 4)) = ULift.up (2 : ZMod 4) := by
  change (3 : A) • (ULift.up (2 : ZMod 4) : M) = ULift.up (2 : ZMod 4)
  rw [show (3 : A) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
  decide
private theorem actual_composite_scalar :
    (triple.comp double) (ULift.up (1 : ZMod 4)) = ULift.up (2 : ZMod 4) := by
  rw [LinearMap.comp_apply, double_one, triple_two]

private abbrev raw := ModuleCat.Algebra.Hochschild.Symmetric.chainComplex ℤ A M
private def coefficientOne : M ⊗[ℤ] TensorPower ℤ 0 A :=
  ULift.up (1 : ZMod 4) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)
private def coefficientTwo : M ⊗[ℤ] TensorPower ℤ 0 A :=
  ULift.up (2 : ZMod 4) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)

private theorem coefficientTwo_ne_zero : coefficientTwo ≠ 0 := by
  let e₀ : TensorPower ℤ 0 A ≃ₗ[ℤ] ℤ := PiTensorProduct.isEmptyEquiv (Fin 0)
  let e : (M ⊗[ℤ] TensorPower ℤ 0 A) ≃ₗ[ℤ] M :=
    (TensorProduct.congr (LinearEquiv.refl ℤ M) e₀).trans (TensorProduct.rid ℤ M)
  have he : e coefficientTwo = ULift.up (2 : ZMod 4) := by
    change ((TensorProduct.congr (LinearEquiv.refl ℤ M) e₀).trans
      (TensorProduct.rid ℤ M)) (ULift.up (2 : ZMod 4) ⊗ₜ[ℤ]
        PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)) = _
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.rid_tmul, one_smul]
  intro h
  have hz := (congrArg e h).trans (map_zero e)
  exact (by decide : (ULift.up (2 : ZMod 4) : M) ≠ 0) (he.symm.trans hz)

private def first : raw ⟶ raw :=
  ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap
    (AlgHom.id ℤ A) double double_compatible
private def second : raw ⟶ raw :=
  ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap
    (AlgHom.id ℤ A) triple triple_compatible

private theorem actual_chain_composition :
    first ≫ second =
      ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap
        ((AlgHom.id ℤ A).comp (AlgHom.id ℤ A)) (triple.comp double)
        (fun a m => (congrArg triple (double_compatible a m)).trans
          (triple_compatible ((AlgHom.id ℤ A) a) (double m))) :=
  ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap_comp
    (AlgHom.id ℤ A) (AlgHom.id ℤ A) double triple double_compatible triple_compatible

private theorem actual_composite_chain_value :
    ((first ≫ second).f 0).hom coefficientOne = coefficientTwo := by
  rw [actual_chain_composition, ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap_f]
  change ModuleCat.Algebra.Hochschild.linearMap
    (((AlgHom.id ℤ A).comp (AlgHom.id ℤ A)).toNonUnitalAlgHom)
      (triple.comp double) 0 coefficientOne = coefficientTwo
  dsimp only [coefficientOne, coefficientTwo]
  rw [ModuleCat.Algebra.Hochschild.linearMap_tprod, actual_composite_scalar]
  rfl
private theorem actual_composite_chain_nonzero :
    ((first ≫ second).f 0).hom coefficientOne ≠ 0 := by
  rw [actual_composite_chain_value]
  exact coefficientTwo_ne_zero

private theorem actual_bar_composition :
    ModuleCat.Algebra.Hochschild.Symmetric.coefficientBarMap (AlgHom.id ℤ A)
        double double_compatible ≫
      ModuleCat.Algebra.Hochschild.Symmetric.coefficientBarMap (AlgHom.id ℤ A)
        triple triple_compatible =
    ModuleCat.Algebra.Hochschild.Symmetric.coefficientBarMap
      ((AlgHom.id ℤ A).comp (AlgHom.id ℤ A)) (triple.comp double)
      (fun a m => (congrArg triple (double_compatible a m)).trans
        (triple_compatible ((AlgHom.id ℤ A) a) (double m))) :=
  ModuleCat.Algebra.Hochschild.Symmetric.coefficientBarMap_comp
    (AlgHom.id ℤ A) (AlgHom.id ℤ A) double triple double_compatible triple_compatible

end CoefficientMapFunctorialityTest
