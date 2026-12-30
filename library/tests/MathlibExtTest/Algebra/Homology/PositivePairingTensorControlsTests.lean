/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.ChainGradedPairing
import MathlibExt.Algebra.Homology.TensorDifferentialDownNat
import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic

/-!
# Graded tensor controls over ZMod 6

Both tensor factors are concentrated in chain degree one. Their degree-two
pairing into the target is twice multiplication. The tensor 1 ⊗ 1 maps
to the nonzero value 2, and the tensor 3 ⊗ 1 is nonzero and maps to zero.
Multiplication by three on the target also kills the value 2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.ChainGradedPairing
open scoped TensorProduct MonoidalCategory ModuleCat.UniverseTensor

namespace PositivePairingTensorControlsTests

private abbrev R := ZMod 6
private abbrev U := ULift.{1} R
private abbrev C := ModuleCat.{1} R
private abbrev shape := ComplexShape.down ℕ

local instance : MonoidalCategoryStruct C :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 1} (R := R)

local instance : MonoidalCategory C :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 1} (R := R)

local instance : MonoidalPreadditive C :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 1} (R := R)

private abbrev coefficient : C := ModuleCat.of R U

private def source : ChainComplex C ℕ :=
  (HomologicalComplex.single C shape 1).obj coefficient

private def target : ChainComplex C ℕ :=
  (HomologicalComplex.single C shape 2).obj coefficient

private def sourceCoordinate : source.X 1 ≅ coefficient :=
  HomologicalComplex.singleObjXSelf shape 1 coefficient

private def targetCoordinate : target.X 2 ≅ coefficient :=
  HomologicalComplex.singleObjXSelf shape 2 coefficient

private def sourceValue (r : R) : source.X 1 :=
  sourceCoordinate.inv.hom (ULift.up r : U)

private def targetValue (r : R) : target.X 2 :=
  targetCoordinate.inv.hom (ULift.up r : U)

private lemma sourceCoordinate_value (r : R) :
    sourceCoordinate.hom.hom (sourceValue r) = (ULift.up r : U) := by
  simpa only [sourceValue, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
    ConcreteCategory.congr_hom sourceCoordinate.inv_hom_id (ULift.up r : U)

private lemma targetCoordinate_value (r : R) :
    targetCoordinate.hom.hom (targetValue r) = (ULift.up r : U) := by
  simpa only [targetValue, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
    ConcreteCategory.congr_hom targetCoordinate.inv_hom_id (ULift.up r : U)

private lemma targetValue_ne_zero {r : R} (hr : r ≠ 0) :
    targetValue r ≠ 0 := by
  intro h
  have hh := congrArg targetCoordinate.hom.hom h
  rw [targetCoordinate_value, map_zero] at hh
  exact hr (congrArg ULift.down hh)

@[simp] private lemma source_d (i j : ℕ) : source.d i j = 0 := rfl

private lemma tensor_d (n : ℕ) :
    (HomologicalComplex.tensorObj source source).d (n + 1) n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := source) (K₂ := source) (F := MonoidalCategory.curriedTensor C) (c := shape)
  intro p q h
  change ιTensorObj source source p q (n + 1) h ≫
      (HomologicalComplex.tensorObj source source).d (n + 1) n =
    ιTensorObj source source p q (n + 1) h ≫ 0
  rw [ιTensorObj_comp_d_down_nat source source p q n h]
  simp [source_d]

private def product (c : R) : coefficient ⊗ coefficient ⟶ coefficient :=
  ModuleCat.ofHom (c • (λ_ coefficient).hom.hom)

private lemma product_tmul (c r s : R) :
    (product c).hom ((ULift.up r : U) ⊗ₜ[R] (ULift.up s : U)) =
      (ULift.up (c * (r * s)) : U) := by
  change c • ((TensorProduct.lid R U)
    ((TensorProduct.congr (ULift.moduleEquiv : U ≃ₗ[R] R)
      (LinearEquiv.refl R U)) ((ULift.up r : U) ⊗ₜ[R] (ULift.up s : U)))) = _
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  rfl

private def component (c : R) (p q : ℕ) (_h : p + q = 2) :
    source.X p ⊗ source.X q ⟶ coefficient :=
  if hp : p = 1 then
    if hq : q = 1 then
      ((HomologicalComplex.singleObjXIsoOfEq shape 1 coefficient p hp).hom ⊗ₘ
        (HomologicalComplex.singleObjXIsoOfEq shape 1 coefficient q hq).hom) ≫ product c
    else 0
  else 0

private def totalComponent (c : R) :
    (HomologicalComplex.tensorObj source source).X 2 ⟶ coefficient :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := source) (K₂ := source) (F := MonoidalCategory.curriedTensor C) (c := shape) (component c)

private def pairing (c : R) : ChainGradedPairing source source target :=
  HomologicalComplex.mkHomToSingle (totalComponent c) (by
    intro i hi
    change 2 + 1 = i at hi
    subst i
    rw [tensor_d, zero_comp])

private lemma pairing_pairAt_one (c : R) :
    pair (pairing c) 1 1 =
      (MonoidalCategory.tensorIso sourceCoordinate sourceCoordinate).hom ≫
        product c ≫ targetCoordinate.inv := by
  have h : (1 : ℕ) + 1 = 2 := rfl
  change ιTensorObj source source 1 1 2 h ≫ (pairing c).f 2 = _
  rw [pairing, HomologicalComplex.mkHomToSingle_f]
  change ιMapBifunctor source source (MonoidalCategory.curriedTensor C) shape 1 1 2 h ≫
      (totalComponent c ≫ targetCoordinate.inv) = _
  rw [← Category.assoc, totalComponent, HomologicalComplex.ι_mapBifunctorDesc]
  simp only [component] <;> rfl

private lemma pairing_pairAt_value (c r s : R) :
    (pair (pairing c) 1 1).hom
        (sourceValue r ⊗ₜ[R] sourceValue s) = targetValue (c * (r * s)) := by
  rw [pairing_pairAt_one]
  change targetCoordinate.inv.hom
      ((product c).hom (TensorProduct.map sourceCoordinate.hom.hom
        sourceCoordinate.hom.hom (sourceValue r ⊗ₜ[R] sourceValue s))) = _
  rw [TensorProduct.map_tmul, sourceCoordinate_value, sourceCoordinate_value,
    product_tmul]
  rfl

private def tensorValue (r s : R) :
    (HomologicalComplex.tensorObj source source).X 2 :=
  (ιTensorObj source source 1 1 2 rfl).hom (sourceValue r ⊗ₜ[R] sourceValue s)

private lemma pairing_value (c r s : R) :
    ((pairing c).f 2).hom (tensorValue r s) = targetValue (c * (r * s)) := by
  change (pair (pairing c) 1 1).hom
    (sourceValue r ⊗ₜ[R] sourceValue s) = _
  exact pairing_pairAt_value c r s

example :
    ((pairing 2).f 2).hom (tensorValue 1 1) = targetValue 2 ∧
      targetValue 2 ≠ 0 := by
  constructor
  · simpa using pairing_value 2 1 1
  · exact targetValue_ne_zero (by decide)

example :
    tensorValue 3 1 ≠ 0 ∧ ((pairing 2).f 2).hom (tensorValue 3 1) = 0 := by
  constructor
  · intro h
    have hh := congrArg ((pairing 1).f 2).hom h
    rw [pairing_value, map_zero, one_mul, mul_one] at hh
    exact targetValue_ne_zero (by decide : (3 : R) ≠ 0) hh
  · have h : (2 : R) * (3 * 1) = 0 := by decide
    rw [pairing_value, h]
    change targetCoordinate.inv.hom (0 : U) = 0
    exact map_zero _

namespace Postcomposition

private def targetThree : target ⟶ target :=
  (HomologicalComplex.single C shape 2).map
    (ModuleCat.ofHom (X := coefficient) (Y := coefficient)
      ((3 : R) • (LinearMap.id : U →ₗ[R] U)))

private lemma targetThree_value (r : R) :
    (targetThree.f 2).hom (targetValue r) = targetValue (3 * r) := by
  rw [targetThree, HomologicalComplex.single_map_f_self]
  change targetCoordinate.inv.hom
    ((3 : R) • targetCoordinate.hom.hom (targetValue r)) = _
  rw [targetCoordinate_value]
  rfl

example : (targetThree.f 2).hom (targetValue 2) = 0 ∧ targetValue 2 ≠ 0 := by
  refine ⟨?_, targetValue_ne_zero (by decide)⟩
  rw [targetThree_value, show (3 : R) * 2 = 0 by decide]
  exact targetCoordinate.inv.hom.map_zero

end Postcomposition

end PositivePairingTensorControlsTests
