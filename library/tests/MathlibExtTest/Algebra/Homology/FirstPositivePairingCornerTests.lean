/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.ChainGradedPairingFirstPositive
import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single
import Mathlib.Data.ZMod.Basic

/-!
# The degree-zero second factor of a positive pairing

Over `ZMod 6`, the degree-one left factor and degree-zero right factor
carry lifted regular modules. Their multiplication pairs the unit tensors
to the nonzero element `1` in degree one. The first-positive cokernel
projection kills this element. The both-positive projection preserves it,
since the right complex has zero positive part.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.ChainGradedPairing
open scoped TensorProduct MonoidalCategory ModuleCat.UniverseTensor

namespace FirstPositivePairingCornerTests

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

private def sourceCoordinate : source.X 1 ≅ coefficient :=
  HomologicalComplex.singleObjXSelf shape 1 coefficient

private def sourceValue (r : R) : source.X 1 :=
  sourceCoordinate.inv.hom (ULift.up r : U)

private lemma sourceCoordinate_value (r : R) :
    sourceCoordinate.hom.hom (sourceValue r) = (ULift.up r : U) := by
  simpa only [sourceValue, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
    ConcreteCategory.congr_hom sourceCoordinate.inv_hom_id (ULift.up r : U)

@[simp] private lemma source_d (i j : ℕ) : source.d i j = 0 := rfl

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

private abbrev inputBoundaryZero : source.d 1 0 = 0 := by rfl
namespace FirstPositiveCorner

private def rightFactor : ChainComplex C ℕ :=
  (HomologicalComplex.single C shape 0).obj coefficient

private def rightCoordinate : rightFactor.X 0 ≅ coefficient :=
  HomologicalComplex.singleObjXSelf shape 0 coefficient

private def rightValue (r : R) : rightFactor.X 0 :=
  rightCoordinate.inv.hom (ULift.up r : U)

private lemma rightCoordinate_value (r : R) :
    rightCoordinate.hom.hom (rightValue r) = (ULift.up r : U) :=
  ModuleCat.hom_inv_apply rightCoordinate (ULift.up r : U)

private lemma right_d (i j : ℕ) : rightFactor.d i j = 0 := rfl

private lemma corner_tensor_d (n : ℕ) :
    (HomologicalComplex.tensorObj source rightFactor).d (n + 1) n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := source) (K₂ := rightFactor) (F := MonoidalCategory.curriedTensor C) (c := shape)
  intro p q h
  change ιTensorObj source rightFactor p q (n + 1) h ≫
      (HomologicalComplex.tensorObj source rightFactor).d (n + 1) n =
    ιTensorObj source rightFactor p q (n + 1) h ≫ 0
  rw [ιTensorObj_comp_d_down_nat source rightFactor p q n h]
  simp [source_d, right_d]

private def cornerComponent (p q : ℕ) (_h : p + q = 1) :
    source.X p ⊗ rightFactor.X q ⟶ coefficient :=
  if hp : p = 1 then
    if hq : q = 0 then
      ((HomologicalComplex.singleObjXIsoOfEq shape 1 coefficient p hp).hom ⊗ₘ
        (HomologicalComplex.singleObjXIsoOfEq shape 0 coefficient q hq).hom) ≫ product 1
    else 0
  else 0

private def cornerTotal : (HomologicalComplex.tensorObj source rightFactor).X 1 ⟶ coefficient :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := source) (K₂ := rightFactor) (F := MonoidalCategory.curriedTensor C) (c := shape)
    cornerComponent

private def corner : ChainGradedPairing source rightFactor source :=
  HomologicalComplex.mkHomToSingle cornerTotal (by
    intro i hi
    change 1 + 1 = i at hi
    subst i
    rw [corner_tensor_d, zero_comp])

-- The native coprojection followed by the degree-one component of the corner pairing.
private abbrev pairAt (P : ChainGradedPairing source rightFactor source) (p q n : ℕ)
    (h : p + q = n) : source.X p ⊗ rightFactor.X q ⟶ source.X n :=
  ιTensorObj source rightFactor p q n h ≫ P.f n

private lemma corner_pairAt (p q : ℕ) (h : p + q = 1) :
    pairAt corner p q 1 h = cornerComponent p q h ≫ sourceCoordinate.inv := by
  rw [pairAt, corner, HomologicalComplex.mkHomToSingle_f]
  change ιMapBifunctor source rightFactor (MonoidalCategory.curriedTensor C) shape p q 1 h ≫
    (cornerTotal ≫ sourceCoordinate.inv) = _
  rw [← Category.assoc, cornerTotal, HomologicalComplex.ι_mapBifunctorDesc]

private lemma corner_value (r s : R) :
    (pairAt corner 1 0 1 rfl).hom (sourceValue r ⊗ₜ[R] rightValue s) = sourceValue (r * s) := by
  rw [corner_pairAt]
  simp only [cornerComponent]
  change sourceCoordinate.inv.hom
      ((product 1).hom (TensorProduct.map sourceCoordinate.hom.hom rightCoordinate.hom.hom
        (sourceValue r ⊗ₜ[R] rightValue s))) = _
  rw [TensorProduct.map_tmul, sourceCoordinate_value, rightCoordinate_value, product_tmul,
    one_mul]
  rfl

private lemma source_one_ne_zero : sourceValue 1 ≠ 0 := by
  intro h
  have hv := congrArg sourceCoordinate.hom.hom h
  rw [sourceCoordinate_value, map_zero] at hv
  exact (by decide : (1 : R) ≠ 0) (congrArg ULift.down hv)

example :
    (pairAt corner 1 0 1 rfl).hom (sourceValue 1 ⊗ₜ[R] rightValue 1) = sourceValue 1 ∧
      sourceValue 1 ≠ 0 :=
  ⟨by simpa only [mul_one] using corner_value 1 1, source_one_ne_zero⟩

private abbrev rightBoundaryZero : rightFactor.d 1 0 = 0 := by rfl
private abbrev positiveEmbedding := ChainComplex.kernelTailEmbedding

private abbrev positiveSource := source.stupidTrunc positiveEmbedding

private def positiveCoordinate : positiveSource.X 1 ≅ source.X 1 :=
  source.stupidTruncXIso positiveEmbedding (i := 0) (i' := 1) rfl

private def positiveUnit : positiveSource.X 1 :=
  positiveCoordinate.inv.hom (sourceValue 1)

private abbrev positiveTensor : C := positiveSource.X 1 ⊗ rightFactor.X 0

private def positiveInput : positiveTensor :=
  positiveUnit ⊗ₜ[R] rightValue 1

private abbrev includeBidegree : positiveTensor ⟶ (tensorObj positiveSource rightFactor).X 1 :=
  ιTensorObj positiveSource rightFactor 1 0 1 rfl

private abbrev restrictedComponent : (tensorObj positiveSource rightFactor).X 1 ⟶ source.X 1 :=
  (firstPositivePairing corner inputBoundaryZero).f 1

private abbrev leftInclusion : positiveSource.X 1 ⟶ source.X 1 :=
  (source.positiveStupidTruncInclusion inputBoundaryZero).f 1

private abbrev rightIdentity : rightFactor.X 0 ⟶ rightFactor.X 0 :=
  (𝟙 rightFactor : rightFactor ⟶ rightFactor).f 0

private abbrev cornerComponentOne : source.X 1 ⊗ rightFactor.X 0 ⟶ source.X 1 :=
  pairAt corner 1 0 1 rfl

private lemma leftInclusion_value : leftInclusion.hom positiveUnit = sourceValue 1 := by
  have h : leftInclusion = positiveCoordinate.hom :=
    source.positiveStupidTruncInclusion_f inputBoundaryZero (i := 0) (i' := 1) rfl
  exact (congrArg (fun f : positiveSource.X 1 ⟶ source.X 1 => f.hom positiveUnit) h).trans
    (ModuleCat.hom_inv_apply positiveCoordinate (sourceValue 1))

private lemma rightIdentity_value : rightIdentity.hom (rightValue 1) = rightValue 1 := by
  simp only [rightIdentity, id_f, ModuleCat.hom_id, LinearMap.id_apply]

private lemma restricted_tensor_value :
    (leftInclusion ⊗ₘ rightIdentity).hom positiveInput =
      sourceValue 1 ⊗ₜ[R] rightValue 1 := by
  unfold positiveInput
  rw [ModuleCat.UniverseTensor.hom_tensorHom, TensorProduct.map_tmul, leftInclusion_value,
    rightIdentity_value]

private lemma restricted_bidegree_value :
    restrictedComponent.hom (includeBidegree.hom positiveInput) = sourceValue 1 := by
  have h : includeBidegree ≫ restrictedComponent =
      (leftInclusion ⊗ₘ rightIdentity) ≫ cornerComponentOne :=
    firstPositivePairing_pairAt corner inputBoundaryZero 1 0 1 rfl
  have hread := congrArg
    (fun f : positiveTensor ⟶ source.X 1 => f.hom positiveInput) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hread
  have hvalue : cornerComponentOne.hom (sourceValue 1 ⊗ₜ[R] rightValue 1) = sourceValue 1 := by
    simpa only [mul_one] using corner_value 1 1
  exact hread.trans
    ((congrArg (fun a => cornerComponentOne.hom a) restricted_tensor_value).trans hvalue)

/-- The first-positive cokernel kills the unit value from bidegree `(1, 0)`. -/
example : ((firstPositiveProjection corner inputBoundaryZero).f 1).hom (sourceValue 1) = 0 := by
  let π := (firstPositiveProjection corner inputBoundaryZero).f 1
  have hcomp : restrictedComponent ≫ π = 0 := by
    simpa only [comp_f, zero_f] using
      congrArg (fun f => f.f 1) (firstPositivePairing_comp_projection corner inputBoundaryZero)
  have hz := congrArg
    (fun f : (tensorObj positiveSource rightFactor).X 1 ⟶
      (firstPositiveCokernel corner inputBoundaryZero).X 1 =>
      f.hom (includeBidegree.hom positiveInput)) hcomp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hz
  exact (congrArg (fun a => π.hom a) restricted_bidegree_value).symm.trans hz

private lemma rightPositiveX_isZero (n : ℕ) :
    IsZero ((rightFactor.stupidTrunc positiveEmbedding).X n) := by
  cases n with
  | zero =>
    exact rightFactor.isZero_stupidTrunc_X positiveEmbedding 0 (by
      intro i h
      change i + 1 = 0 at h
      exact Nat.succ_ne_zero i h)
  | succ n =>
    let e := rightFactor.stupidTruncXIso positiveEmbedding (i := n) (i' := n + 1) rfl
    have hz : IsZero (rightFactor.X (n + 1)) :=
      HomologicalComplex.isZero_single_obj_X shape 0 coefficient (n + 1) (Nat.succ_ne_zero n)
    exact hz.of_iso e

/-- The same nonzero unit value survives after restricting both input factors. -/
example : ((strictPositiveProjection corner inputBoundaryZero rightBoundaryZero).f 1).hom
    (sourceValue 1) ≠ 0 := by
  have hright : rightFactor.positiveStupidTruncInclusion rightBoundaryZero = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (rightPositiveX_isZero n).eq_of_src _ _
  have hzero : strictPositivePairing corner inputBoundaryZero rightBoundaryZero = 0 := by
    let leftIncl := source.positiveStupidTruncInclusion inputBoundaryZero
    let rightTrunc := rightFactor.stupidTrunc positiveEmbedding
    have ht : tensorHom leftIncl (0 : rightTrunc ⟶ rightFactor) = 0 := by
      apply HomologicalComplex.hom_ext
      intro n
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q h
      change ιMapBifunctor (source.stupidTrunc positiveEmbedding) rightTrunc
          (MonoidalCategory.curriedTensor C) shape p q n h ≫
        (mapBifunctorMap leftIncl (0 : rightTrunc ⟶ rightFactor)
          (MonoidalCategory.curriedTensor C) shape).f n =
        ιMapBifunctor (source.stupidTrunc positiveEmbedding) rightTrunc
          (MonoidalCategory.curriedTensor C) shape p q n h ≫ 0
      rw [ι_mapBifunctorMap]
      simp only [zero_f, Functor.map_zero, zero_comp, comp_zero]
    unfold strictPositivePairing
    rw [hright, ht, zero_comp]
  have hcond : strictPositivePairing corner inputBoundaryZero rightBoundaryZero ≫ 𝟙 source = 0 := by
    rw [hzero, zero_comp]
  let e : strictPositiveCokernel corner inputBoundaryZero rightBoundaryZero ⟶ source :=
    cokernel.desc (strictPositivePairing corner inputBoundaryZero rightBoundaryZero)
      (𝟙 source) hcond
  have hfac : strictPositiveProjection corner inputBoundaryZero rightBoundaryZero ≫ e =
      𝟙 source := cokernel.π_desc (strictPositivePairing corner inputBoundaryZero rightBoundaryZero)
        (𝟙 source) hcond
  intro hz
  let readout : (strictPositiveCokernel corner inputBoundaryZero rightBoundaryZero).X 1 →ₗ[R]
      source.X 1 := (e.f 1).hom
  have h := congrArg (fun f : source ⟶ source => (f.f 1).hom (sourceValue 1)) hfac
  change readout (((strictPositiveProjection corner inputBoundaryZero rightBoundaryZero).f 1).hom
    (sourceValue 1)) = sourceValue 1 at h
  have hreadZero := (congrArg (fun x => readout x) hz).trans readout.map_zero
  exact source_one_ne_zero (h.symm.trans hreadZero)

end FirstPositiveCorner

end FirstPositivePairingCornerTests
