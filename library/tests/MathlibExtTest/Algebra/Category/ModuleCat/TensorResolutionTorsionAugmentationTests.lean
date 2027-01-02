/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.TensorProjectiveResolutionAssociativityUniverse
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A nonzero tensor-resolution augmentation class with torsion coefficients

The scalar ring is ℤᵐᵒᵖ in Type 0 and the coefficient carrier is a Type 2 copy of ZMod 6ᵐᵒᵖ.
Both factors are nonflat. The chosen projective resolution's epic augmentation supplies a
preimage of the actual unit coefficient. The tensor of these two preimages defines a
zeroth-homology class of the tensor total. Its canonical comparison and augmentation images
are the tensor of the two units, detected as one by multiplication.

The coefficient map two lifts through the native projective-resolution comparison. The
resulting tensor homology map has detector value two and satisfies the augmentation square.
No homology comparison inverse is used to choose the source point, and no positive Tor
vanishing is assumed for these nonflat coefficients.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct ModuleCat.UniverseTensor

namespace TensorResolutionTorsionAugmentationTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private abbrev U := ULift.{2} A
private instance : Algebra R A := (Int.castRingHom (ZMod 6)).op.toAlgebra
private instance : Module R A := Algebra.toModule
private abbrev C := ModuleCat.{2} R
private abbrev M : C := ModuleCat.of R U
local instance : Module R M := M.isModule

local instance : MonoidalCategoryStruct C :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 2} (R := R)
local instance : MonoidalCategory C :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 2} (R := R)
local instance : MonoidalPreadditive C :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 2} (R := R)

private abbrev oneM : M := ULift.up (op (1 : ZMod 6))
private abbrev P : ProjectiveResolution M := projectiveResolution M
private abbrev π₀ : P.complex.X 0 ⟶ M := P.π.f 0

private theorem π₀_surjective : Function.Surjective π₀ := by
  have hπ : Epi (P.π.f 0) := inferInstance
  have hs : Function.Surjective (P.π.f 0) :=
    (ModuleCat.epi_iff_surjective (P.π.f 0)).mp hπ
  simpa only [π₀] using! hs

private def liftOne : P.complex.X 0 := Classical.choose (π₀_surjective oneM)
private theorem π₀_liftOne : π₀.hom liftOne = oneM :=
  Classical.choose_spec (π₀_surjective oneM)

private abbrev total : ChainComplex C ℕ := HomologicalComplex.tensorObj P.complex P.complex
private abbrev targetTensor : C := MonoidalCategory.tensorObj (C := C) M M
private abbrev sourceTensor : MonoidalCategory.tensorObj (C := C)
    (P.complex.X 0) (P.complex.X 0) := liftOne ⊗ₜ[R] liftOne
private abbrev inclusion : MonoidalCategory.tensorObj (C := C)
    (P.complex.X 0) (P.complex.X 0) ⟶ total.X 0 :=
  HomologicalComplex.ιTensorObj P.complex P.complex 0 0 0 rfl
private abbrev totalValue : total.X 0 := inclusion.hom sourceTensor
private abbrev κ : total.X 0 ⟶ total.homology 0 := ChainComplex.homologyZeroClass total
private abbrev classOne : total.homology 0 := κ.hom totalValue
private abbrev oneTensor : targetTensor := oneM ⊗ₜ[R] oneM
private abbrev comparison : total.homology 0 ≅ targetTensor :=
  ModuleCat.UniverseTensor.tensorResolutionHomologyZeroIso.{0, 2} R P P

private def unlift : U ≃ₗ[R] A := ULift.moduleEquiv
private def multiplication : TensorProduct R U U →ₗ[R] U :=
  unlift.symm.toLinearMap.comp ((LinearMap.mul' R A).comp
    (TensorProduct.map unlift.toLinearMap unlift.toLinearMap))
private def detector : targetTensor ⟶ M := ModuleCat.ofHom multiplication

private lemma multiplication_tmul (x y : U) :
    multiplication (x ⊗ₜ[R] y) = unlift.symm (unlift x * unlift y) := by
  change unlift.symm ((LinearMap.mul' R A)
    (TensorProduct.map unlift.toLinearMap unlift.toLinearMap (x ⊗ₜ[R] y))) =
      unlift.symm (unlift x * unlift y)
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
  simp only [LinearEquiv.coe_coe]

private lemma detector_one : (detector.hom oneTensor).down.unop = (1 : ZMod 6) := by
  change (multiplication (oneM ⊗ₜ[R] oneM)).down.unop = 1
  rw [multiplication_tmul]
  change (op (1 : ZMod 6) * op (1 : ZMod 6)).unop = 1
  decide

private lemma comparison_classOne : comparison.hom.hom classOne = oneTensor := by
  have h := ModuleCat.UniverseTensor.ι_tensorResolutionHomologyZeroIso_hom.{0, 2} R P P
  have hv := congrArg (fun f : MonoidalCategory.tensorObj (C := C)
      (P.complex.X 0) (P.complex.X 0) ⟶ targetTensor => f.hom sourceTensor) h
  change comparison.hom.hom classOne =
    TensorProduct.map π₀.hom π₀.hom (liftOne ⊗ₜ[R] liftOne) at hv
  rw [TensorProduct.map_tmul, π₀_liftOne] at hv
  exact hv

private lemma detector_classOne :
    (detector.hom (comparison.hom.hom classOne)).down.unop = (1 : ZMod 6) :=
  (congrArg (fun x : targetTensor => (detector.hom x).down.unop)
    comparison_classOne).trans detector_one

private lemma classOne_ne_zero : classOne ≠ 0 := by
  intro h
  have hz : (detector.hom (comparison.hom.hom classOne)).down.unop = 0 :=
    (congrArg (fun x : total.homology 0 =>
      (detector.hom (comparison.hom.hom x)).down.unop) h).trans
      ((congrArg (fun x : targetTensor => (detector.hom x).down.unop)
        comparison.hom.hom.map_zero).trans
          (congrArg (fun x : M => x.down.unop) detector.hom.map_zero))
  exact (by decide : (1 : ZMod 6) ≠ 0) (detector_classOne.symm.trans hz)

private abbrev augmentation :=
  ModuleCat.UniverseTensor.tensorResolutionAugmentation.{0, 2} R P P

private lemma augmentation_value : (augmentation.f 0).hom totalValue = oneTensor := by
  have h := ModuleCat.UniverseTensor.ι_tensorResolutionAugmentation_zero.{0, 2} R P P
  have hv := congrArg (fun f : MonoidalCategory.tensorObj (C := C)
      (P.complex.X 0) (P.complex.X 0) ⟶ targetTensor => f.hom sourceTensor) h
  change (augmentation.f 0).hom totalValue =
    TensorProduct.map π₀.hom π₀.hom (liftOne ⊗ₜ[R] liftOne) at hv
  rw [TensorProduct.map_tmul, π₀_liftOne] at hv
  exact hv

private abbrev two : R := op (2 : ℤ)
private abbrev coefficient : M ⟶ M := two • (𝟙 M)
private abbrev coefficientLift : ProjectiveResolution.Hom P P coefficient :=
  ProjectiveResolution.liftHom coefficient P P
private abbrev identityLift : ProjectiveResolution.Hom P P (𝟙 M) :=
  ProjectiveResolution.Hom.id P
private abbrev totalMap : total ⟶ total :=
  HomologicalComplex.tensorHom coefficientLift.hom identityLift.hom
private abbrev homologyMap : total.homology 0 ⟶ total.homology 0 :=
  HomologicalComplex.homologyMap totalMap 0

private lemma coefficient_coordinate :
    (detector.hom ((coefficient ⊗ₘ 𝟙 M).hom oneTensor)).down.unop = (2 : ZMod 6) := by
  change (detector.hom (TensorProduct.map coefficient.hom LinearMap.id
    (oneM ⊗ₜ[R] oneM))).down.unop = 2
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  change (multiplication ((coefficient.hom oneM) ⊗ₜ[R] oneM)).down.unop = 2
  rw [multiplication_tmul]
  change (op (2 : ZMod 6) * op (1 : ZMod 6)).unop = 2
  decide

private lemma mapped_classOne_coordinate :
    (detector.hom (comparison.hom.hom (homologyMap.hom classOne))).down.unop =
      (2 : ZMod 6) := by
  have h := ModuleCat.UniverseTensor.tensorResolutionHomologyZeroIso_naturality.{0, 2}
    R P P P P coefficient (𝟙 M) coefficientLift identityLift
  have hv := congrArg (fun f : total.homology 0 ⟶ targetTensor => f.hom classOne) h
  change comparison.hom.hom (homologyMap.hom classOne) =
    (coefficient ⊗ₘ 𝟙 M).hom (comparison.hom.hom classOne) at hv
  exact (congrArg (fun x : targetTensor => (detector.hom x).down.unop) hv).trans
    ((congrArg (fun x : targetTensor =>
      (detector.hom ((coefficient ⊗ₘ 𝟙 M).hom x)).down.unop)
        comparison_classOne).trans coefficient_coordinate)

example : ¬ Module.Flat R M := by
  intro h
  let : Module.Flat R M := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneM = 0 := by decide
  have hm : oneM = 0 := Module.Flat.isSMulRegular_of_isRegular (M := M) hr
    (hz.trans (smul_zero (op (6 : ℤ))).symm)
  exact (by decide : oneM ≠ 0) hm

example : π₀.hom liftOne = oneM := π₀_liftOne
example : (detector.hom oneTensor).down.unop = (1 : ZMod 6) := detector_one
example : comparison.hom.hom classOne = oneTensor := comparison_classOne
example : classOne ≠ 0 := classOne_ne_zero
example : (augmentation.f 0).hom totalValue = oneTensor := augmentation_value

example (n : ℕ) : Projective (total.X n) :=
  ModuleCat.UniverseTensor.tensorResolutionTotal_projective.{0, 2} R P P n

example : totalMap ≫ augmentation = augmentation ≫
    (ChainComplex.single₀ C).map (coefficient ⊗ₘ 𝟙 M) :=
  ModuleCat.UniverseTensor.tensorResolutionAugmentation_naturality.{0, 2}
    R P P P P coefficient (𝟙 M) coefficientLift identityLift

example : homologyMap ≫ comparison.hom = comparison.hom ≫ (coefficient ⊗ₘ 𝟙 M) :=
  ModuleCat.UniverseTensor.tensorResolutionHomologyZeroIso_naturality.{0, 2}
    R P P P P coefficient (𝟙 M) coefficientLift identityLift

example : (detector.hom (comparison.hom.hom (homologyMap.hom classOne))).down.unop =
    (2 : ZMod 6) := mapped_classOne_coordinate

end TensorResolutionTorsionAugmentationTests
