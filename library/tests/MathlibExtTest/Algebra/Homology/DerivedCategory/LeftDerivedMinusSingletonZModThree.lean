/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveResolutionMinusSingleReaderUnit
import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Data.ZMod.Basic

/-!
# Bounded-above singleton tensor controls over ZMod 3

Tensor the free presentation ℤ —×3→ ℤ → ℤ/3 on the right by ℤ/3.
The homology class of the tensor of the two units reads as 1 in cohomological degree −1,
and cohomology in degree 1 vanishes. In degree zero the actual bounded-above counit
maps the class of the same tensor of units to 1 under the target singleton readout.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory TensorProduct

namespace MathlibExtTest.DerivedCategory.MinusSingletonTensorThree

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev V : C := ModuleCat.of ℤ (ZMod 3)
private abbrev F : C ⥤ C := MonoidalCategory.tensorRight V

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C

private def timesThree : Z ⟶ Z :=
  ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def quotient : Z ⟶ V :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod 3)).toIntLinearMap)

private def presentation : ShortComplex C := ShortComplex.mk timesThree quotient (by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((3 : ℤ) • x : ℤ) : ZMod 3) = 0
  rw [smul_eq_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨x, rfl⟩)

private lemma presentation_exact : presentation.ShortExact := by
  have hExact : Function.Exact timesThree quotient := by
    intro x
    change (x : ZMod 3) = 0 ↔ ∃ y : ℤ, (3 : ℤ) • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hScale (y : ℤ) : ((3 : ℕ) : ℤ) * y = (3 : ℤ) • y :=
      (congrArg (fun n : ℤ => n * y) (rfl : ((3 : ℕ) : ℤ) = (3 : ℤ))).trans
        (smul_eq_mul (3 : ℤ) y).symm
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, (hScale y).symm.trans hy.symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, hy.symm.trans (hScale y).symm⟩
  have hInj : Function.Injective timesThree := by
    change Function.Injective (fun x : ℤ => (3 : ℤ) • x)
    intro x y h
    exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) (by simpa only [smul_eq_mul] using h)
  have hSurj : Function.Surjective quotient := by
    change Function.Surjective (fun x : ℤ => (x : ZMod 3))
    exact ZMod.intCast_surjective
  exact ModuleCat.shortComplex_shortExact presentation hExact hInj hSurj

private def P : ProjectiveResolution V := by
  have hProjective : Projective Z :=
    ModuleCat.projective_of_free (M := Z) (Module.Basis.singleton Unit ℤ)
  exact @ProjectiveResolution.ofPresentation C _ _ presentation presentation_exact
    hProjective hProjective

private abbrev K := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
private abbrev L := (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex
private abbrev S := (F.mapHomologicalComplex (.up ℤ)).obj
  ((CochainComplex.singleFunctor C 0).obj V)

private abbrev H (n : ℤ) : C :=
  (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor C n).obj
    (F.leftDerivedFunctorMinus.obj
      ((DerivedCategory.Minus.Q C).obj (ProjectiveResolution.singleMinusInput V)))

private lemma resolutionAugmentation : P.π.f 0 = quotient := by
  change (ProjectiveResolution.presentationAugmentation presentation).f 0 = presentation.g
  exact ProjectiveResolution.presentationAugmentation_f_zero presentation

private lemma resolutionDifferential : P.complex.d 1 0 = timesThree := by
  change (ProjectiveResolution.presentationComplex presentation).d 1 0 = presentation.f
  exact ProjectiveResolution.presentationComplex_d_zero presentation

private lemma tensor_d_one : K.d 1 0 = 0 := by
  change F.map (P.complex.d 1 0) = 0
  rw [resolutionDifferential]
  change (timesThree ▷ V) = 0
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  change (timesThree ▷ V) (x ⊗ₜ[ℤ] y) = 0
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply]
  change (((3 : ℤ) • x) ⊗ₜ[ℤ] y : ℤ ⊗[ℤ] ZMod 3) = 0
  have hThree : (3 : ℤ) • y = 0 := by
    rw [zsmul_eq_mul, show ((3 : ℤ) : ZMod 3) = 0 by decide, zero_mul]
  rw [TensorProduct.smul_tmul, hThree, TensorProduct.tmul_zero]

private lemma tensor_d_two : K.d 2 1 = 0 := by
  have h : P.complex.d 2 1 = 0 := by
    change (ProjectiveResolution.presentationComplex presentation).d 2 1 = 0
    exact ProjectiveResolution.presentationComplex_d_succ presentation 0
  change F.map (P.complex.d 2 1) = 0
  rw [h, Functor.map_zero]

private def tensorGenerator : Z ⟶ F.obj Z :=
  ModuleCat.ofHom ((TensorProduct.mk ℤ ℤ (ZMod 3)).flip (1 : ZMod 3))

private def rawOne : Z ⟶ K.X (1 : ℕ) := tensorGenerator

private def unitReader : F.obj Z ⟶ V :=
  ModuleCat.ofHom ((TensorProduct.lid ℤ (ZMod 3)).toLinearMap)

private def termOneReader : K.X (1 : ℕ) ⟶ V := unitReader

private def resolutionOne : Z ⟶ K.homology 1 :=
  K.liftCycles' rawOne 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
    (by rw [tensor_d_one, comp_zero]) ≫ K.homologyπ 1

private def resolutionOneReader : K.homology 1 ⟶ V :=
  K.homologyι 1 ≫ K.descOpcycles' termOneReader 2
    (show (ComplexShape.down ℕ).Rel 2 1 from rfl) (by rw [tensor_d_two, zero_comp])

private lemma resolutionOne_read :
    resolutionOne ≫ resolutionOneReader = tensorGenerator ≫ unitReader := by
  change resolutionOne ≫ resolutionOneReader = rawOne ≫ termOneReader
  simp only [resolutionOne, resolutionOneReader, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.p_descOpcycles]

private def insertMinusOne : K.homology 1 ⟶ H (-1) :=
  (P.coefficientExtendHomologyIso F 1).inv ≫
    (P.minusSingleModelCohomologyIso F (-((1 : ℕ) : ℤ))).inv

private def minusOneReader : H (-1) ⟶ K.homology 1 :=
  (P.minusSingleReaderIso F 1).hom ≫ (P.isoLeftDerivedObj F 1).hom

private lemma insertMinusOne_read : insertMinusOne ≫ minusOneReader = 𝟙 _ := by
  unfold insertMinusOne minusOneReader
  rw [P.minusSingleReaderIso_resolution_readout F 1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

example :
    (minusOneReader ≫ resolutionOneReader) ((resolutionOne ≫ insertMinusOne) (1 : ℤ)) =
      (1 : ZMod 3) := by
  change (resolutionOne ≫ insertMinusOne ≫ minusOneReader ≫ resolutionOneReader) (1 : ℤ) = _
  rw [← Category.assoc insertMinusOne minusOneReader resolutionOneReader, insertMinusOne_read,
    Category.id_comp, resolutionOne_read]
  change (TensorProduct.lid ℤ (ZMod 3)) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 3)) = 1
  simp only [TensorProduct.lid_tmul, one_smul]

private lemma modelDegreeOne_isZero : IsZero (L.X 1) :=
  F.map_isZero (CochainComplex.isZero_of_isStrictlyLE P.cochainComplex 0 1 (by decide))

example : IsZero (H (1 : ℤ)) := by
  have h : L.ExactAt (1 : ℤ) := HomologicalComplex.ExactAt.of_isZero modelDegreeOne_isZero
  exact h.isZero_homology.of_iso (P.minusSingleModelCohomologyIso F 1)

private abbrev cochainZeroCoordinate : P.cochainComplex.X (0 : ℤ) ≅ Z :=
  P.cochainComplexXIso 0 0 rfl

private abbrev singletonZeroCoordinate : ((CochainComplex.singleFunctor C 0).obj V).X 0 ≅ V :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 V
private abbrev augmentation : L ⟶ S := (F.mapHomologicalComplex (.up ℤ)).map P.π'

private def rawCochainZero : Z ⟶ L.X 0 :=
  tensorGenerator ≫ (F.mapIso cochainZeroCoordinate).inv

private def modelZeroClass : Z ⟶ L.homology 0 :=
  L.liftCycles' rawCochainZero 1 (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
    (modelDegreeOne_isZero.eq_of_tgt _ _) ≫ L.homologyπ 0

private def boundedZeroClass : Z ⟶ H 0 :=
  modelZeroClass ≫ (P.minusSingleModelCohomologyIso F 0).inv

private def productReader : F.obj V ⟶ V :=
  ModuleCat.ofHom (LinearMap.mul' ℤ (ZMod 3))

private def zeroTargetTermReader : S.X 0 ⟶ V :=
  (F.mapIso singletonZeroCoordinate).hom ≫ productReader

private lemma singleton_incoming_zero : S.d (-1) 0 = 0 := by
  change F.map (((CochainComplex.singleFunctor C 0).obj V).d (-1) 0) = 0
  rw [CochainComplex.singleFunctor_obj_d, Functor.map_zero]

private def zeroTargetReader : S.homology 0 ⟶ V :=
  S.homologyι 0 ≫ S.descOpcycles' zeroTargetTermReader (-1)
    (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) (by rw [singleton_incoming_zero, zero_comp])

private abbrev counit : H 0 ⟶ S.homology 0 :=
  ProjectiveResolution.minusSingleCohomologyCounit (X := V) F 0

private lemma counit_on_model :
    (P.minusSingleModelCohomologyIso F 0).inv ≫ counit = homologyMap augmentation 0 := by
  change (P.minusSingleModelCohomologyIso F 0).inv ≫
    ProjectiveResolution.minusSingleCohomologyCounit (X := V) F 0 = _
  rw [← P.minusSingleModelCohomologyIso_augmentation F 0, Iso.inv_hom_id_assoc]

private lemma counit_on_model_read :
    boundedZeroClass ≫ counit ≫ zeroTargetReader =
      rawCochainZero ≫ augmentation.f 0 ≫ zeroTargetTermReader := by
  have h : (P.minusSingleModelCohomologyIso F 0).inv ≫ counit ≫ zeroTargetReader =
      homologyMap augmentation 0 ≫ zeroTargetReader := by
    rw [← Category.assoc, counit_on_model]
  rw [boundedZeroClass, Category.assoc, h]
  simp only [modelZeroClass, zeroTargetReader, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.p_descOpcycles]

private lemma augmentation_coordinate :
    (F.mapIso cochainZeroCoordinate).inv ≫ augmentation.f 0 ≫
      (F.mapIso singletonZeroCoordinate).hom = F.map quotient := by
  change F.map cochainZeroCoordinate.inv ≫ F.map (P.π'.f 0) ≫
    F.map singletonZeroCoordinate.hom = F.map quotient
  let q : Z ⟶ V := P.π.f (0 : ℕ)
  have hπ : P.π'.f (0 : ℤ) =
      cochainZeroCoordinate.hom ≫ q ≫ singletonZeroCoordinate.inv := P.π'_f_zero
  have hq : q = quotient := resolutionAugmentation
  have h : cochainZeroCoordinate.inv ≫ P.π'.f 0 ≫ singletonZeroCoordinate.hom = quotient := by
    rw [hπ]
    have hCancel : cochainZeroCoordinate.inv ≫
        (cochainZeroCoordinate.hom ≫ q ≫ singletonZeroCoordinate.inv) ≫
          singletonZeroCoordinate.hom = q := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact hCancel.trans hq
  calc
    _ = F.map (cochainZeroCoordinate.inv ≫ P.π'.f 0 ≫ singletonZeroCoordinate.hom) := by
      simp only [Functor.map_comp]
    _ = _ := congrArg (fun f : Z ⟶ V => F.map f) h

example : (counit ≫ zeroTargetReader) (boundedZeroClass (1 : ℤ)) = (1 : ZMod 3) := by
  change (boundedZeroClass ≫ counit ≫ zeroTargetReader) (1 : ℤ) = _
  have hRead : boundedZeroClass ≫ counit ≫ zeroTargetReader =
      tensorGenerator ≫ F.map quotient ≫ productReader := by
    rw [counit_on_model_read]
    simpa only [rawCochainZero, zeroTargetTermReader, Category.assoc] using
      congrArg (fun f : F.obj Z ⟶ F.obj V =>
        tensorGenerator ≫ f ≫ productReader) augmentation_coordinate
  have hq : quotient (1 : ℤ) = (1 : ZMod 3) := by
    change ((1 : ℤ) : ZMod 3) = 1
    exact Int.cast_one
  calc
    _ = (tensorGenerator ≫ F.map quotient ≫ productReader) (1 : ℤ) :=
      congrArg (fun f : Z ⟶ V => f (1 : ℤ)) hRead
    _ = productReader ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ZMod 3)) := by
      change productReader ((quotient ▷ V) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 3))) = _
      rw [ModuleCat.MonoidalCategory.whiskerRight_apply, hq]
    _ = 1 := by
      change (LinearMap.mul' ℤ (ZMod 3)) ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ZMod 3)) = 1
      simp only [LinearMap.mul'_apply, one_mul]

end MathlibExtTest.DerivedCategory.MinusSingletonTensorThree
