/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.Embedding.NonnegativeExtensionCoefficientIso
public import MathlibExt.Algebra.Homology.DerivedCategory.PlusHomologyFactors
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Tactic

/-!
# Ordinary right derivation from the native injective single model

The original injective-resolution augmentation extends by zero to a quasi-isomorphism
from the native degree-zero single complex. Its target is degreewise injective, so the
native bounded-below right-derived unit is invertible without a coefficient acyclicity
or exactness assumption. Native homology charts compute ordinary right derivation and
preserve original resolution lifts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D]

private instance enoughInjectivesOfResolutions : EnoughInjectives C where
  presentation X := ⟨{
    J := (injectiveResolution X).cocomplex.X 0
    injective := inferInstance
    f := (injectiveResolution X).ι.f 0
    mono := inferInstance }⟩

namespace InjectiveResolution

private theorem extendedCocomplex_strictlyGE_zero {X : C} (I : InjectiveResolution X) :
    (I.cocomplex.extend ComplexShape.embeddingUpNat).IsStrictlyGE 0 := by
  change (I.cocomplex.extend ComplexShape.embeddingUpNat).IsStrictlySupported
    (ComplexShape.embeddingUpIntGE 0)
  refine ⟨fun i hi => ?_⟩
  exact I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat i (fun n => by
    simpa [ComplexShape.embeddingUpNat, ComplexShape.embeddingUpIntGE] using hi n)

/-- The original zero-extended injective cocomplex, with its native lower bound. -/
def nativeCocomplexPlus {X : C} (I : InjectiveResolution X) : CochainComplex.Plus C :=
  ⟨I.cocomplex.extend ComplexShape.embeddingUpNat, 0,
    by exact extendedCocomplex_strictlyGE_zero I⟩

/-- The original extended cochain lift between chosen injective resolutions. -/
def nativeCocomplexPlusMap {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) : nativeCocomplexPlus I ⟶ nativeCocomplexPlus J :=
  ObjectProperty.homMk (extendMap φ ComplexShape.embeddingUpNat)

/-- Native single complexes bundled in the bounded-below category. -/
def nativeSingleCochainFunctor : C ⥤ CochainComplex.Plus C :=
  (CochainComplex.plus C).lift (CochainComplex.singleFunctor C (0 : ℤ))
    (fun X => ⟨0, inferInstance⟩)

/-- The native localization comparison for the original degree-zero single. -/
def nativeSingleLocalizationIso (X : C) :
    DerivedCategory.Plus.Q.obj (nativeSingleCochainFunctor.obj X) ≅
      (DerivedCategory.Plus.singleFunctor C 0).obj X :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.Plus.QCompιIso C).app (nativeSingleCochainFunctor.obj X) ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso C 0).app X).symm)

/-- The original augmentation from the single complex to its extended injective model. -/
def nativeSingleAugmentation {X : C} (I : InjectiveResolution X) :
    nativeSingleCochainFunctor.obj X ⟶ nativeCocomplexPlus I :=
  ObjectProperty.homMk
    ((extendSingleIso ComplexShape.embeddingUpNat X (0 : ℕ) (0 : ℤ) rfl).inv ≫
      extendMap I.ι ComplexShape.embeddingUpNat)

theorem nativeSingleAugmentation_quasiIso {X : C} (I : InjectiveResolution X) :
    QuasiIso (nativeSingleAugmentation I).hom := by
  dsimp [nativeSingleAugmentation]
  infer_instance

private theorem nativeSingleAugmentation_zero {X : C} (I : InjectiveResolution X) :
    (nativeSingleAugmentation I).hom.f 0 ≫
        (I.cocomplex.extendXIso ComplexShape.embeddingUpNat (by rfl)).hom = I.ι.f 0 := by
  simp [nativeSingleAugmentation,
    extendSingleIso_inv_f ComplexShape.embeddingUpNat X (0 : ℕ) (0 : ℤ) rfl,
    extendMap_f I.ι ComplexShape.embeddingUpNat (by rfl), nativeSingleCochainFunctor,
    singleObjXSelf, singleObjXIsoOfEq, Category.assoc]

theorem nativeSingleAugmentation_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    nativeSingleCochainFunctor.map f ≫ nativeSingleAugmentation J =
      nativeSingleAugmentation I ≫ nativeCocomplexPlusMap I J φ := by
  apply (CochainComplex.Plus.ι C).map_injective
  apply from_single_hom_ext
  apply (cancel_mono (J.cocomplex.extendXIso ComplexShape.embeddingUpNat (by rfl)).hom).1
  change ((CochainComplex.singleFunctor C (0 : ℤ)).map f).f 0 ≫
      (nativeSingleAugmentation J).hom.f 0 ≫ _ =
    (nativeSingleAugmentation I).hom.f 0 ≫ (extendMap φ ComplexShape.embeddingUpNat).f 0 ≫ _
  rw [nativeSingleAugmentation_zero J, extendMap_f φ ComplexShape.embeddingUpNat (by rfl)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, nativeSingleAugmentation_zero I]
  simpa [single_map_f_self, singleObjXSelf, singleObjXIsoOfEq] using hφ.symm

private theorem nativeSingleLocalizationIso_inv_naturality {X Y : C} (f : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor C 0).map f ≫ (nativeSingleLocalizationIso Y).inv =
      (nativeSingleLocalizationIso X).inv ≫ DerivedCategory.Plus.Q.map
        (nativeSingleCochainFunctor.map f) := by
  have h : DerivedCategory.Plus.Q.map (nativeSingleCochainFunctor.map f) ≫
      (nativeSingleLocalizationIso Y).hom =
    (nativeSingleLocalizationIso X).hom ≫ (DerivedCategory.Plus.singleFunctor C 0).map f := by
    apply DerivedCategory.Plus.ι.map_injective
    simp only [nativeSingleLocalizationIso, Functor.preimageIso_hom, Functor.map_preimage,
      Functor.map_comp, Iso.trans_hom, Iso.symm_hom]
    have hQ := (DerivedCategory.Plus.QCompιIso C).hom.naturality
      (nativeSingleCochainFunctor.map f)
    have hS := (DerivedCategory.Plus.singleFunctorιIso C 0).inv.naturality f
    rw [← Category.assoc, hQ, Category.assoc, hS, Category.assoc]
  calc
    _ = (nativeSingleLocalizationIso X).inv ≫
        ((nativeSingleLocalizationIso X).hom ≫
          (DerivedCategory.Plus.singleFunctor C 0).map f) ≫
        (nativeSingleLocalizationIso Y).inv := by simp [Category.assoc]
    _ = (nativeSingleLocalizationIso X).inv ≫
        (DerivedCategory.Plus.Q.map (nativeSingleCochainFunctor.map f) ≫
          (nativeSingleLocalizationIso Y).hom) ≫
        (nativeSingleLocalizationIso Y).inv := by rw [← h]
    _ = _ := by simp [Category.assoc]

/-- The actual original single object and its localized injective cocomplex are isomorphic. -/
def nativeSingleModelIso {X : C} (I : InjectiveResolution X) :
    (DerivedCategory.Plus.singleFunctor C 0).obj X ≅
      DerivedCategory.Plus.Q.obj (nativeCocomplexPlus I) := by
  let j := nativeSingleAugmentation I
  letI : QuasiIso j.hom := nativeSingleAugmentation_quasiIso I
  letI : IsIso (DerivedCategory.Plus.Q.map j) := by
    haveI : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map j)) := by
      change IsIso (DerivedCategory.Q.map j.hom)
      infer_instance
    exact isIso_of_fully_faithful DerivedCategory.Plus.ι _
  exact (nativeSingleLocalizationIso X).symm ≪≫ asIso (DerivedCategory.Plus.Q.map j)

theorem nativeSingleModelIso_hom_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    (DerivedCategory.Plus.singleFunctor C 0).map f ≫ (nativeSingleModelIso J).hom =
      (nativeSingleModelIso I).hom ≫ DerivedCategory.Plus.Q.map (nativeCocomplexPlusMap I J φ) := by
  have hj := congrArg DerivedCategory.Plus.Q.map
    (nativeSingleAugmentation_naturality f I J φ hφ)
  simp only [Functor.map_comp] at hj
  change _ ≫ ((nativeSingleLocalizationIso Y).inv ≫ _) =
    ((nativeSingleLocalizationIso X).inv ≫ _) ≫ _
  rw [← Category.assoc, nativeSingleLocalizationIso_inv_naturality f,
    Category.assoc, hj, Category.assoc]

variable (F : C ⥤ D) [F.Additive]

/-- The native right-derived unit is invertible on the genuinely injective original model. -/
theorem isIso_unit_nativeCocomplex {X : C} (I : InjectiveResolution X) :
    IsIso (F.rightDerivedFunctorPlusUnit.app (nativeCocomplexPlus I)) := by
  haveI (q : ℤ) : Injective ((nativeCocomplexPlus I).obj.X q) := by
    change Injective ((I.cocomplex.extend ComplexShape.embeddingUpNat).X q)
    infer_instance
  simp only [F.rightDerivedFunctorPlusUnit_app]
  infer_instance

/-- Native bounded-below derivation of the original injective model computes ordinary
right derivation, with no acyclic-comparison theorem in its construction. -/
def nativeCocomplexComputation {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (nativeCocomplexPlus I))) ≅
      (F.rightDerived n).obj X := by
  let K := nativeCocomplexPlus I
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app K) := isIso_unit_nativeCocomplex F I
  exact ((DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app K))).symm ≪≫
    CochainComplex.Plus.homologyQIso (F.mapCochainComplexPlus.obj K) (n : ℤ) ≪≫
    mapNonnegativeExtendHomologyIso F I.cocomplex n ≪≫ (I.isoRightDerivedObj F n).symm

/-- The native model computation preserves the actual original resolution lift. -/
theorem nativeCocomplexComputation_hom_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (nativeCocomplexPlusMap I J φ))) ≫
        (nativeCocomplexComputation F J n).hom =
      (nativeCocomplexComputation F I n).hom ≫ (F.rightDerived n).map f := by
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let ψ := nativeCocomplexPlusMap I J φ
  let KI := nativeCocomplexPlus I
  let KJ := nativeCocomplexPlus J
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app KI) := isIso_unit_nativeCocomplex F I
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app KJ) := isIso_unit_nativeCocomplex F J
  let uI := H.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app KI))
  let uJ := H.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app KJ))
  let cI := CochainComplex.Plus.homologyQIso (F.mapCochainComplexPlus.obj KI) (n : ℤ)
  let cJ := CochainComplex.Plus.homologyQIso (F.mapCochainComplexPlus.obj KJ) (n : ℤ)
  let aI := mapNonnegativeExtendHomologyIso F I.cocomplex n
  let aJ := mapNonnegativeExtendHomologyIso F J.cocomplex n
  let rI := (I.isoRightDerivedObj F n).inv
  let rJ := (J.isoRightDerivedObj F n).inv
  have hu := congrArg H.map (F.rightDerivedFunctorPlusUnit.naturality ψ)
  simp only [Functor.map_comp] at hu
  change H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map ψ)) ≫ uJ.hom =
    uI.hom ≫ H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ)) at hu
  have hu' : H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ)) ≫ uJ.inv =
      uI.inv ≫ H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map ψ)) := by
    calc
      _ = uI.inv ≫ (uI.hom ≫
          H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ))) ≫ uJ.inv :=
        by simp [Category.assoc]
      _ = uI.inv ≫
          (H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map ψ)) ≫ uJ.hom) ≫
          uJ.inv := by rw [← hu]
      _ = _ := by simp [Category.assoc]
  have hc := CochainComplex.Plus.homologyQIso_hom_naturality
    (F.mapCochainComplexPlus.map ψ) (n : ℤ)
  have ha := mapNonnegativeExtendHomologyIso_hom_naturality F φ n
  have hr := (InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ hφ F n).symm
  simp only [nativeCocomplexComputation, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  change _ ≫ uJ.inv ≫ cJ.hom ≫ aJ.hom ≫ rJ =
    uI.inv ≫ cI.hom ≫ aI.hom ≫ rI ≫ (F.rightDerived n).map f
  calc
    _ = (uI.inv ≫ H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map ψ))) ≫
        cJ.hom ≫ aJ.hom ≫ rJ := by
      simpa only [Category.assoc] using congrArg (fun v => v ≫ cJ.hom ≫ aJ.hom ≫ rJ) hu'
    _ = uI.inv ≫ (cI.hom ≫ HomologicalComplex.homologyMap
        (F.mapCochainComplexPlus.map ψ).hom (n : ℤ)) ≫ aJ.hom ≫ rJ := by
      simpa only [Category.assoc] using congrArg (fun v => uI.inv ≫ v ≫ aJ.hom ≫ rJ) hc
    _ = (uI.inv ≫ cI.hom) ≫
        (aI.hom ≫ HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n) ≫ rJ := by
      simpa only [Category.assoc] using congrArg (fun v => (uI.inv ≫ cI.hom) ≫ v ≫ rJ) ha
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun v => (uI.inv ≫ cI.hom ≫ aI.hom) ≫ v) hr

/-- The native hyperderived single object computes the ordinary right-derived object. -/
def nativeSingleComputation {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≅
      (F.rightDerived n).obj X :=
  (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
      (F.rightDerivedFunctorPlus.mapIso (nativeSingleModelIso I)) ≪≫
    nativeCocomplexComputation F I n

/-- The actual native single-object computation preserves an original lifted object map. -/
theorem nativeSingleComputation_hom_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) ≫
        (nativeSingleComputation F J n).hom =
      (nativeSingleComputation F I n).hom ≫ (F.rightDerived n).map f := by
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  have h₁ := congrArg (fun v => H.map (F.rightDerivedFunctorPlus.map v))
    (nativeSingleModelIso_hom_naturality f I J φ hφ)
  simp only [Functor.map_comp] at h₁
  have h₂ := nativeCocomplexComputation_hom_naturality F f I J φ hφ n
  change _ ≫ (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso J).hom) ≫
      (nativeCocomplexComputation F J n).hom) =
    (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
      (nativeCocomplexComputation F I n).hom) ≫ _
  calc
    _ = (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
        H.map (F.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (nativeCocomplexPlusMap I J φ)))) ≫
        (nativeCocomplexComputation F J n).hom := by
      simpa only [Category.assoc] using congrArg
        (fun v => v ≫ (nativeCocomplexComputation F J n).hom) h₁
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun v => H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫ v) h₂

end InjectiveResolution

end CategoryTheory
