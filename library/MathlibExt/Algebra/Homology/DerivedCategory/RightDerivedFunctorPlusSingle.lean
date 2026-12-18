/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua

Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Homology/DerivedIndexing/Basic.lean,
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Exactness.lean,
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean,
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import MathlibExt.Algebra.Homology.Embedding.MapExtendHomotopy
public import MathlibExt.Algebra.Homology.Embedding.InjectiveResolutionReaderCharts
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Right-derived functors on single objects

Both the ordinary right-derived functor and the bounded-below derived functor
are computed on the same actual injective resolution. Extension by zero and
its natural homology comparison identify the two degree conventions. The
comparison is natural in the input object.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe v v' u u' w w'

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [EnoughInjectives C]

/-- The descent of a morphism to the chosen injective resolutions, packaged as a morphism of
injective resolutions. -/
private noncomputable def descHom {X Y : C} (f : X ⟶ Y) :
    InjectiveResolution.Hom (injectiveResolution X) (injectiveResolution Y) f where
  hom := InjectiveResolution.desc f _ _
  ι_f_zero_comp_hom_f_zero := by
    simpa only [CochainComplex.single₀_map_f_zero] using
      InjectiveResolution.desc_commutes_zero f (injectiveResolution Y) (injectiveResolution X)

/-- The chosen injective resolution, extended by zero to a complex indexed by `ℤ` and read in
the homotopy category. -/
private noncomputable def resH : C ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  injectiveResolutions C ⋙ embeddingUpNat.extendHomotopyFunctor C

private lemma resH_obj (X : C) : resH.obj X =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      (injectiveResolution X).cochainComplex := rfl

/-- The canonical map from `X` placed in degree `0` to its extended injective resolution. -/
private noncomputable def resUnit : HomotopyCategory.singleFunctor C 0 ⟶ resH where
  app X := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (injectiveResolution X).ι'
  naturality {X Y} f :=
    have h : (injectiveResolution X).ι' ≫ (descHom f).hom' =
        (CochainComplex.singleFunctor C 0).map f ≫ (injectiveResolution Y).ι' :=
      InjectiveResolution.Hom.ι'_comp_hom' (descHom f)
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _).symm.trans
      ((congrArg (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map h.symm).trans
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp _ _))

private lemma resH_obj_mem (X : C) : HomotopyCategory.plus C (resH.obj X) := by
  rw [resH_obj, HomotopyCategory.plus_quotient_obj_iff]
  exact ⟨0, inferInstance⟩

/-- The extended injective resolution, read in the bounded below homotopy category. -/
private noncomputable def resPlus : C ⥤ HomotopyCategory.Plus C :=
  (HomotopyCategory.plus C).lift resH resH_obj_mem

/-- `resPlus` followed by the inclusion of the bounded below complexes is `resH`. -/
private noncomputable def resPlusCompιIso :
    resPlus ⋙ HomotopyCategory.Plus.ι C ≅ (resH : C ⥤ HomotopyCategory C (ComplexShape.up ℤ)) :=
  Iso.refl _

private instance injective_resPlus_obj_X (X : C) (n : ℤ) : Injective ((resPlus.obj X).obj.as.X n) :=
  inferInstanceAs (Injective ((injectiveResolution X).cochainComplex.X n))

section

variable [HasDerivedCategory.{w} C]

private instance isIso_Qh_map_resUnit_app (X : C) :
    IsIso (DerivedCategory.Qh.map (resUnit.app (C := C) X)) :=
  have h : IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (injectiveResolution X).ι')) := by
    rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  h

private instance isIso_whiskerRight_resUnit :
    IsIso (Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh) :=
  have : ∀ X : C,
      IsIso ((Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh).app X) :=
    fun X ↦ isIso_Qh_map_resUnit_app X
  NatIso.isIso_of_isIso_app _

/-- In the bounded below derived category, `X` placed in degree `0` is its extended injective
resolution. -/
private noncomputable def singleIsoResPlusQh :
    DerivedCategory.Plus.singleFunctor C 0 ≅ resPlus ⋙ DerivedCategory.Plus.Qh :=
  Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (DerivedCategory.Plus.singleFunctorιIso C 0 ≪≫
      DerivedCategory.singleFunctorIsoCompQh C 0 ≪≫
      asIso (Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh) ≪≫
      (Functor.isoWhiskerRight (resPlusCompιIso (C := C)) DerivedCategory.Qh).symm ≪≫
      (Functor.isoWhiskerLeft resPlus (DerivedCategory.Plus.QhCompιIsoιCompQh C)).symm)

end

section

variable [HasDerivedCategory.{w'} D]

/-- Homology on the bounded below derived category, computed on the homotopy category. -/
private noncomputable def plusHomologyIso (n : ℤ) :
    DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      HomotopyCategory.Plus.ι D ⋙ HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh D)
      (DerivedCategory.homologyFunctor D n) ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι D)
      (DerivedCategory.homologyFunctorFactorsh D n)

end

variable (F : C ⥤ D) [F.Additive] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

private instance isIso_whiskerLeft_resPlus_unit :
    IsIso (Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith) :=
  have : ∀ X : C,
      IsIso ((Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith).app X) :=
    fun X ↦ inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnith.app (resPlus.obj X)))
  NatIso.isIso_of_isIso_app _

/-- On the extended injective resolutions the unit of the right derived functor is invertible:
`F` computes `RF` there. -/
private noncomputable def resDerivedIso :
    resPlus ⋙ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      resPlus ⋙ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus :=
  asIso (Functor.whiskerLeft resPlus F.rightDerivedFunctorPlusUnith)

/-- `F.mapHomotopyCategoryPlus` is induced by `F.mapHomotopyCategory`. -/
private noncomputable def mapPlusCompιIso :
    F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
      HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) :=
  Iso.refl _

section Steps

variable (n : ℤ)

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₁ :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n) ≅ resPlus ⋙ (DerivedCategory.Plus.Qh ⋙
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n) :=
  Functor.isoWhiskerRight (singleIsoResPlusQh (C := C))
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n)

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₂ :
    resPlus ⋙ (DerivedCategory.Plus.Qh ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n) ≅
      resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D n) :=
  Functor.isoWhiskerRight (resDerivedIso F).symm (DerivedCategory.Plus.homologyFunctor D n)

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₃ :
    resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor D n) ≅
      resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n) :=
  Functor.isoWhiskerLeft (resPlus ⋙ F.mapHomotopyCategoryPlus) (plusHomologyIso (D := D) n)

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₄ :
    resPlus ⋙ (F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n) ≅
      resPlus ⋙ (HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n) :=
  Functor.isoWhiskerLeft resPlus (Functor.isoWhiskerRight (mapPlusCompιIso F)
    (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n))

/-- One step of the chain computing the `ℤ`-indexed right derived functor. -/
private noncomputable def zStep₅ :
    resPlus ⋙ (HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n) ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  Functor.isoWhiskerRight (resPlusCompιIso (C := C))
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n)

end Steps

/-- **The `ℤ`-indexed right derived functor on an injective resolution.** `R ⁿ F` is the
degree-`n` homology of `F` applied to the extended chosen injective resolution. -/
private noncomputable def rightDerivedPlusIsoRes (n : ℤ) :
    (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n) ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  zStep₁ F n ≪≫ zStep₂ F n ≪≫ zStep₃ F n ≪≫ zStep₄ F n ≪≫ zStep₅ F n

section NatSteps

variable (n : ℕ)

/-- One step of the chain computing the `ℕ`-indexed right derived functor. -/
private noncomputable def nStep₁ :
    F.rightDerived n ≅ injectiveResolutions C ⋙ (F.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
      embeddingUpNat.extendHomotopyFunctor D ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)) :=
  Functor.isoWhiskerLeft (injectiveResolutions C)
    (Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℕ))
      (HomotopyCategory.extendHomologyFunctorIso embeddingUpNat n (n : ℤ)
        (rfl : embeddingUpNat.f n = (n : ℤ))).symm)

/-- One step of the chain computing the `ℕ`-indexed right derived functor. -/
private noncomputable def nStep₂ :
    injectiveResolutions C ⋙ (F.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
        embeddingUpNat.extendHomotopyFunctor D ⋙
          HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)) ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ) :=
  Functor.isoWhiskerLeft (injectiveResolutions C)
    (Functor.isoWhiskerRight (F.mapHomotopyCategoryExtendIso embeddingUpNat)
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)))

end NatSteps

/-- **Mathlib's `ℕ`-indexed right derived functor on an injective resolution.** -/
private noncomputable def rightDerivedIsoRes (n : ℕ) :
    F.rightDerived n ≅
      resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ) :=
  nStep₁ F n ≪≫ nStep₂ F n

/-- **The comparison of the two indexings of the right derived functors.** -/
private noncomputable def rightDerivedIso (n : ℕ) : F.rightDerived n ≅ (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D (n : ℤ)) :=
  rightDerivedIsoRes F n ≪≫ (rightDerivedPlusIsoRes F (n : ℤ)).symm


end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The degree-`n` cohomology of the bounded-below right-derived functor on a single object
is the ordinary `n`th right-derived functor, naturally in the object. -/
def rightDerivedFunctorPlusSingleIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D (n : ℤ) ≅
      F.rightDerived n :=
  by exact (RightDerivedFunctorPlusSingle.rightDerivedIso F n).symm

namespace RightDerivedFunctorPlusSingle

private def singleQhIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ≅
      HomotopyCategory.Plus.singleFunctor C n ⋙ DerivedCategory.Plus.Qh :=
  Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (DerivedCategory.singleFunctorIsoCompQh C n)

private def mapHomotopySingleIso (n : ℤ) :
    HomotopyCategory.singleFunctor C n ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ≅
      F ⋙ HomotopyCategory.singleFunctor D n :=
  isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso C n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (HomotopyCategory.singleFunctorPostcompQuotientIso D n).symm

private def mapHomotopyPlusSingleIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ≅
      F ⋙ HomotopyCategory.Plus.singleFunctor D n :=
  Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
    (Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
        F.mapHomotopyCategoryPlusCompι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C n)
        (F.mapHomotopyCategory (ComplexShape.up ℤ)) ≪≫
      mapHomotopySingleIso F n ≪≫
      isoWhiskerLeft F (HomotopyCategory.Plus.singleFunctorCompιIso D n).symm ≪≫
      (Functor.associator _ _ _).symm)

private def mapSingleQhIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ≅ F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapHomotopyPlusSingleIso F n) DerivedCategory.Plus.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (singleQhIso (C := D) n).symm

private def singleHomologyIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor D n ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      𝟭 D :=
  DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) n

private def singleUnitSourceIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D n ≅ F :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapSingleQhIso F n) (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (singleHomologyIso (D := D) n) ≪≫ F.rightUnitor

private def singleUnitTargetIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) ⋙
          DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D n :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight
      ((Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (singleQhIso (C := C) n).symm F.rightDerivedFunctorPlus)
      (DerivedCategory.Plus.homologyFunctor D n) ≪≫ Functor.associator _ _ _

private theorem isIso_app_of_kernelFork {G₁ G₂ : C ⥤ D}
    [G₁.PreservesZeroMorphisms] [G₂.PreservesZeroMorphisms]
    {X Y₀ Y₁ : C} {f : X ⟶ Y₀} {g : Y₀ ⟶ Y₁} (h : f ≫ g = 0)
    [PreservesLimit (Limits.parallelPair g 0) G₁]
    [PreservesLimit (Limits.parallelPair g 0) G₂]
    (η : G₁ ⟶ G₂) (hf : Limits.IsLimit (Limits.KernelFork.ofι f h))
    [IsIso (η.app Y₀)] [IsIso (η.app Y₁)] : IsIso (η.app X) := by
  have k₁ := Limits.KernelFork.mapIsLimit _ hf G₁
  have k₂ := Limits.KernelFork.mapIsLimit _ hf G₂
  have hnat : CategoryTheory.inv (η.app Y₀) ≫ G₁.map g = G₂.map g ≫ CategoryTheory.inv (η.app Y₁) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← η.naturality g, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hz : (G₂.map f ≫ CategoryTheory.inv (η.app Y₀)) ≫ G₁.map g = 0 := by
    rw [Category.assoc, hnat, ← Category.assoc, ← G₂.map_comp, h, G₂.map_zero, Limits.zero_comp]
  have hl : k₁.lift (Limits.KernelFork.ofι _ hz) ≫ G₁.map f = G₂.map f ≫ CategoryTheory.inv (η.app Y₀) :=
    k₁.fac (Limits.KernelFork.ofι _ hz) Limits.WalkingParallelPair.zero
  refine ⟨k₁.lift (Limits.KernelFork.ofι _ hz), ?_, ?_⟩
  · refine Limits.Fork.IsLimit.hom_ext k₁ ?_
    dsimp
    rw [Category.assoc, hl, ← Category.assoc, ← η.naturality f, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · refine Limits.Fork.IsLimit.hom_ext k₂ ?_
    dsimp
    rw [Category.assoc, ← η.naturality f, ← Category.assoc, hl, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

end RightDerivedFunctorPlusSingle

/-- The actual derived unit on a single object, expressed on the coefficient object by
the canonical single-functor and homology identifications. -/
def rightDerivedFunctorPlusSingleUnit (n : ℤ) :
    F ⟶ DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n :=
  by
    exact (RightDerivedFunctorPlusSingle.singleUnitSourceIso F n).inv ≫
      whiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
        (whiskerRight F.rightDerivedFunctorPlusUnith (DerivedCategory.Plus.homologyFunctor D n)) ≫
      (RightDerivedFunctorPlusSingle.singleUnitTargetIso F n).hom

/-- Left exactness makes the actual degree-zero derived-unit map invertible on single objects. -/
theorem isIso_rightDerivedFunctorPlusUnit_single_homology_zero [PreservesFiniteLimits F]
    (A : C) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
      (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A))) := by
  let η := F.rightDerivedFunctorPlusSingleUnit 0
  let G := DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D 0
  let e : G ≅ F := F.rightDerivedFunctorPlusSingleIso 0 ≪≫ F.rightDerivedZeroIsoSelf
  letI : PreservesFiniteLimits G := Limits.preservesFiniteLimits_of_natIso e.symm
  have hinj (I : C) [Injective I] : IsIso (η.app I) := by
    have (n : ℤ) :
        Injective (((HomotopyCategory.Plus.singleFunctor C 0).obj I).obj.as.X n) := by
      change Injective (((CochainComplex.singleFunctor C 0).obj I).X n)
      infer_instance
    have hunit : IsIso (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.singleFunctor C 0).obj I)) := by infer_instance
    dsimp only [η, rightDerivedFunctorPlusSingleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    infer_instance
  let P := injectiveResolution A
  letI : Injective (P.cocomplex.X 0) := P.injective 0
  letI : Injective (P.cocomplex.X 1) := P.injective 1
  letI : IsIso (η.app (P.cocomplex.X 0)) := hinj _
  letI : IsIso (η.app (P.cocomplex.X 1)) := hinj _
  have hη : IsIso (η.app A) :=
    RightDerivedFunctorPlusSingle.isIso_app_of_kernelFork
      P.ι_f_zero_comp_complex_d η P.isLimitKernelFork
  let m := (DerivedCategory.Plus.homologyFunctor D 0).map
    (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A))
  let a := (RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A
  let b := (RightDerivedFunctorPlusSingle.singleUnitTargetIso F 0).hom.app A
  letI : IsIso (a ≫ m ≫ b) := hη
  letI : IsIso (m ≫ b) := IsIso.of_isIso_comp_left a (m ≫ b)
  exact IsIso.of_isIso_comp_right m b

/-- The coefficient-normalized degree-zero derived unit is invertible for a left exact functor. -/
theorem rightDerivedFunctorPlusSingleUnit_zero_isIso [PreservesFiniteLimits F] :
    IsIso (F.rightDerivedFunctorPlusSingleUnit 0) := by
  letI : ∀ A, IsIso ((F.rightDerivedFunctorPlusSingleUnit 0).app A) := by
    intro A
    letI := F.isIso_rightDerivedFunctorPlusUnit_single_homology_zero A
    dsimp only [rightDerivedFunctorPlusSingleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app (F.rightDerivedFunctorPlusSingleUnit 0)

/-- Degree-zero derived sections of a single object, identified by the inverse of the actual
derived unit rather than by a separately chosen object comparison. -/
def rightDerivedFunctorPlusZeroIso [PreservesFiniteLimits F] :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 ≅ F := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  exact (asIso (F.rightDerivedFunctorPlusSingleUnit 0)).symm

/-- The degree-zero identification inverts the actual coefficient-normalized derived unit. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_zeroIso [PreservesFiniteLimits F] :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫ F.rightDerivedFunctorPlusZeroIso.hom = 𝟙 F := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  exact (asIso (F.rightDerivedFunctorPlusSingleUnit 0)).hom_inv_id

/-- The degree-zero singleton comparison with the ordinary right-derived functor, normalized
by the actual derived unit. -/
def rightDerivedFunctorPlusSingleZeroIso [PreservesFiniteLimits F] :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 ≅ F.rightDerived 0 :=
  F.rightDerivedFunctorPlusZeroIso ≪≫ F.rightDerivedZeroIsoSelf.symm

/-- Under the unit-normalized singleton comparison the actual derived unit is the native
map to the ordinary degree-zero right-derived functor. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleZeroIso [PreservesFiniteLimits F] :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫
        F.rightDerivedFunctorPlusSingleZeroIso.hom = F.toRightDerivedZero := by
  simp only [rightDerivedFunctorPlusSingleZeroIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, F.rightDerivedFunctorPlusSingleUnit_comp_zeroIso,
    Category.id_comp, rightDerivedZeroIsoSelf_inv]

end CategoryTheory.Functor

/-!
# The degree-zero derived unit and the injective augmentation

The integer-indexed and natural-number-indexed singleton comparisons
send the actual bounded-derived unit to the same augmentation class.
The comparison is detected by the monomorphism from zeroth homology
to the degree-zero term of the chosen injective resolution.
-/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open HomologicalComplex

variable {D : Type u'} [Category.{v'} D] [Abelian D]

private theorem zeroPrevDifferential (K : CochainComplex D ℤ) [K.IsStrictlyGE 0] :
    K.d (-1) 0 = 0 :=
  (CochainComplex.isZero_of_isStrictlyGE K 0 (-1) (by decide)).eq_of_src _ _

private instance zero_pOpcycles_isIso (K : CochainComplex D ℤ) [K.IsStrictlyGE 0] :
    IsIso (K.pOpcycles 0) :=
  K.isIso_pOpcycles (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by rfl)) (zeroPrevDifferential K)

/-- The inclusion of zeroth cohomology in the degree-zero term of a
complex with zero negative terms. -/
private noncomputable def zeroReadoutInt (K : CochainComplex D ℤ) [K.IsStrictlyGE 0] :
    K.homology 0 ⟶ K.X 0 :=
  K.homologyι 0 ≫ (K.pOpcyclesIso (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by rfl)) (zeroPrevDifferential K)).inv

private instance zeroReadoutInt_mono (K : CochainComplex D ℤ) [K.IsStrictlyGE 0] :
    Mono (zeroReadoutInt K) := by
  dsimp only [zeroReadoutInt]
  infer_instance

@[reassoc]
private theorem zeroReadoutInt_π (K : CochainComplex D ℤ) [K.IsStrictlyGE 0] :
    K.homologyπ 0 ≫ zeroReadoutInt K = K.iCycles 0 := by
  simp only [zeroReadoutInt, Category.assoc, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.pOpcyclesIso_hom_inv_id, Category.comp_id]

@[reassoc]
private theorem zeroReadoutInt_naturality
    {K L : CochainComplex D ℤ} [K.IsStrictlyGE 0] [L.IsStrictlyGE 0] (f : K ⟶ L) :
    homologyMap f 0 ≫ zeroReadoutInt L = zeroReadoutInt K ≫ f.f 0 := by
  apply (cancel_epi (K.homologyπ 0)).1
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    zeroReadoutInt_π, zeroReadoutInt_π_assoc, HomologicalComplex.cyclesMap_i]

private noncomputable def zeroReadoutNat (K : CochainComplex D ℕ) :
    K.homology 0 ⟶ K.X 0 :=
  K.isoHomologyπ₀.inv ≫ K.iCycles 0

@[reassoc]
private theorem zeroReadoutNat_π (K : CochainComplex D ℕ) :
    K.homologyπ 0 ≫ zeroReadoutNat K = K.iCycles 0 := by
  simp only [zeroReadoutNat, Category.assoc, CochainComplex.isoHomologyπ₀,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc]

/-- Extension by zero preserves the actual degree-zero cohomology inclusion. -/
@[reassoc]
private theorem extendHomology_zeroReadout (K : CochainComplex D ℕ) :
    (K.extendHomologyIso embeddingUpNat (rfl : embeddingUpNat.f 0 = (0 : ℤ))).inv ≫
        zeroReadoutInt (K.extend embeddingUpNat) ≫
        (K.extendXIso embeddingUpNat (rfl : embeddingUpNat.f 0 = (0 : ℤ))).hom =
      zeroReadoutNat K := by
  apply (cancel_epi (K.homologyπ 0)).1
  rw [← Category.assoc, HomologicalComplex.homologyπ_extendHomologyIso_inv]
  change (K.extendCyclesIso embeddingUpNat (rfl : embeddingUpNat.f 0 = (0 : ℤ))).inv ≫
      (K.extend embeddingUpNat).homologyπ 0 ≫ zeroReadoutInt (K.extend embeddingUpNat) ≫
      (K.extendXIso embeddingUpNat (rfl : embeddingUpNat.f 0 = (0 : ℤ))).hom = K.iCycles 0
  rw [zeroReadoutInt_π_assoc]
  simp only [Category.assoc, HomologicalComplex.extendCyclesIso_inv_iCycles_assoc,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc]
private theorem singleHomology_zeroReadout (A : D) :
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A).inv ≫
        zeroReadoutInt ((CochainComplex.singleFunctor D 0).obj A) =
      (singleObjXSelf (ComplexShape.up ℤ) 0 A).inv := by
  rw [zeroReadoutInt, ← Category.assoc, singleObjHomologySelfIso_inv_homologyι]
  apply (cancel_mono (((CochainComplex.singleFunctor D 0).obj A).pOpcycles 0)).1
  simp only [Category.assoc, HomologicalComplex.pOpcyclesIso_inv_hom_id,
    Category.comp_id, singleObjOpcyclesSelfIso_hom]

/-- The homotopy extension comparison has the native cochain comparison as
its component, with the actual homology factorization isomorphisms retained. -/
@[reassoc]
private theorem extendHomotopyHomology_inv_factor (K : CochainComplex D ℕ) :
    (HomotopyCategory.extendHomologyFunctorIso embeddingUpNat 0 (0 : ℤ) rfl).inv.app
        ((HomotopyCategory.quotient D (ComplexShape.up ℕ)).obj K) ≫
        (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.app
          (K.extend embeddingUpNat) =
      (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) 0).hom.app K ≫
        (K.extendHomologyIso embeddingUpNat rfl).inv := by
  exact HomotopyCategory.extendHomologyFunctorIso_inv_factor K 0

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The actual injective augmentation, read in the bounded-below homotopy category. -/
private noncomputable def resUnitPlus :
    HomotopyCategory.Plus.singleFunctor C 0 ⟶ resPlus where
  app A := ObjectProperty.homMk ((resUnit (C := C)).app A)
  naturality {A B} f := by
    ext : 1
    exact (resUnit (C := C)).naturality f

omit [EnoughInjectives C] in
private theorem derivedSingleQh_hom (A : C) :
    (DerivedCategory.singleFunctorIsoCompQh.{w, v, u} C 0).hom.app A =
      (DerivedCategory.quotientCompQhIso.{w, v, u} C).inv.app
        ((CochainComplex.singleFunctor C 0).obj A) := by
  exact DerivedCategory.singleFunctorIsoCompQh_hom_quotient_factor 0 A

/-- The comparison with the chosen resolution retains the literal augmentation map. -/
private theorem singleIsoResPlusQh_hom_augmentation (A : C) :
    (singleIsoResPlusQh (C := C)).hom.app A =
      (singleQhIso (C := C) 0).hom.app A ≫
        DerivedCategory.Plus.Qh.map ((resUnitPlus (C := C)).app A) := by
  apply (DerivedCategory.Plus.ι (C := C)).map_injective
  simp only [singleIsoResPlusQh, singleQhIso,
    Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage,
    Functor.map_comp, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    DerivedCategory.Plus.singleFunctorιIso, DerivedCategory.Plus.QhCompιIsoιCompQh,
    resPlusCompιIso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  simpa only [Iso.trans_hom, Iso.symm_hom, asIso_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.refl_hom,
    Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id,
    DerivedCategory.Plus.QhCompιIsoιCompQh, resUnitPlus, resUnit,
    Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]

private theorem mapHomotopySingle_hom (A : C) :
    (mapHomotopySingleIso F 0).hom.app A =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app A) := by
  simp only [mapHomotopySingleIso, HomotopyCategory.singleFunctorPostcompQuotientIso,
    HomotopyCategory.singleFunctorsPostcompQuotientIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.mapHomotopyCategoryFactors_hom_app,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]

private theorem mapHomotopySingle_inv (A : C) :
    (mapHomotopySingleIso F 0).inv.app A =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A) := by
  let q := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let e := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app A
  have h : (mapHomotopySingleIso F 0).app A = q.mapIso e := by
    apply Iso.ext
    exact mapHomotopySingle_hom F A
  simpa only [Functor.mapIso_inv] using congrArg Iso.inv h

private theorem mapHomotopy_quotient_map
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (F.mapHomotopyCategory (ComplexShape.up ℤ)).map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  simpa only [Functor.comp_map, F.mapHomotopyCategoryFactors_hom_app,
    Category.comp_id, Category.id_comp] using
    (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.naturality f

private theorem mapHomotopyPlusSingle_inv_map (A : C) :
    (HomotopyCategory.Plus.ι D).map ((mapHomotopyPlusSingleIso F 0).inv.app A) =
      (mapHomotopySingleIso F 0).inv.app A := by
  simp only [mapHomotopyPlusSingleIso, Functor.fullyFaithfulCancelRight_inv_app,
    Functor.map_preimage, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    HomotopyCategory.Plus.singleFunctorCompιIso, Functor.mapHomotopyCategoryPlusCompι,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.comp_id, Category.id_comp]

/-- The actual coefficient source chart is the native single-complex
homology normalization followed by the inverse termwise coefficient comparison. -/
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem singleUnitSource_cochain_factor (A : C) :
    (singleUnitSourceIso F 0).inv.app A ≫
        (plusHomologyIso (D := D) 0).hom.app
          (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) ≫
        (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor C 0).obj A)) =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj A)).inv ≫
        homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A) 0 := by
  have hsingle :=
    derivedSingleQh_hom (C := D) (F.obj A)
  have hmap := mapHomotopyPlusSingle_inv_map F A
  have hcochain := mapHomotopySingle_inv F A
  simp only [singleUnitSourceIso, mapSingleQhIso, singleHomologyIso,
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso, singleQhIso,
    Functor.fullyFaithfulCancelRight_hom_app, Functor.fullyFaithfulCancelRight_inv_app,
    Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.rightUnitor_inv_app, Category.id_comp, Category.comp_id]
  rw [Category.assoc, (plusHomologyIso (D := D) 0).hom.naturality]
  simp only [DerivedCategory.Plus.homologyFunctor, Functor.comp_map,
    Functor.map_preimage, plusHomologyIso, DerivedCategory.Plus.QhCompιIsoιCompQh,
    Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.comp_app,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.comp_id]
  rw [hsingle, DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj]
  simp only [DerivedCategory.singleFunctorCompHomologyFunctorIso,
    SingleFunctors.evaluation_map, DerivedCategory.singleFunctorsPostcompQIso,
    Functor.mapIso_inv, Iso.refl_inv, NatTrans.id_app,
    Iso.trans_inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app,
    Functor.associator_inv_app, Functor.map_id, Category.id_comp, Category.comp_id,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, Iso.hom_inv_id_app, Functor.map_id,
    Category.id_comp, Category.comp_id]
  rw [hmap, hcochain]
  have hnat := (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A)
  rw [Category.assoc, hnat, Iso.inv_hom_id_app_assoc]

/-- The unit on the single complex followed by the first two resolution
steps is the actual derived image of the coefficient augmentation. -/
@[reassoc]
private theorem singleUnit_zStep_one_two (A : C) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (zStep₁ F 0).hom.app A ≫ (zStep₂ F 0).hom.app A =
      (singleUnitSourceIso F 0).inv.app A ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map
          (DerivedCategory.Plus.Qh.map
            (F.mapHomotopyCategoryPlus.map ((resUnitPlus (C := C)).app A))) := by
  let R := DerivedCategory.Plus.homologyFunctor D 0
  let α := F.rightDerivedFunctorPlusUnith
  let u := (resUnitPlus (C := C)).app A
  have htarget : (singleUnitTargetIso F 0).hom.app A ≫ (zStep₁ F 0).hom.app A =
      R.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map u)) := by
    simp only [singleUnitTargetIso, zStep₁, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Functor.comp_map,
      NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id,
      Category.assoc]
    change R.map (F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) 0).inv.app A)) ≫
      R.map (F.rightDerivedFunctorPlus.map ((singleIsoResPlusQh (C := C)).hom.app A)) = _
    rw [← R.map_comp, ← F.rightDerivedFunctorPlus.map_comp,
      singleIsoResPlusQh_hom_augmentation]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hstep : (zStep₂ F 0).hom.app A ≫ R.map (α.app (resPlus.obj A)) = 𝟙 _ := by
    simp only [zStep₂, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Iso.symm_hom]
    change R.map ((resDerivedIso F).inv.app A) ≫
      R.map ((resDerivedIso F).hom.app A) = 𝟙 _
    rw [← R.map_comp]
    simpa only [Functor.map_id] using congrArg R.map ((resDerivedIso F).inv_hom_id_app A)
  apply (cancel_mono (R.map (α.app (resPlus.obj A)))).1
  rw [Category.assoc, Category.assoc, hstep, Category.comp_id]
  simp only [rightDerivedFunctorPlusSingleUnit, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Category.assoc]
  rw [htarget, ← R.map_comp, ← R.map_comp]
  exact congrArg (fun f => (singleUnitSourceIso F 0).inv.app A ≫ R.map f)
    (α.naturality u).symm

/-- The complete integer-indexed resolution comparison sends the single
unit to the actual coefficient augmentation class. -/
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem singleUnit_plus_resolution_factor (A : C) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (rightDerivedPlusIsoRes F 0).hom.app A =
      (singleUnitSourceIso F 0).inv.app A ≫
        (plusHomologyIso (D := D) 0).hom.app
          (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) ≫
        (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0).map
          ((F.mapHomotopyCategory (ComplexShape.up ℤ)).map ((resUnit (C := C)).app A)) := by
  rw [rightDerivedPlusIsoRes]
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rw [singleUnit_zStep_one_two_assoc F A]
  simp only [zStep₃, zStep₄, zStep₅, mapPlusCompιIso, resPlusCompιIso,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.refl_hom, NatTrans.id_app, Functor.map_id, Category.id_comp, Category.comp_id]
  simpa only [resUnitPlus, Functor.comp_map, Category.assoc] using! congrArg
    (fun f => (singleUnitSourceIso F 0).inv.app A ≫ f)
    ((plusHomologyIso (D := D) 0).hom.naturality
      (F.mapHomotopyCategoryPlus.map ((resUnitPlus (C := C)).app A)))

private noncomputable def resZeroReadout (A : C) :
    (resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0).obj A ⟶
        F.obj ((injectiveResolution A).cocomplex.X 0) :=
  (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (injectiveResolution A).cochainComplex) ≫
    zeroReadoutInt
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (injectiveResolution A).cochainComplex) ≫
    F.map ((injectiveResolution A).cochainComplexXIso 0 0 rfl).hom

private instance resZeroReadout_mono (A : C) : Mono (resZeroReadout F A) := by
  let P := injectiveResolution A
  let Z := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex
  letI : Z.IsStrictlyGE 0 := by
    change ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (P.cocomplex.extend embeddingUpNat)).IsStrictlyGE 0
    infer_instance
  letI : Mono (zeroReadoutInt Z) := zeroReadoutInt_mono Z
  change Mono ((HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.app Z ≫
    zeroReadoutInt Z ≫ F.map (P.cochainComplexXIso 0 0 rfl).hom)
  infer_instance

/-- The integer comparison reads the literal degree-zero injective augmentation. -/
set_option backward.isDefEq.respectTransparency false in
private theorem singleUnit_plus_resolution_readout (A : C) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (rightDerivedPlusIsoRes F 0).hom.app A ≫ resZeroReadout F A =
      F.map ((injectiveResolution A).ι.f 0) := by
  let P := injectiveResolution A
  rw [singleUnit_plus_resolution_factor_assoc F A]
  dsimp only [resZeroReadout, resUnit]
  rw [mapHomotopy_quotient_map F (injectiveResolution A).ι']
  rw [(HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.naturality_assoc]
  rw [singleUnitSource_cochain_factor_assoc F A]
  rw [zeroReadoutInt_naturality_assoc, zeroReadoutInt_naturality_assoc]
  rw [singleHomology_zeroReadout_assoc (F.obj A)]
  simp only [Functor.mapHomologicalComplex_map_f]
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self, P.ι'_f_zero]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← F.map_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem mapExtend_hom_zeroReadout (A : C) :
    let P := injectiveResolution A
    let N := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
    let Z := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex
    homologyMap ((F.mapHomologicalComplexExtendIso embeddingUpNat).hom.app P.cocomplex) 0 ≫
        zeroReadoutInt Z ≫ F.map (P.cochainComplexXIso 0 0 rfl).hom =
      zeroReadoutInt (N.extend embeddingUpNat) ≫ (N.extendXIso embeddingUpNat rfl).hom := by
  dsimp only
  rw [zeroReadoutInt_naturality_assoc]
  rw [Category.assoc, F.mapHomologicalComplexExtendIso_hom_app_f
    embeddingUpNat (injectiveResolution A).cocomplex 0 0 rfl]

/-- The natural-number resolution comparison preserves the same
cohomology-to-term readout, including the actual extension comparison. -/
set_option backward.isDefEq.respectTransparency false in
private theorem natural_resolution_zero_readout (A : C) :
    (rightDerivedIsoRes F 0).hom.app A ≫ resZeroReadout F A =
      (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) 0).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution A).cocomplex) ≫
        zeroReadoutNat
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution A).cocomplex) := by
  let P := injectiveResolution A
  let N := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  let Z := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex
  dsimp only [rightDerivedIsoRes, nStep₁, nStep₂, resZeroReadout]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [F.mapHomotopyCategoryExtendIso_hom_app embeddingUpNat P.cocomplex]
  rw [(HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.naturality_assoc]
  rw [extendHomotopyHomology_inv_factor_assoc]
  rw [mapExtend_hom_zeroReadout F A]
  rw [extendHomology_zeroReadout]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinary_unit_resolution_readout (A : C) :
    F.toRightDerivedZero.app A ≫ (rightDerivedIsoRes F 0).hom.app A ≫ resZeroReadout F A =
      F.map ((injectiveResolution A).ι.f 0) := by
  rw [Category.assoc, natural_resolution_zero_readout F A]
  simp only [Functor.toRightDerivedZero, zeroReadoutNat, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id]
  exact (injectiveResolution A).toRightDerivedZero'_comp_iCycles F

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

namespace CategoryTheory.Functor

open HomologicalComplex

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The bare degree-zero singleton comparison sends the actual bounded
right-derived unit to the native ordinary right-derived augmentation map. -/
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫
      (F.rightDerivedFunctorPlusSingleIso 0).hom = F.toRightDerivedZero := by
  ext A
  apply (cancel_mono ((RightDerivedFunctorPlusSingle.rightDerivedIsoRes F 0).hom.app A ≫
    RightDerivedFunctorPlusSingle.resZeroReadout F A)).1
  dsimp only [rightDerivedFunctorPlusSingleIso, RightDerivedFunctorPlusSingle.rightDerivedIso]
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  exact (RightDerivedFunctorPlusSingle.singleUnit_plus_resolution_readout F A).trans
    (RightDerivedFunctorPlusSingle.ordinary_unit_resolution_readout F A).symm

/-- The canonical coefficient source chart for the actual degree-zero
derived unit on a single object. -/
abbrev rightDerivedFunctorPlusSingleUnitZeroSourceIso :
    HomotopyCategory.Plus.singleFunctor C 0 ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D 0 ≅ F :=
  by exact RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0

/-- The canonical derived-single target chart for the actual degree-zero
derived unit on a single object. -/
abbrev rightDerivedFunctorPlusSingleUnitZeroTargetIso :
    HomotopyCategory.Plus.singleFunctor C 0 ⋙
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) ⋙
          DerivedCategory.Plus.homologyFunctor D 0 ≅
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 :=
  by exact RightDerivedFunctorPlusSingle.singleUnitTargetIso F 0

/-- The cohomology map of the literal bounded-derived unit on the single
object, with its canonical coefficient charts, is the ordinary augmentation map. -/
theorem rightDerivedFunctorPlusUnith_single_zero_comp_singleIso (A : C) :
    (F.rightDerivedFunctorPlusSingleUnitZeroSourceIso).inv.app A ≫
      (DerivedCategory.Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) ≫
      (F.rightDerivedFunctorPlusSingleUnitZeroTargetIso).hom.app A ≫
      (F.rightDerivedFunctorPlusSingleIso 0).hom.app A =
      F.toRightDerivedZero.app A := by
  have h := congrArg (fun τ => τ.app A) F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero
  simpa only [rightDerivedFunctorPlusSingleUnit, rightDerivedFunctorPlusSingleUnitZeroSourceIso,
    rightDerivedFunctorPlusSingleUnitZeroTargetIso, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Category.assoc] using h

/-- The component equation for the actual augmentation of an arbitrary
supplied injective resolution, after the bare singleton comparison. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_resolution
    (A : C) (P : InjectiveResolution A) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app A ≫
        (P.isoRightDerivedObj F 0).hom =
      P.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex)).hom := by
  have h := congrArg (fun τ => τ.app A)
    (F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero)
  simp only [NatTrans.comp_app] at h
  rw [← Category.assoc, h, P.toRightDerivedZero_eq F]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The literal single-unit and bare-comparison composite is natural
in the original coefficient morphism. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_naturality
    {A B : C} (f : A ⟶ B) :
    F.map f ≫ (F.rightDerivedFunctorPlusSingleUnit 0).app B ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app B =
      (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app A ≫ (F.rightDerived 0).map f := by
  have hA := congrArg (fun τ => τ.app A) (F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero)
  have hB := congrArg (fun τ => τ.app B) (F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero)
  simp only [NatTrans.comp_app] at hA hB
  calc
    _ = F.map f ≫ F.toRightDerivedZero.app B := by rw [hB]
    _ = F.toRightDerivedZero.app A ≫ (F.rightDerived 0).map f :=
      F.toRightDerivedZero.naturality f
    _ = _ := by rw [← hA, Category.assoc]

/-- The supplied-resolution comparison preserves the original descended
morphism, including the degree-zero augmentation square. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_resolution_naturality
    {A B : C} (f : A ⟶ B) (P : InjectiveResolution A) (Q : InjectiveResolution B)
    (φ : InjectiveResolution.Hom P Q f) :
    F.map f ≫ (F.rightDerivedFunctorPlusSingleUnit 0).app B ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app B ≫ (Q.isoRightDerivedObj F 0).hom =
      (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app A ≫ (P.isoRightDerivedObj F 0).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0 := by
  have hA := congrArg (fun τ => τ.app A) F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero
  have hB := congrArg (fun τ => τ.app B) F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero
  simp only [NatTrans.comp_app] at hA hB
  have hP : (F.rightDerived 0).map f ≫ (Q.isoRightDerivedObj F 0).hom =
      (P.isoRightDerivedObj F 0).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0 :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality f P Q φ.hom
      (by simpa only [CochainComplex.single₀_map_f_zero] using φ.ι_f_zero_comp_hom_f_zero) F 0
  calc
    _ = F.map f ≫ F.toRightDerivedZero.app B ≫ (Q.isoRightDerivedObj F 0).hom := by
      simp only [Category.assoc, hB]
    _ = F.toRightDerivedZero.app A ≫ (F.rightDerived 0).map f ≫
        (Q.isoRightDerivedObj F 0).hom := by
      rw [← Category.assoc, ← F.toRightDerivedZero.naturality f, Category.assoc]
    _ = F.toRightDerivedZero.app A ≫ (P.isoRightDerivedObj F 0).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0 := by rw [hP]
    _ = _ := by simp only [Category.assoc, hA]

section LeftExact

variable [PreservesFiniteLimits F]

/-- The bare degree-zero singleton comparison is the actual-unit
normalized ordinary degree-zero comparison. -/
theorem rightDerivedFunctorPlusSingleIso_zero_eq_singleZeroIso :
    F.rightDerivedFunctorPlusSingleIso 0 = F.rightDerivedFunctorPlusSingleZeroIso := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  apply Iso.ext
  apply (cancel_epi (F.rightDerivedFunctorPlusSingleUnit 0)).1
  rw [F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero,
    F.rightDerivedFunctorPlusSingleUnit_comp_singleZeroIso]

/-- The bare singleton comparison followed by native degree-zero
right derivation inverts the actual bounded right-derived unit. -/
theorem rightDerivedFunctorPlusSingleIso_zero_trans_rightDerivedZeroIsoSelf :
    F.rightDerivedFunctorPlusSingleIso 0 ≪≫ F.rightDerivedZeroIsoSelf =
      F.rightDerivedFunctorPlusZeroIso := by
  rw [F.rightDerivedFunctorPlusSingleIso_zero_eq_singleZeroIso,
    rightDerivedFunctorPlusSingleZeroIso]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- The actual bounded-derived unit, the bare comparison and native
degree-zero comparison have the identity as their literal composite. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_comp_self :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫ (F.rightDerivedFunctorPlusSingleIso 0).hom ≫
      F.rightDerivedZeroIsoSelf.hom = 𝟙 F := by
  rw [← Category.assoc, F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero]
  exact F.rightDerivedZeroIsoSelf_inv_hom_id

end LeftExact

end CategoryTheory.Functor
