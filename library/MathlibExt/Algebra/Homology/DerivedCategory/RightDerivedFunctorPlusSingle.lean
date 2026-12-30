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
    exact Eq.trans (InjectiveResolution.desc_commutes_zero f (injectiveResolution Y)
      (injectiveResolution X))
      (congrArg (fun k : X ⟶ Y => k ≫ (injectiveResolution Y).ι.f 0)
        (CochainComplex.single₀_map_f_zero f).symm)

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
@[no_expose] protected noncomputable def rightDerivedIso (n : ℕ) :
    F.rightDerived n ≅ (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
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
  (RightDerivedFunctorPlusSingle.rightDerivedIso F n).symm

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

@[no_expose] protected def singleUnitSourceIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D n ≅ F :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapSingleQhIso F n) (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (singleHomologyIso (D := D) n) ≪≫ F.rightUnitor

@[no_expose] protected def singleUnitTargetIso (n : ℤ) :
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
  have hnat : CategoryTheory.inv (η.app Y₀) ≫ G₁.map g =
      G₂.map g ≫ CategoryTheory.inv (η.app Y₁) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← η.naturality g, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hz : (G₂.map f ≫ CategoryTheory.inv (η.app Y₀)) ≫ G₁.map g = 0 := by
    rw [Category.assoc, hnat, ← Category.assoc, ← G₂.map_comp, h, G₂.map_zero, Limits.zero_comp]
  have hl : k₁.lift (Limits.KernelFork.ofι _ hz) ≫ G₁.map f =
      G₂.map f ≫ CategoryTheory.inv (η.app Y₀) :=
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
  (RightDerivedFunctorPlusSingle.singleUnitSourceIso F n).inv ≫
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
  let _ : IsIso (a ≫ m ≫ b) := by
    change IsIso (η.app A)
    exact hη
  let _ : IsIso (m ≫ b) := IsIso.of_isIso_comp_left a (m ≫ b)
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
  let h : embeddingUpNat.f (0 : ℕ) = (0 : ℤ) := rfl
  let L := K.extend embeddingUpNat
  let e := K.extendHomologyIso embeddingUpNat h
  let c := K.extendCyclesIso embeddingUpNat h
  let x := K.extendXIso embeddingUpNat h
  let z := zeroReadoutInt L
  let p := K.homologyπ 0
  let q := L.homologyπ 0
  have hπ : p ≫ e.inv = c.inv ≫ q :=
    HomologicalComplex.homologyπ_extendHomologyIso_inv K embeddingUpNat h
  have hz : q ≫ z = L.iCycles 0 := zeroReadoutInt_π L
  have hc : c.inv ≫ L.iCycles 0 = K.iCycles 0 ≫ x.inv :=
    HomologicalComplex.extendCyclesIso_inv_iCycles K embeddingUpNat h
  have hNat : p ≫ zeroReadoutNat K = K.iCycles 0 := zeroReadoutNat_π K
  have hL : q ≫ z ≫ x.hom = L.iCycles 0 ≫ x.hom :=
    Eq.trans (Category.assoc q z x.hom).symm
      (congrArg (fun k : L.cycles 0 ⟶ L.X 0 => k ≫ x.hom) hz)
  have hCycle : c.inv ≫ L.iCycles 0 ≫ x.hom = K.iCycles 0 :=
    Eq.trans (Category.assoc c.inv (L.iCycles 0) x.hom).symm
      (Eq.trans (congrArg (fun k : K.cycles 0 ⟶ L.X 0 => k ≫ x.hom) hc)
        (Eq.trans (Category.assoc (K.iCycles 0) x.inv x.hom)
          (Eq.trans (congrArg (fun k : K.X 0 ⟶ K.X 0 => K.iCycles 0 ≫ k)
            x.inv_hom_id) (Category.comp_id (K.iCycles 0)))))
  change e.inv ≫ z ≫ x.hom = zeroReadoutNat K
  apply (cancel_epi p).1
  exact Eq.trans (Category.assoc p e.inv (z ≫ x.hom)).symm
    (Eq.trans (congrArg (fun k : K.cycles 0 ⟶ L.homology 0 => k ≫ z ≫ x.hom) hπ)
      (Eq.trans (Category.assoc c.inv q (z ≫ x.hom))
        (Eq.trans (congrArg (fun k : L.cycles 0 ⟶ K.X 0 => c.inv ≫ k) hL)
          (Eq.trans hCycle hNat.symm))))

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
  let L := K.extend embeddingUpNat
  let Qz := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let Hz := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
  let U := Hz.obj (Qz.obj L)
  let a := (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) 0).app K
  let b : U ≅ L.homology 0 :=
    (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).app L
  let e := K.extendHomologyIso embeddingUpNat (rfl : embeddingUpNat.f 0 = (0 : ℤ))
  change (((((a.hom ≫ e.inv) ≫ b.inv) ≫ 𝟙 U) ≫ Hz.map (𝟙 (Qz.obj L))) ≫ 𝟙 U) ≫
    b.hom = a.hom ≫ e.inv
  let Hn := HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) 0
  let Qn := HomotopyCategory.quotient D (ComplexShape.up ℕ)
  let V := Hn.obj (Qn.obj K)
  let f : V ⟶ U := (a.hom ≫ e.inv) ≫ b.inv
  let i : U ⟶ U := Hz.map (𝟙 (Qz.obj L))
  have hId : i = 𝟙 U := Hz.map_id (Qz.obj L)
  have hUnits : ((f ≫ 𝟙 U) ≫ i) ≫ 𝟙 U = f :=
    Eq.trans (Category.comp_id ((f ≫ 𝟙 U) ≫ i))
      (Eq.trans (congrArg (fun k : U ⟶ U => (f ≫ 𝟙 U) ≫ k) hId)
        (Eq.trans (Category.comp_id (f ≫ 𝟙 U)) (Category.comp_id f)))
  exact Eq.trans (congrArg (fun k : V ⟶ U => k ≫ b.hom) hUnits)
    (Eq.trans (Category.assoc (a.hom ≫ e.inv) b.inv b.hom)
      (Eq.trans (congrArg (fun k : L.homology 0 ⟶ L.homology 0 => (a.hom ≫ e.inv) ≫ k)
        b.inv_hom_id) (Category.comp_id (a.hom ≫ e.inv))))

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
    (DerivedCategory.singleFunctorIsoCompQh C 0).hom.app A =
      (DerivedCategory.quotientCompQhIso C).inv.app
        ((CochainComplex.singleFunctor C 0).obj A) := by
  let K := (CochainComplex.singleFunctor C 0).obj A
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let Y := DerivedCategory.Qh.obj (Q.obj K)
  let f : DerivedCategory.Q.obj K ⟶ Y := (DerivedCategory.quotientCompQhIso C).inv.app K
  change f ≫ 𝟙 Y = f
  exact Category.comp_id f

omit [EnoughInjectives C] in
private theorem singleQhIso_hom_map (n : ℤ) (A : C) :
    (DerivedCategory.Plus.ι (C := C)).map ((singleQhIso (C := C) n).hom.app A) =
      (DerivedCategory.singleFunctorIsoCompQh C n).hom.app A := by
  let I := DerivedCategory.Plus.ι (C := C)
  let X := (DerivedCategory.Plus.singleFunctor C n).obj A
  let Y := (HomotopyCategory.Plus.singleFunctor C n ⋙ DerivedCategory.Plus.Qh).obj A
  let p : I.obj X ⟶ I.obj Y := (DerivedCategory.singleFunctorIsoCompQh C n).hom.app A
  change I.map (I.preimage (X := X) (Y := Y) p) = p
  exact I.map_preimage (X := X) (Y := Y) p

/-- The comparison with the chosen resolution retains the literal augmentation map. -/
private theorem singleIsoResPlusQh_hom_augmentation (A : C) :
    (singleIsoResPlusQh (C := C)).hom.app A =
      (singleQhIso (C := C) 0).hom.app A ≫
        DerivedCategory.Plus.Qh.map ((resUnitPlus (C := C)).app A) := by
  let I := DerivedCategory.Plus.ι (C := C)
  let Q := DerivedCategory.Plus.Qh (C := C)
  let X := (DerivedCategory.Plus.singleFunctor C 0).obj A
  let S := (HomotopyCategory.Plus.singleFunctor C 0).obj A
  let T := (resPlus (C := C)).obj A
  let Y := Q.obj S
  let Z := Q.obj T
  let u : S ⟶ T := (resUnitPlus (C := C)).app A
  let p : I.obj X ⟶ I.obj Y := (DerivedCategory.singleFunctorIsoCompQh C 0).hom.app A
  let q : I.obj Y ⟶ I.obj Z := DerivedCategory.Qh.map ((resUnit (C := C)).app A)
  let i : I.obj Z ⟶ I.obj Z := DerivedCategory.Qh.map (𝟙 ((resH (C := C)).obj A))
  let r : I.obj X ⟶ I.obj Z := 𝟙 (I.obj X) ≫ p ≫ q ≫ i ≫ 𝟙 (I.obj Z)
  let a : X ⟶ Y := (singleQhIso (C := C) 0).hom.app A
  have ha : I.map a = p := singleQhIso_hom_map 0 A
  have hu : I.map (Q.map u) = q := rfl
  have hId : i = 𝟙 (I.obj Z) := DerivedCategory.Qh.map_id ((resH (C := C)).obj A)
  have hr : r = p ≫ q := by
    dsimp only [r]
    rw [hId]
    simp only [Category.id_comp, Category.comp_id]
  have hRight : I.map (a ≫ Q.map u) = p ≫ q :=
    Eq.trans (I.map_comp a (Q.map u))
      (Eq.trans (congrArg (fun k : I.obj X ⟶ I.obj Y => k ≫ I.map (Q.map u)) ha)
        (congrArg (fun k : I.obj Y ⟶ I.obj Z => p ≫ k) hu))
  apply I.map_injective
  change I.map (I.preimage (X := X) (Y := Z) r) = I.map (a ≫ Q.map u)
  exact Eq.trans (I.map_preimage (X := X) (Y := Z) r) (Eq.trans hr hRight.symm)

private theorem mapHomotopySingle_hom (A : C) :
    (mapHomotopySingleIso F 0).hom.app A =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app A) := by
  let S := (HomotopyCategory.singleFunctor C 0).obj A
  let T := (HomotopyCategory.singleFunctor D 0).obj (F.obj A)
  let K := (CochainComplex.singleFunctor C 0).obj A
  let Q := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let X := G.obj S
  let p : X ⟶ X := (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K
  let q : X ⟶ T := Q.map ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app A)
  change G.map (𝟙 S) ≫ 𝟙 X ≫ p ≫ 𝟙 X ≫ q ≫ 𝟙 T ≫ 𝟙 T = q
  have hp : p = 𝟙 X := F.mapHomotopyCategoryFactors_hom_app K
  have hi : G.map (𝟙 S) = 𝟙 X := G.map_id S
  rw [hi, hp]
  simp only [Category.id_comp, Category.comp_id] <;>
    exact Eq.trans (Category.id_comp (𝟙 X ≫ q)) (Category.id_comp q)

private theorem mapHomotopySingle_inv (A : C) :
    (mapHomotopySingleIso F 0).inv.app A =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A) := by
  let S := (F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
    ((HomotopyCategory.singleFunctor C 0).obj A)
  let T := (HomotopyCategory.singleFunctor D 0).obj (F.obj A)
  let Q := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let e : S ≅ T := (mapHomotopySingleIso F 0).app A
  let d : S ≅ T := Q.mapIso ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app A)
  have h : e.hom = d.hom := mapHomotopySingle_hom F A
  exact (Iso.inv_eq_inv e d).2 h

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
  let I := HomotopyCategory.Plus.ι D
  let IC := HomotopyCategory.Plus.ι C
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let K := (HomotopyCategory.Plus.singleFunctor C 0).obj A
  let S := F.mapHomotopyCategoryPlus.obj K
  let T := (HomotopyCategory.Plus.singleFunctor D 0).obj (F.obj A)
  let X := I.obj S
  let Y := I.obj T
  let q : Y ⟶ X := (mapHomotopySingleIso F 0).inv.app A
  let r : Y ⟶ X :=
    ((((((𝟙 Y ≫ 𝟙 Y) ≫ q) ≫ G.map (𝟙 (IC.obj K))) ≫ 𝟙 X) ≫ 𝟙 X) ≫ 𝟙 X)
  have hi : G.map (𝟙 (IC.obj K)) = 𝟙 X := G.map_id (IC.obj K)
  have hr : r = q := by
    dsimp only [r]
    rw [hi]
    simp only [Category.id_comp, Category.comp_id] <;> exact Category.comp_id q
  change I.map (I.preimage (X := T) (Y := S) r) = q
  exact Eq.trans (I.map_preimage (X := T) (Y := S) r) hr

/-- The actual coefficient source chart is the native single-complex
homology normalization followed by the inverse termwise coefficient comparison. -/
@[reassoc]
private theorem singleUnitSource_cochain_factor (A : C) :
    (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A ≫
        (plusHomologyIso (D := D) 0).hom.app
          (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) ≫
        (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor C 0).obj A)) =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj A)).inv ≫
        homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A) 0 := by
  let X := F.obj A
  let J := (CochainComplex.singleFunctor D 0).obj X
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.singleFunctor C 0).obj A)
  let S := (HomotopyCategory.Plus.singleFunctor D 0).obj X
  let T := F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)
  let K := (DerivedCategory.Plus.singleFunctor D 0).obj X
  let Q := DerivedCategory.Plus.Qh (C := D)
  let I := DerivedCategory.Plus.ι (C := D)
  let Ih := HomotopyCategory.Plus.ι D
  let Qc := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let R := DerivedCategory.Plus.homologyFunctor D 0
  let H := DerivedCategory.homologyFunctor D 0
  let Hh := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
  let a : K ⟶ Q.obj S := (singleQhIso (C := D) 0).hom.app X
  let b : S ⟶ T := (mapHomotopyPlusSingleIso F 0).inv.app A
  let m : K ⟶ Q.obj T := (mapSingleQhIso F 0).inv.app A
  let ξ : X ⟶ R.obj K := (singleHomologyIso (D := D) 0).inv.app X
  let j : X ⟶ R.obj (Q.obj T) :=
    (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A
  let δ := (plusHomologyIso (D := D) 0).hom
  let eJ : Hh.obj (Ih.obj S) ≅ J.homology 0 :=
    (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).app J
  let eL : Hh.obj (Ih.obj T) ≅ L.homology 0 :=
    (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).app L
  let e : H.obj (I.obj K) ≅ J.homology 0 := (DerivedCategory.homologyFunctorFactors D 0).app J
  let q : I.obj (Q.obj S) ≅ I.obj K := (DerivedCategory.quotientCompQhIso D).app J
  let z : J.homology 0 ≅ X := singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X
  let g : J ⟶ L := (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A
  let gH : J.homology 0 ⟶ L.homology 0 := homologyMap g 0
  have hm : m = a ≫ Q.map b := by
    change ((a ≫ 𝟙 (Q.obj S)) ≫ Q.map b) ≫ 𝟙 (Q.obj T) = a ≫ Q.map b
    simp only [Category.comp_id]
  have hj : j = ξ ≫ R.map m := by
    change (((𝟙 X ≫ ξ) ≫ 𝟙 (R.obj K)) ≫ R.map m) ≫ 𝟙 (R.obj (Q.obj T)) = ξ ≫ R.map m
    simp only [Category.id_comp, Category.comp_id]
  have hSource : j = ξ ≫ R.map a ≫ R.map (Q.map b) :=
    Eq.trans hj
      (Eq.trans (congrArg (fun k : K ⟶ Q.obj T => ξ ≫ R.map k) hm)
        (congrArg (fun k : R.obj K ⟶ R.obj (Q.obj T) => ξ ≫ k) (R.map_comp a (Q.map b))))
  have hξ : ξ = z.inv ≫ e.inv := by
    change ((z.inv ≫ e.inv) ≫ 𝟙 (H.obj (I.obj K))) ≫ H.map (𝟙 (I.obj K)) = z.inv ≫ e.inv
    rw [H.map_id (I.obj K)]
    simp only [Category.comp_id]
  have ha : I.map a = q.inv :=
    Eq.trans (singleQhIso_hom_map 0 X) (derivedSingleQh_hom X)
  have hRa : R.map a = H.map q.inv :=
    congrArg (fun k : I.obj K ⟶ I.obj (Q.obj S) => H.map k) ha
  have hδ₀ : δ.app S = (DerivedCategory.homologyFunctorFactorsh D 0).hom.app (Ih.obj S) := by
    let h := (DerivedCategory.homologyFunctorFactorsh D 0).hom.app (Ih.obj S)
    change H.map (𝟙 (I.obj (Q.obj S))) ≫ h = h
    rw [H.map_id (I.obj (Q.obj S))]
    exact Category.id_comp h
  have hδ : δ.app S = H.map q.hom ≫ e.hom ≫ eJ.inv :=
    Eq.trans hδ₀ (DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj D J 0)
  have hCancel : H.map q.inv ≫ H.map q.hom ≫ e.hom ≫ eJ.inv = e.hom ≫ eJ.inv :=
    (H.mapIso q).inv_hom_id_assoc (e.hom ≫ eJ.inv)
  have hChart : ξ ≫ R.map a ≫ δ.app S = z.inv ≫ eJ.inv := by
    have hMap : R.map a ≫ δ.app S = H.map q.inv ≫ H.map q.hom ≫ e.hom ≫ eJ.inv :=
      Eq.trans (congrArg (fun k : H.obj (I.obj K) ⟶ H.obj (I.obj (Q.obj S)) => k ≫ δ.app S) hRa)
        (congrArg (fun k : H.obj (I.obj (Q.obj S)) ⟶ Hh.obj (Ih.obj S) => H.map q.inv ≫ k) hδ)
    have hTail : e.inv ≫ H.map q.inv ≫ H.map q.hom ≫ e.hom ≫ eJ.inv = eJ.inv :=
      Eq.trans (congrArg (fun k : H.obj (I.obj K) ⟶ Hh.obj (Ih.obj S) => e.inv ≫ k) hCancel)
        (e.inv_hom_id_assoc eJ.inv)
    exact Eq.trans (congrArg (fun k : X ⟶ H.obj (I.obj K) => k ≫ R.map a ≫ δ.app S) hξ)
      (Eq.trans (congrArg (fun k : H.obj (I.obj K) ⟶ Hh.obj (Ih.obj S) =>
        (z.inv ≫ e.inv) ≫ k) hMap)
        (Eq.trans (Category.assoc z.inv e.inv (H.map q.inv ≫ H.map q.hom ≫ e.hom ≫ eJ.inv))
          (congrArg (fun k : J.homology 0 ⟶ Hh.obj (Ih.obj S) => z.inv ≫ k) hTail)))
  have hNat : R.map (Q.map b) ≫ δ.app T = δ.app S ≫ Hh.map (Ih.map b) :=
    δ.naturality b
  have hg : Ih.map b = Qc.map g :=
    Eq.trans (mapHomotopyPlusSingle_inv_map F A) (mapHomotopySingle_inv F A)
  have hcochain : Hh.map (Ih.map b) ≫ eL.hom = eJ.hom ≫ gH :=
    Eq.trans (congrArg (fun k : Ih.obj S ⟶ Ih.obj T => Hh.map k ≫ eL.hom) hg)
      ((HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom.naturality g)
  have hAcross : R.map (Q.map b) ≫ δ.app T ≫ eL.hom = δ.app S ≫ eJ.hom ≫ gH :=
    Eq.trans (Category.assoc (R.map (Q.map b)) (δ.app T) eL.hom).symm
      (Eq.trans (congrArg (fun k : R.obj (Q.obj S) ⟶ Hh.obj (Ih.obj T) => k ≫ eL.hom) hNat)
        (Eq.trans (Category.assoc (δ.app S) (Hh.map (Ih.map b)) eL.hom)
          (congrArg (fun k : Hh.obj (Ih.obj S) ⟶ L.homology 0 => δ.app S ≫ k) hcochain)))
  have hLast : (ξ ≫ R.map a ≫ δ.app S) ≫ eJ.hom ≫ gH = z.inv ≫ gH :=
    Eq.trans (congrArg (fun k : X ⟶ Hh.obj (Ih.obj S) => k ≫ eJ.hom ≫ gH) hChart)
      (Eq.trans (Category.assoc z.inv eJ.inv (eJ.hom ≫ gH))
        (congrArg (fun k : J.homology 0 ⟶ L.homology 0 => z.inv ≫ k)
          (eJ.inv_hom_id_assoc gH)))
  change j ≫ δ.app T ≫ eL.hom = z.inv ≫ gH
  rw [hSource]
  simp only [Category.assoc]
  rw [hAcross]
  simpa only [Category.assoc] using hLast

/-- The unit on the single complex followed by the first two resolution
steps is the actual derived image of the coefficient augmentation. -/
@[reassoc]
private theorem singleUnit_zStep_one_two (A : C) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (zStep₁ F 0).hom.app A ≫ (zStep₂ F 0).hom.app A =
      (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map
          (DerivedCategory.Plus.Qh.map
            (F.mapHomotopyCategoryPlus.map ((resUnitPlus (C := C)).app A))) := by
  let R := DerivedCategory.Plus.homologyFunctor D 0
  let α := F.rightDerivedFunctorPlusUnith
  let u := (resUnitPlus (C := C)).app A
  have htarget :
      (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitTargetIso F 0).hom.app A ≫
        (zStep₁ F 0).hom.app A =
      R.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map u)) := by
    let Q := DerivedCategory.Plus.Qh (C := C)
    let T := F.rightDerivedFunctorPlus
    let S := (HomotopyCategory.Plus.singleFunctor C 0).obj A
    let K := (DerivedCategory.Plus.singleFunctor C 0).obj A
    let L := Q.obj ((resPlus (C := C)).obj A)
    let e : K ≅ Q.obj S := (singleQhIso (C := C) 0).app A
    let t : K ⟶ L := (singleIsoResPlusQh (C := C)).hom.app A
    let r : R.obj (T.obj (Q.obj S)) ⟶ R.obj (T.obj K) :=
      (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitTargetIso F 0).hom.app A
    have hr : r = R.map (T.map e.inv) := by
      let U := T.obj (Q.obj S)
      let V := T.obj K
      let G := HomotopyCategory.Plus.singleFunctor C 0
      let G' := DerivedCategory.Plus.singleFunctor C 0
      let p : R.obj U ⟶ R.obj U := (Functor.associator G (Q ⋙ T) R).inv.app A
      let q : U ⟶ U := (Functor.associator G Q T).inv.app A
      let s : R.obj V ⟶ R.obj V := (Functor.associator G' T R).hom.app A
      let f : U ⟶ V := T.map e.inv
      change p ≫ R.map (q ≫ f) ≫ s = R.map f
      have hp : p = 𝟙 (R.obj U) := rfl
      have hq : q = 𝟙 U := rfl
      have hs : s = 𝟙 (R.obj V) := rfl
      have hMiddle : R.map (q ≫ f) = R.map f :=
        congrArg (fun k : U ⟶ V => R.map k)
          (Eq.trans (congrArg (fun k : U ⟶ U => k ≫ f) hq) (Category.id_comp f))
      have hRight : R.map f ≫ s = R.map f :=
        Eq.trans (congrArg (fun k : R.obj V ⟶ R.obj V => R.map f ≫ k) hs)
          (Category.comp_id (R.map f))
      exact Eq.trans
        (congrArg (fun k : R.obj U ⟶ R.obj U => k ≫ R.map (q ≫ f) ≫ s) hp)
        (Eq.trans (Category.id_comp (R.map (q ≫ f) ≫ s))
          (Eq.trans (congrArg (fun k : R.obj U ⟶ R.obj V => k ≫ s) hMiddle) hRight))
    have ht : t = e.hom ≫ Q.map u := singleIsoResPlusQh_hom_augmentation A
    have hAug : e.inv ≫ t = Q.map u :=
      Eq.trans (congrArg (fun k : K ⟶ L => e.inv ≫ k) ht) (e.inv_hom_id_assoc (Q.map u))
    change r ≫ R.map (T.map t) = R.map (T.map (Q.map u))
    exact Eq.trans (congrArg (fun k : R.obj (T.obj (Q.obj S)) ⟶ R.obj (T.obj K) =>
      k ≫ R.map (T.map t)) hr)
      (Eq.trans (R.map_comp (T.map e.inv) (T.map t)).symm
        (congrArg (fun k : T.obj (Q.obj S) ⟶ T.obj L => R.map k)
          (Eq.trans (T.map_comp e.inv t).symm
            (congrArg (fun k : Q.obj S ⟶ L => T.map k) hAug))))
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
  exact congrArg (fun f =>
    (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A ≫
      R.map f)
    (α.naturality u).symm

/-- The complete integer-indexed resolution comparison sends the single
unit to the actual coefficient augmentation class. -/
@[reassoc]
private theorem singleUnit_plus_resolution_factor (A : C) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (rightDerivedPlusIsoRes F 0).hom.app A =
      (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A ≫
        (plusHomologyIso (D := D) 0).hom.app
          (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) ≫
        (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0).map
          ((F.mapHomotopyCategory (ComplexShape.up ℤ)).map ((resUnit (C := C)).app A)) := by
  let G := F.mapHomotopyCategoryPlus
  let G' := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let I := HomotopyCategory.Plus.ι D
  let Q := DerivedCategory.Plus.Qh (C := D)
  let R := DerivedCategory.Plus.homologyFunctor D 0
  let H := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
  let S := (HomotopyCategory.Plus.singleFunctor C 0).obj A
  let T := (resPlus (C := C)).obj A
  let u : S ⟶ T := (resUnitPlus (C := C)).app A
  let IC := HomotopyCategory.Plus.ι C
  let T₄ := IC.obj T
  let T₅ := (resH (C := C)).obj A
  let M₃ := I.obj (G.obj T)
  let M₄ := G'.obj T₄
  let M₅ := G'.obj T₅
  let e₄ : M₃ ≅ M₄ := (mapPlusCompιIso F).app T
  let e₅ : T₄ ≅ T₅ := (resPlusCompιIso (C := C)).app A
  let d₄ : H.obj M₃ ⟶ H.obj M₄ := (zStep₄ F 0).hom.app A
  let d₅ : H.obj M₄ ⟶ H.obj M₅ := (zStep₅ F 0).hom.app A
  have he₄ : e₄.hom = 𝟙 M₃ := rfl
  have he₅ : e₅.hom = 𝟙 T₄ := rfl
  have h₄ : d₄ = 𝟙 (H.obj M₃) :=
    Eq.trans (show d₄ = H.map e₄.hom from rfl)
      (Eq.trans (congrArg (fun k : M₃ ⟶ M₄ => H.map k) he₄) (H.map_id M₃))
  have h₅ : d₅ = 𝟙 (H.obj M₄) :=
    Eq.trans (show d₅ = (G' ⋙ H).map e₅.hom from rfl)
      (Eq.trans (congrArg (fun k : T₄ ⟶ T₅ => (G' ⋙ H).map k) he₅) ((G' ⋙ H).map_id T₄))
  have hTail : d₄ ≫ d₅ = 𝟙 (H.obj M₃) :=
    Eq.trans (congrArg (fun k : H.obj M₃ ⟶ H.obj M₄ => k ≫ d₅) h₄)
      (Eq.trans (Category.id_comp d₅) h₅)
  let δ := (plusHomologyIso (D := D) 0).hom
  let U := R.obj (Q.obj (G.obj S))
  let V := R.obj (Q.obj (G.obj T))
  let a : F.obj A ⟶ U :=
    (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A
  let b : U ⟶ V := R.map (Q.map (G.map u))
  let c : V ⟶ H.obj M₃ := δ.app (G.obj T)
  let W := I.obj (G.obj S)
  let f : W ⟶ M₃ := I.map (G.map u)
  let g : W ⟶ M₅ := G'.map ((resUnit (C := C)).app A)
  have hMap : f = g := rfl
  have hNat : b ≫ c = δ.app (G.obj S) ≫ H.map f := δ.naturality (G.map u)
  have hReadout : b ≫ c = δ.app (G.obj S) ≫ H.map g :=
    Eq.trans hNat (congrArg (fun k : W ⟶ M₃ => δ.app (G.obj S) ≫ H.map k) hMap)
  rw [rightDerivedPlusIsoRes]
  simp only [Iso.trans_hom, NatTrans.comp_app]
  rw [singleUnit_zStep_one_two_assoc F A]
  change a ≫ b ≫ c ≫ d₄ ≫ d₅ = a ≫ δ.app (G.obj S) ≫ H.map g
  exact Eq.trans (congrArg (fun k : H.obj M₃ ⟶ H.obj M₅ => a ≫ b ≫ c ≫ k) hTail)
    (Eq.trans (congrArg (fun k : V ⟶ H.obj M₃ => a ≫ b ≫ k) (Category.comp_id c))
      (congrArg (fun k : U ⟶ H.obj M₃ => a ≫ k) hReadout))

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
  let e := (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).app Z
  let t := P.cochainComplexXIso 0 0 rfl
  let _ : IsIso e.hom := inferInstance
  let _ : Mono (zeroReadoutInt Z) := zeroReadoutInt_mono Z
  let _ : IsIso (F.map t.hom) := Functor.map_isIso F t.hom
  change Mono (e.hom ≫ zeroReadoutInt Z ≫ F.map t.hom)
  infer_instance

/-- The integer comparison reads the literal degree-zero injective augmentation. -/
private theorem singleUnit_plus_resolution_readout (A : C) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (rightDerivedPlusIsoRes F 0).hom.app A ≫ resZeroReadout F A =
      F.map ((injectiveResolution A).ι.f 0) := by
  let P := injectiveResolution A
  let K := (CochainComplex.singleFunctor C 0).obj A
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let H := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
  let Q := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let φ := (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom
  let J := (CochainComplex.singleFunctor D 0).obj (F.obj A)
  let L := G.obj K
  let Z := G.obj P.cochainComplex
  let g : J ⟶ L := (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A
  let f : L ⟶ Z := G.map P.ι'
  let xC := singleObjXSelf (ComplexShape.up ℤ) 0 A
  let xD := singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)
  let e := P.cochainComplexXIso 0 0 rfl
  let r : Z.X 0 ⟶ F.obj (P.cocomplex.X 0) := F.map e.hom
  let d : Q.obj L ⟶ Q.obj Z :=
    (F.mapHomotopyCategory (ComplexShape.up ℤ)).map ((resUnit (C := C)).app A)
  have hd : d = Q.map f := mapHomotopy_quotient_map F P.ι'
  have hHom : H.map d ≫ φ.app Z = φ.app L ≫ homologyMap f 0 :=
    Eq.trans (congrArg (fun k : Q.obj L ⟶ Q.obj Z => H.map k ≫ φ.app Z) hd)
      (φ.naturality f)
  have hf : homologyMap f 0 ≫ zeroReadoutInt Z = zeroReadoutInt L ≫ f.f 0 :=
    zeroReadoutInt_naturality f
  have hg : homologyMap g 0 ≫ zeroReadoutInt L = zeroReadoutInt J ≫ g.f 0 :=
    zeroReadoutInt_naturality g
  let p : F.obj A ⟶ J.homology 0 :=
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj A)).inv
  have hJ : p ≫ zeroReadoutInt J = xD.inv := singleHomology_zeroReadout (F.obj A)
  have hCoeff : g.f 0 = xD.hom ≫ F.map xC.inv :=
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self F (ComplexShape.up ℤ) 0 A
  have hAug : P.ι'.f 0 = xC.hom ≫ P.ι.f 0 ≫ e.inv := P.ι'_f_zero
  have hTerm : xC.inv ≫ P.ι'.f 0 ≫ e.hom = P.ι.f 0 := by
    rw [hAug]
    simp only [Category.assoc, xC.inv_hom_id_assoc, e.inv_hom_id, Category.comp_id] <;>
      exact Eq.trans (Category.assoc (P.ι.f 0) e.inv e.hom)
        (Eq.trans (congrArg (fun k : P.cocomplex.X 0 ⟶ P.cocomplex.X 0 => P.ι.f 0 ≫ k)
          e.inv_hom_id) (Category.comp_id (P.ι.f 0)))
  have hMap : F.map xC.inv ≫ F.map (P.ι'.f 0) ≫ F.map e.hom = F.map (P.ι.f 0) :=
    Eq.trans (congrArg (fun k : F.obj (K.X 0) ⟶ F.obj (P.cocomplex.X 0) => F.map xC.inv ≫ k)
      (F.map_comp (P.ι'.f 0) e.hom).symm)
      (Eq.trans (F.map_comp xC.inv (P.ι'.f 0 ≫ e.hom)).symm
        (congrArg (fun k : A ⟶ P.cocomplex.X 0 => F.map k) hTerm))
  have hEnd : xD.inv ≫ g.f 0 ≫ f.f 0 ≫ r = F.map (P.ι.f 0) := by
    change xD.inv ≫ g.f 0 ≫ F.map (P.ι'.f 0) ≫ F.map e.hom = _
    rw [hCoeff]
    simpa only [Category.assoc, xD.inv_hom_id_assoc] using hMap
  have hRead : p ≫ homologyMap g 0 ≫ homologyMap f 0 ≫ zeroReadoutInt Z ≫ r =
      F.map (P.ι.f 0) := by
    rw [reassoc_of% hf, reassoc_of% hg, ← Category.assoc p (zeroReadoutInt J), hJ]
    exact hEnd
  let a :=
    (CategoryTheory.Functor.RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A
  let b := (plusHomologyIso (D := D) 0).hom.app
    (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A))
  let v : F.obj A ⟶ H.obj (Q.obj L) := a ≫ b
  let c : H.obj (Q.obj L) ⟶ L.homology 0 := φ.app L
  let w : Z.homology 0 ⟶ Z.X 0 := zeroReadoutInt Z
  let fH : L.homology 0 ⟶ Z.homology 0 := homologyMap f 0
  let gH : J.homology 0 ⟶ L.homology 0 := homologyMap g 0
  have hSource : v ≫ c = p ≫ gH :=
    Eq.trans (Category.assoc a b c) (singleUnitSource_cochain_factor F A)
  have hAcross : H.map d ≫ φ.app Z ≫ w ≫ r = c ≫ fH ≫ w ≫ r :=
    Eq.trans (Category.assoc (H.map d) (φ.app Z) (w ≫ r)).symm
      (Eq.trans (congrArg (fun k : H.obj (Q.obj L) ⟶ Z.homology 0 => k ≫ w ≫ r) hHom)
        (Category.assoc c fH (w ≫ r)))
  have hFinish : v ≫ H.map d ≫ φ.app Z ≫ w ≫ r = F.map (P.ι.f 0) :=
    Eq.trans (congrArg (fun k : H.obj (Q.obj L) ⟶ F.obj (P.cocomplex.X 0) => v ≫ k) hAcross)
      (Eq.trans (Category.assoc v c (fH ≫ w ≫ r)).symm
        (Eq.trans (congrArg (fun k : F.obj A ⟶ L.homology 0 => k ≫ fH ≫ w ≫ r) hSource)
          (Eq.trans (Category.assoc p gH (fH ≫ w ≫ r)) hRead)))
  let u := (F.rightDerivedFunctorPlusSingleUnit 0).app A
  let t := (rightDerivedPlusIsoRes F 0).hom.app A
  have hUnit : u ≫ t = v ≫ H.map d :=
    Eq.trans (singleUnit_plus_resolution_factor F A) (Category.assoc a b (H.map d)).symm
  change u ≫ t ≫ φ.app Z ≫ w ≫ r = F.map (P.ι.f 0)
  exact Eq.trans (Category.assoc u t (φ.app Z ≫ w ≫ r)).symm
    (Eq.trans (congrArg (fun k : F.obj A ⟶ H.obj (Q.obj Z) => k ≫ φ.app Z ≫ w ≫ r) hUnit)
      (Eq.trans (Category.assoc v (H.map d) (φ.app Z ≫ w ≫ r)) hFinish))

@[reassoc]
private theorem mapExtend_hom_zeroReadout (A : C) :
    let P := injectiveResolution A
    let N := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
    let Z := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex
    homologyMap ((F.mapHomologicalComplexExtendIso embeddingUpNat).hom.app P.cocomplex) 0 ≫
        zeroReadoutInt Z ≫ F.map (P.cochainComplexXIso 0 0 rfl).hom =
      zeroReadoutInt (N.extend embeddingUpNat) ≫ (N.extendXIso embeddingUpNat rfl).hom := by
  dsimp only
  let P := injectiveResolution A
  let N := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  let Z := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex
  let L := N.extend embeddingUpNat
  let f : L ⟶ Z := (F.mapHomologicalComplexExtendIso embeddingUpNat).hom.app P.cocomplex
  let q : Z.X 0 ⟶ N.X 0 := F.map (P.cochainComplexXIso 0 0 rfl).hom
  let r : L.X 0 ⟶ N.X 0 := (N.extendXIso embeddingUpNat rfl).hom
  have hRead : homologyMap f 0 ≫ zeroReadoutInt Z = zeroReadoutInt L ≫ f.f 0 :=
    zeroReadoutInt_naturality f
  have hTerm : f.f 0 ≫ q = r :=
    F.mapHomologicalComplexExtendIso_hom_app_f embeddingUpNat P.cocomplex 0 0 rfl
  change homologyMap f 0 ≫ zeroReadoutInt Z ≫ q = zeroReadoutInt L ≫ r
  exact Eq.trans (Category.assoc (homologyMap f 0) (zeroReadoutInt Z) q).symm
    (Eq.trans (congrArg (fun k : L.homology 0 ⟶ Z.X 0 => k ≫ q) hRead)
      (Eq.trans (Category.assoc (zeroReadoutInt L) (f.f 0) q)
        (congrArg (fun k : L.X 0 ⟶ N.X 0 => zeroReadoutInt L ≫ k) hTerm)))

/-- The natural-number resolution comparison preserves the same
cohomology-to-term readout, including the actual extension comparison. -/
private theorem natural_resolution_zero_readout (A : C) :
    (rightDerivedIsoRes F 0).hom.app A ≫ resZeroReadout F A =
      (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) 0).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution A).cocomplex) ≫
        zeroReadoutNat
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution A).cocomplex) := by
  let P := injectiveResolution A
  let N := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  let L := N.extend embeddingUpNat
  let Z := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.cochainComplex
  let Qn := HomotopyCategory.quotient D (ComplexShape.up ℕ)
  let Qz := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let Hz := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
  let Hn := HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) 0
  let φ := (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) 0).hom
  let ψ := (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) 0).hom
  let b : Hn.obj (Qn.obj N) ⟶ Hz.obj (Qz.obj L) :=
    (HomotopyCategory.extendHomologyFunctorIso embeddingUpNat 0 (0 : ℤ) rfl).inv.app (Qn.obj N)
  let f : L ⟶ Z := (F.mapHomologicalComplexExtendIso embeddingUpNat).hom.app P.cocomplex
  let t : Qz.obj L ⟶ Qz.obj Z := (F.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app
    ((HomotopyCategory.quotient C (ComplexShape.up ℕ)).obj P.cocomplex)
  let r : Z.X 0 ⟶ N.X 0 := F.map (P.cochainComplexXIso 0 0 rfl).hom
  let s : L.X 0 ⟶ N.X 0 := (N.extendXIso embeddingUpNat rfl).hom
  let e := N.extendHomologyIso embeddingUpNat (rfl : embeddingUpNat.f 0 = (0 : ℤ))
  have ht : t = Qz.map f := F.mapHomotopyCategoryExtendIso_hom_app embeddingUpNat P.cocomplex
  have hφ : Hz.map t ≫ φ.app Z = φ.app L ≫ homologyMap f 0 :=
    Eq.trans (congrArg (fun k : Qz.obj L ⟶ Qz.obj Z => Hz.map k ≫ φ.app Z) ht)
      (φ.naturality f)
  have hb : b ≫ φ.app L = ψ.app N ≫ e.inv := extendHomotopyHomology_inv_factor N
  have hRead : homologyMap f 0 ≫ zeroReadoutInt Z ≫ r = zeroReadoutInt L ≫ s :=
    mapExtend_hom_zeroReadout F A
  have hExtend : e.inv ≫ zeroReadoutInt L ≫ s = zeroReadoutNat N := extendHomology_zeroReadout N
  let w := zeroReadoutInt Z
  let v := zeroReadoutInt L
  let g : L.homology 0 ⟶ Z.homology 0 := homologyMap f 0
  have hLeft : Hz.map t ≫ φ.app Z ≫ w ≫ r = φ.app L ≫ v ≫ s :=
    Eq.trans (Category.assoc (Hz.map t) (φ.app Z) (w ≫ r)).symm
      (Eq.trans (congrArg (fun k : Hz.obj (Qz.obj L) ⟶ Z.homology 0 => k ≫ w ≫ r) hφ)
        (Eq.trans (Category.assoc (φ.app L) g (w ≫ r))
          (congrArg (fun k : L.homology 0 ⟶ N.X 0 => φ.app L ≫ k) hRead)))
  have hRight : b ≫ φ.app L ≫ v ≫ s = ψ.app N ≫ zeroReadoutNat N :=
    Eq.trans (Category.assoc b (φ.app L) (v ≫ s)).symm
      (Eq.trans (congrArg (fun k : Hn.obj (Qn.obj N) ⟶ L.homology 0 => k ≫ v ≫ s) hb)
        (Eq.trans (Category.assoc (ψ.app N) e.inv (v ≫ s))
          (congrArg (fun k : N.homology 0 ⟶ N.X 0 => ψ.app N ≫ k) hExtend)))
  change (b ≫ Hz.map t) ≫ φ.app Z ≫ w ≫ r = ψ.app N ≫ zeroReadoutNat N
  exact Eq.trans (Category.assoc b (Hz.map t) (φ.app Z ≫ w ≫ r))
    (Eq.trans (congrArg (fun k : Hz.obj (Qz.obj L) ⟶ N.X 0 => b ≫ k) hLeft) hRight)

private theorem ordinary_unit_resolution_readout (A : C) :
    F.toRightDerivedZero.app A ≫ (rightDerivedIsoRes F 0).hom.app A ≫ resZeroReadout F A =
      F.map ((injectiveResolution A).ι.f 0) := by
  let P := injectiveResolution A
  let N := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  let d := (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) 0).app N
  let e := CochainComplex.isoHomologyπ₀ N
  let T := (F.rightDerived 0).obj A
  let a : N.homology 0 ⟶ T := d.inv
  let b : T ⟶ N.homology 0 := d.hom
  let i : N.cycles 0 ⟶ N.X 0 := N.iCycles 0
  let x : F.obj A ⟶ N.cycles 0 := P.toRightDerivedZero' F
  let y := (rightDerivedIsoRes F 0).hom.app A
  let r := resZeroReadout F A
  let u : F.obj A ⟶ T := F.toRightDerivedZero.app A
  have hu : u = x ≫ e.hom ≫ a := rfl
  have hy : y ≫ r = b ≫ e.inv ≫ i := natural_resolution_zero_readout F A
  have hCancel : a ≫ b ≫ e.inv ≫ i = e.inv ≫ i := d.inv_hom_id_assoc (e.inv ≫ i)
  have hTail : e.hom ≫ a ≫ b ≫ e.inv ≫ i = i :=
    Eq.trans (congrArg (fun k : N.homology 0 ⟶ N.X 0 => e.hom ≫ k) hCancel)
      (e.hom_inv_id_assoc i)
  have hMiddle : (x ≫ e.hom ≫ a) ≫ b ≫ e.inv ≫ i = x ≫ i :=
    Eq.trans (Category.assoc x (e.hom ≫ a) (b ≫ e.inv ≫ i))
      (Eq.trans (congrArg (fun k : N.cycles 0 ⟶ N.X 0 => x ≫ k)
        (Category.assoc e.hom a (b ≫ e.inv ≫ i)))
        (congrArg (fun k : N.cycles 0 ⟶ N.X 0 => x ≫ k) hTail))
  change u ≫ y ≫ r = F.map (P.ι.f 0)
  exact Eq.trans (congrArg (fun k : T ⟶ N.X 0 => u ≫ k) hy)
    (Eq.trans (congrArg (fun k : F.obj A ⟶ T => k ≫ b ≫ e.inv ≫ i) hu)
      (Eq.trans hMiddle (P.toRightDerivedZero'_comp_iCycles F)))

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
  let e := (RightDerivedFunctorPlusSingle.rightDerivedPlusIsoRes F 0).app A
  let d := (RightDerivedFunctorPlusSingle.rightDerivedIsoRes F 0).app A
  let r := RightDerivedFunctorPlusSingle.resZeroReadout F A
  let u := (F.rightDerivedFunctorPlusSingleUnit 0).app A
  let t := F.toRightDerivedZero.app A
  let _ : Mono r := RightDerivedFunctorPlusSingle.resZeroReadout_mono F A
  have hUnit : u ≫ e.hom ≫ r = F.map ((injectiveResolution A).ι.f 0) :=
    RightDerivedFunctorPlusSingle.singleUnit_plus_resolution_readout F A
  have hOrd : t ≫ d.hom ≫ r = F.map ((injectiveResolution A).ι.f 0) :=
    RightDerivedFunctorPlusSingle.ordinary_unit_resolution_readout F A
  change u ≫ e.hom ≫ d.inv = t
  apply (cancel_mono (d.hom ≫ r)).1
  simpa only [Category.assoc, d.inv_hom_id_assoc] using Eq.trans hUnit hOrd.symm

/-- The canonical coefficient source chart for the actual degree-zero
derived unit on a single object. -/
abbrev rightDerivedFunctorPlusSingleUnitZeroSourceIso :
    HomotopyCategory.Plus.singleFunctor C 0 ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D 0 ≅ F :=
  RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0

/-- The canonical derived-single target chart for the actual degree-zero
derived unit on a single object. -/
abbrev rightDerivedFunctorPlusSingleUnitZeroTargetIso :
    HomotopyCategory.Plus.singleFunctor C 0 ⋙
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) ⋙
          DerivedCategory.Plus.homologyFunctor D 0 ≅
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 :=
  RightDerivedFunctorPlusSingle.singleUnitTargetIso F 0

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
  let uA := (F.rightDerivedFunctorPlusSingleUnit 0).app A
  let uB := (F.rightDerivedFunctorPlusSingleUnit 0).app B
  let vA := (F.rightDerivedFunctorPlusSingleIso 0).hom.app A
  let vB := (F.rightDerivedFunctorPlusSingleIso 0).hom.app B
  let p := (P.isoRightDerivedObj F 0).hom
  let q := (Q.isoRightDerivedObj F 0).hom
  let g := homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0
  let r := (F.rightDerived 0).map f
  have hNat : F.map f ≫ uB ≫ vB = uA ≫ vA ≫ r :=
    F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_naturality f
  have hφ : P.ι.f 0 ≫ φ.hom.f 0 = f ≫ Q.ι.f 0 :=
    Eq.trans φ.ι_f_zero_comp_hom_f_zero
      (congrArg (fun k : A ⟶ B => k ≫ Q.ι.f 0) (CochainComplex.single₀_map_f_zero f))
  have hRes : r ≫ q = p ≫ g :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality f P Q φ.hom hφ F 0
  have hStart := congrArg (fun k : F.obj A ⟶ (F.rightDerived 0).obj B => k ≫ q) hNat
  have hEnd : (uA ≫ vA ≫ r) ≫ q = uA ≫ vA ≫ p ≫ g := by
    simpa only [Category.assoc] using congrArg
      (fun k => uA ≫ vA ≫ k) hRes
  change F.map f ≫ uB ≫ vB ≫ q = uA ≫ vA ≫ p ≫ g
  simpa only [Category.assoc] using Eq.trans hStart hEnd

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
  let e := F.rightDerivedZeroIsoSelf
  let p := F.rightDerivedFunctorPlusZeroIso.hom
  change (p ≫ e.inv) ≫ e.hom = p
  exact Eq.trans (Category.assoc p e.inv e.hom)
    (Eq.trans (congrArg (fun k : F ⟶ F => p ≫ k) e.inv_hom_id) (Category.comp_id p))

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
