/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
StacksFrontier/Homology/DerivedIndexing/StandardComparison.lean
StacksFrontier/Homology/DerivedIndexing/StandardComparisonUnit.lean
StacksFrontier/Homology/DerivedIndexing/SingleDegreeUnit.lean
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/
ConnectingMorphism/ExtendedHomologyDelta.lean
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/
ConnectingMorphism/MappingConePlusDelta.lean
https://github.com/AxiomMath/Stacks
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
License: Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
The source files carry no author or copyright lines.
Modifications: generic injective-resolution and singleton-unit comparison
components use the present helper chain and integer-degree transports;
no source package is imported.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleComparison
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Compatibility of singleton comparisons with the derived unit

The comparison with ordinary right-derived functors is computed on the
extended injective resolution. Its degree-zero component carries the
singleton unit `F ⟶ H⁰(R⁺F(single 0 -))` to the canonical map `F ⟶ R⁰F`.
The proof identifies their cycle lifts and homology projections before
canceling the comparison isomorphisms.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe v v' u u' w w'

/- Comparison maps for extension by zero and its induced cohomology isomorphisms. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits ComplexShape

private noncomputable def mapExtendIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {I I' : Type*} {c : ComplexShape I} {c' : ComplexShape I'}
    (F : A ⥤ B) [F.Additive] (e : c.Embedding c') (K : HomologicalComplex A c) :=
  (F.mapHomologicalComplexExtendIso e).app K

private noncomputable def derivedMapExtendIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {I I' : Type*} {c : ComplexShape I} {c' : ComplexShape I'}
    (F : A ⥤ B) [F.Additive] (e : c.Embedding c') (K : HomologicalComplex A c) :=
  (mapExtendIso F e K).symm

private noncomputable def homologyFunctorObjIso
    {B : Type*} [Category* B] [Abelian B] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex B c) (i : ι) :
    (HomologicalComplex.homologyFunctor B c i).obj K ≅ K.homology i :=
  Iso.refl _

private noncomputable def extendedHomologyTailIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] (K : CochainComplex A ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj
        (K.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  HomologicalComplex.homologyMapIso
      (derivedMapExtendIso F ComplexShape.embeddingUpNat K) (n : ℤ) ≪≫
    (((F.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) (by simp))

private noncomputable def extendedHomologyIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    (K : CochainComplex A ℕ) (n : ℕ) :
    (DerivedCategory.homologyFunctor B (n : ℤ)).obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient B (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj
            (K.extend ComplexShape.embeddingUpNat)))) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  (DerivedCategory.homologyFunctor B (n : ℤ)).mapIso
      ((DerivedCategory.quotientCompQhIso B).app ((F.mapHomologicalComplex _).obj
        (K.extend ComplexShape.embeddingUpNat))) ≪≫
    ((DerivedCategory.homologyFunctorFactors B (n : ℤ)).app
      ((F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat))) ≪≫
    homologyFunctorObjIso
      ((F.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat))
      (n : ℤ) ≪≫
    extendedHomologyTailIso F K n

private noncomputable def singleCochainPlusFunctor
    {A : Type*} [Category A] [Abelian A] : A ⥤ CochainComplex.Plus A where
  obj M := ⟨(CochainComplex.singleFunctor A 0).obj M, 0, inferInstance⟩
  map f := ⟨(CochainComplex.singleFunctor A 0).map f⟩
  map_id M := by ext; simp
  map_comp f g := by ext; simp

private noncomputable def singlePlusToCochainQuotientIso
    {A : Type*} [Category A] [Abelian A] :
    HomotopyCategory.Plus.singleFunctor A 0 ≅
      singleCochainPlusFunctor (A := A) ⋙ HomotopyCategory.Plus.quotient A := by
  apply Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι A)
  calc
    _ ≅ HomotopyCategory.singleFunctor A 0 :=
      HomotopyCategory.Plus.singleFunctorCompιIso A 0
    _ ≅ CochainComplex.singleFunctor A 0 ⋙
        HomotopyCategory.quotient A (ComplexShape.up ℤ) :=
      HomotopyCategory.singleFunctorPostcompQuotientIso A 0
    _ ≅ singleCochainPlusFunctor (A := A) ⋙
        HomotopyCategory.Plus.quotient A ⋙ HomotopyCategory.Plus.ι A :=
      Functor.isoWhiskerLeft (singleCochainPlusFunctor (A := A))
        (HomotopyCategory.Plus.quotientCompιIso A).symm

private noncomputable def resolutionCochainPlus
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    CochainComplex.Plus A :=
  ⟨I.cocomplex.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

private instance resolutionCochainPlus_injective
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) (j : ℤ) :
    Injective ((resolutionCochainPlus I).obj.X j) := by
  dsimp only [resolutionCochainPlus]
  infer_instance

private noncomputable def resolutionSingleHom
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    (CochainComplex.singleFunctor A 0).obj M ⟶
      I.cocomplex.extend ComplexShape.embeddingUpNat :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).inv ≫
    HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat

private instance resolutionSingleHom_quasiIso
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    QuasiIso (resolutionSingleHom I) := by
  dsimp only [resolutionSingleHom]
  infer_instance

private noncomputable def resolutionSinglePlusHom
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    (singleCochainPlusFunctor (A := A)).obj M ⟶ resolutionCochainPlus I :=
  ⟨resolutionSingleHom I⟩

private theorem resolutionSinglePlusHom_qh_isIso
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {M : A}
    (I : InjectiveResolution M) :
    IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))) :=
  Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff (resolutionSingleHom I)).2
      (inferInstanceAs (QuasiIso (resolutionSingleHom I))))

private noncomputable def resolutionDerivedIso
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {M : A}
    (I : InjectiveResolution M) :
    (DerivedCategory.Plus.singleFunctor A 0).obj M ≅
      DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)) :=
  (singleQhIso (C := A) 0).app M ≪≫
    Functor.mapIso DerivedCategory.Plus.Qh
      ((singlePlusToCochainQuotientIso (A := A)).app M) ≪≫
    @asIso _ _ _ _ (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)))
      (resolutionSinglePlusHom_qh_isIso I)

private noncomputable def derivedPlusResolutionHomologyIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] {M : A} (I : InjectiveResolution M) (n : ℕ) :
    ((DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B (n : ℤ))).obj M ≅
      (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).obj
        ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
          ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I))) :=
  (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).mapIso
    (F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))).symm)

private noncomputable def derivedPlusToStandardObjOfResolution
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] {M : A} (I : InjectiveResolution M) (n : ℕ) :
    ((DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B (n : ℤ))).obj M ≅ (F.rightDerived n).obj M :=
  derivedPlusResolutionHomologyIso F I n ≪≫
    extendedHomologyIso F I.cocomplex n ≪≫ (I.isoRightDerivedObj F n).symm

private noncomputable def derivedPlusToStandardObj
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (M : A) (n : ℕ) :
    ((DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B (n : ℤ))).obj M ≅ (F.rightDerived n).obj M :=
  derivedPlusToStandardObjOfResolution F (injectiveResolution M) n

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- This is the inverse coordinate law of the existing extension comparison.
It uses only the published forward coordinate law and the inverse identity. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
universe uC vC uD vD i j

private theorem mapExtendIso_inv_f_eq
    {ι : Type i} {ι' : Type j} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (e : c.Embedding c') (K : HomologicalComplex C c)
    (a : ι) (a' : ι') (h : e.f a = a') :
    ((F.mapHomologicalComplexExtendIso e).inv.app K).f a' ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom =
      F.map (K.extendXIso e h).hom := by
  let E := (F.mapHomologicalComplexExtendIso e).app K
  have hf := F.mapHomologicalComplexExtendIso_hom_app_f e K a a' h
  have hi : E.inv.f a' ≫ E.hom.f a' = 𝟙 _ := by
    have hx := congrArg (fun f :
        ((e.extendFunctor C ⋙ F.mapHomologicalComplex c').obj K) ⟶
          ((e.extendFunctor C ⋙ F.mapHomologicalComplex c').obj K) => f.f a')
      E.inv_hom_id
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using hx
  exact (congrArg (fun z => E.inv.f a' ≫ z) hf.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ F.map (K.extendXIso e h).hom) hi).trans
        (Category.id_comp _)))

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Components of the resolution comparison after derived-category localization. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle
open CategoryTheory CategoryTheory.Limits ComplexShape
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]

private lemma ι_map_singleIsoResPlusQh_hom_app (X : C) :
    DerivedCategory.Plus.ι.map ((singleIsoResPlusQh (C := C)).hom.app X) =
      (DerivedCategory.Plus.singleFunctorιIso C 0 ≪≫
        DerivedCategory.singleFunctorIsoCompQh C 0 ≪≫
        asIso (Functor.whiskerRight (resUnit (C := C)) DerivedCategory.Qh) ≪≫
        (Functor.isoWhiskerRight (resPlusCompιIso (C := C)) DerivedCategory.Qh).symm ≪≫
        (Functor.isoWhiskerLeft resPlus
          (DerivedCategory.Plus.QhCompιIsoιCompQh C)).symm).hom.app X :=
  DerivedCategory.Plus.ι.map_preimage _

private lemma ι_map_singleIsoResPlusQh_hom_app_eq (X : C) :
    DerivedCategory.Plus.ι.map ((singleIsoResPlusQh (C := C)).hom.app X) =
      (DerivedCategory.singleFunctorIsoCompQh C 0).hom.app X ≫
        DerivedCategory.Qh.map (resUnit.app X) := by
  let a := (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app X
  let b := (DerivedCategory.singleFunctorIsoCompQh C 0).hom.app X
  let c := DerivedCategory.Qh.map (resUnit.app X)
  let d := DerivedCategory.Qh.map ((resPlusCompιIso (C := C)).inv.app X)
  let e := (DerivedCategory.Plus.QhCompιIsoιCompQh C).inv.app (resPlus.obj X)
  let Y := DerivedCategory.Qh.obj (resH.obj X)
  have ha : a = 𝟙 ((DerivedCategory.singleFunctor C 0).obj X) := rfl
  have hr : (resPlusCompιIso (C := C)).inv.app X = 𝟙 (resH.obj X) := rfl
  have hd : d = 𝟙 Y :=
    (congrArg (fun z => DerivedCategory.Qh.map z) hr).trans
      (DerivedCategory.Qh.map_id (resH.obj X))
  have he : e = 𝟙 Y := rfl
  calc
    DerivedCategory.Plus.ι.map ((singleIsoResPlusQh (C := C)).hom.app X) =
        a ≫ b ≫ c ≫ d ≫ e :=
      (ι_map_singleIsoResPlusQh_hom_app (C := C) X).trans (by rfl)
    _ = b ≫ c ≫ d ≫ e :=
      (congrArg (fun z => z ≫ b ≫ c ≫ d ≫ e) ha).trans (Category.id_comp _)
    _ = b ≫ c ≫ 𝟙 Y ≫ e := congrArg (fun z => b ≫ c ≫ z ≫ e) hd
    _ = b ≫ c ≫ e := congrArg (fun z => b ≫ c ≫ z) (Category.id_comp e)
    _ = b ≫ c ≫ 𝟙 Y := congrArg (fun z => b ≫ c ≫ z) he
    _ = b ≫ c := congrArg (fun z => b ≫ z) (Category.comp_id c)

private lemma rightDerivedPlusIsoRes_hom_app (n : ℤ) (X : C) :
    (rightDerivedPlusIsoRes F n).hom.app X =
      (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map ((singleIsoResPlusQh (C := C)).hom.app X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map ((resDerivedIso F).inv.app X) ≫
          (plusHomologyIso (D := D) n).hom.app
            (F.mapHomotopyCategoryPlus.obj (resPlus.obj X)) := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let Hh := HomotopyCategory.homologyFunctor D (up ℤ) n
  let G := F.mapHomotopyCategory (up ℤ) ⋙ Hh
  let a := H.map (F.rightDerivedFunctorPlus.map
    ((singleIsoResPlusQh (C := C)).hom.app X))
  let b := H.map ((resDerivedIso F).inv.app X)
  let c := (plusHomologyIso (D := D) n).hom.app
    (F.mapHomotopyCategoryPlus.obj (resPlus.obj X))
  let d := Hh.map ((mapPlusCompιIso F).hom.app (resPlus.obj X))
  let e := G.map ((resPlusCompιIso (C := C)).hom.app X)
  let Y := G.obj (resH.obj X)
  have h₄ : (mapPlusCompιIso F).hom.app (resPlus.obj X) =
      𝟙 ((F.mapHomotopyCategory (up ℤ)).obj
        ((HomotopyCategory.Plus.ι C).obj (resPlus.obj X))) := rfl
  have h₅ : (resPlusCompιIso (C := C)).hom.app X = 𝟙 (resH.obj X) := rfl
  have hd : d = 𝟙 Y :=
    (congrArg (fun z => Hh.map z) h₄).trans
      (Hh.map_id ((F.mapHomotopyCategory (up ℤ)).obj
        ((HomotopyCategory.Plus.ι C).obj (resPlus.obj X))))
  have he : e = 𝟙 Y :=
    (congrArg (fun z => G.map z) h₅).trans (G.map_id (resH.obj X))
  have hcomponent : (rightDerivedPlusIsoRes F n).hom.app X =
      a ≫ b ≫ c ≫ d ≫ e := rfl
  calc
    (rightDerivedPlusIsoRes F n).hom.app X = a ≫ b ≫ c ≫ d ≫ e := hcomponent
    _ = a ≫ b ≫ c ≫ 𝟙 Y ≫ e := congrArg (fun z => a ≫ b ≫ c ≫ z ≫ e) hd
    _ = a ≫ b ≫ c ≫ e :=
      congrArg (fun z => a ≫ b ≫ c ≫ z) (Category.id_comp e)
    _ = a ≫ b ≫ c ≫ 𝟙 Y := congrArg (fun z => a ≫ b ≫ c ≫ z) he
    _ = a ≫ b ≫ c := congrArg (fun z => a ≫ b ≫ z) (Category.comp_id c)

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Resolution maps and their compatibility with localization and cohomology. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle
open CategoryTheory CategoryTheory.Limits ComplexShape
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive]

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in
private theorem ι_map_singlePlusToCochainQuotientIso (M : A) :
    (HomotopyCategory.Plus.ι A).map ((singlePlusToCochainQuotientIso (A := A)).hom.app M) =
      (HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M := by
  dsimp only [singlePlusToCochainQuotientIso]
  rw [Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
  exact (Category.comp_id ((HomotopyCategory.Plus.singleFunctorCompιIso A 0).hom.app M ≫
      (HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M)).trans
    (Category.id_comp _)

omit [EnoughInjectives A] in
private theorem resolutionDerivedIso_hom_eq' {M : A} (I : InjectiveResolution M) :
    (resolutionDerivedIso I).hom =
      (singleQhIso (C := A) 0).hom.app M ≫
        DerivedCategory.Plus.Qh.map ((singlePlusToCochainQuotientIso (A := A)).hom.app M) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)) := by
  dsimp only [resolutionDerivedIso]
  simp

omit [EnoughInjectives A] in
private theorem Q_map_resolutionSingleHom {M : A} (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.map (resolutionDerivedIso I).hom ≫
        (DerivedCategory.quotientCompQhIso A).hom.app
          (I.cocomplex.extend ComplexShape.embeddingUpNat) =
      DerivedCategory.Q.map (resolutionSingleHom I) := by
  have h1 : DerivedCategory.Plus.ι.map
      ((singleQhIso (C := A) 0).hom.app M) =
      (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M :=
    by
      let e : DerivedCategory.Plus.singleFunctor A 0 ⋙ DerivedCategory.Plus.ι ≅
          (HomotopyCategory.Plus.singleFunctor A 0 ⋙ DerivedCategory.Plus.Qh) ⋙
            DerivedCategory.Plus.ι := DerivedCategory.singleFunctorIsoCompQh A 0
      have hh := Functor.fullyFaithfulCancelRight_hom_app
        (F := DerivedCategory.Plus.singleFunctor A 0)
        (G := HomotopyCategory.Plus.singleFunctor A 0 ⋙ DerivedCategory.Plus.Qh)
        (H := DerivedCategory.Plus.ι) e M
      exact (congrArg (fun f => DerivedCategory.Plus.ι.map f) hh).trans
        (Functor.map_preimage DerivedCategory.Plus.ι (e.hom.app M))
  have h2 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((singlePlusToCochainQuotientIso (A := A)).hom.app M)) =
      DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) :=
    congrArg (fun u => DerivedCategory.Qh.map u) (ι_map_singlePlusToCochainQuotientIso M)
  have h4 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))) =
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient A (up ℤ)).map (resolutionSingleHom I)) := rfl
  have h3 := DerivedCategory.quotientCompQhIso_hom_naturality (resolutionSingleHom I)
  have key : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app
        ((CochainComplex.singleFunctor A 0).obj M) =
      𝟙 ((DerivedCategory.singleFunctor A 0).obj M) := by
    have e : DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have hq : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M =
        (DerivedCategory.quotientCompQhIso A).inv.app
          ((CochainComplex.singleFunctor A 0).obj M) ≫ 𝟙 _ := rfl
    exact (hq.trans (Category.comp_id _) =≫ _).trans
      ((whisker_eq _ ((e =≫ _).trans (Category.id_comp _))).trans (Iso.inv_hom_id_app _ _))
  rw [resolutionDerivedIso_hom_eq', CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, h1, h2, h4]
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _)) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ h3)) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _).symm) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact (eq_whisker key _).trans (Category.id_comp _)

private def extendMapHomologyIso (K : CochainComplex A ℕ) (n : ℕ) :
    (HomotopyCategory.homologyFunctor B (ComplexShape.up ℕ) n).obj
        ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj
          ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj K)) ≅
      (HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ)).obj
        ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((embeddingUpNat.extendHomotopyFunctor A).obj
            ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj K))) :=
  ((HomotopyCategory.extendHomologyFunctorIso (C := B) embeddingUpNat n (n : ℤ) rfl).app
    ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj
      ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj K))).symm ≪≫
    (HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ)).mapIso
      ((F.mapHomotopyCategoryExtendIso embeddingUpNat).app
        ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj K))

private theorem derivedPlusToStandardObjOfResolution_eq_trans
    {M : A} (I : InjectiveResolution M) (n : ℕ) :
    derivedPlusToStandardObjOfResolution F I n =
      derivedPlusResolutionHomologyIso F I n ≪≫
        extendedHomologyIso F I.cocomplex n ≪≫ (I.isoRightDerivedObj F n).symm := rfl

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The two comparisons with the chosen injective resolution agree. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle
open CategoryTheory CategoryTheory.Limits ComplexShape
variable {A : Type*} {B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

private theorem resolutionDerivedIso_hom_eq (M : A) :
    (resolutionDerivedIso (injectiveResolution M)).hom =
      (singleIsoResPlusQh (C := A)).hom.app M := by
  apply DerivedCategory.Plus.ι.map_injective
  have h1 := Q_map_resolutionSingleHom (injectiveResolution M)
  have hq : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M =
      (DerivedCategory.quotientCompQhIso A).inv.app ((CochainComplex.singleFunctor A 0).obj M) ≫
        𝟙 _ := rfl
  have h3 := DerivedCategory.quotientCompQhIso_hom_naturality (injectiveResolution M).ι'
  have key : DerivedCategory.Plus.ι.map ((singleIsoResPlusQh (C := A)).hom.app M) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app
        ((injectiveResolution M).cocomplex.extend ComplexShape.embeddingUpNat) =
      DerivedCategory.Q.map (resolutionSingleHom (injectiveResolution M)) := by
    have hs : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M ≫
        (DerivedCategory.quotientCompQhIso A).hom.app ((CochainComplex.singleFunctor A 0).obj M) =
        𝟙 _ := (eq_whisker hq _).trans ((eq_whisker (Category.comp_id _) _).trans
          (Iso.inv_hom_id_app _ _))
    refine (eq_whisker (ι_map_singleIsoResPlusQh_hom_app_eq (C := A) M) _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ h3).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker hs _).trans (Category.id_comp _))
  exact (cancel_mono ((DerivedCategory.quotientCompQhIso A).app
    ((injectiveResolution M).cocomplex.extend ComplexShape.embeddingUpNat)).hom).mp
      (h1.trans key.symm)

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in
private theorem homotopyExtendHomologyIso_hom_app (L : CochainComplex B ℕ) (n : ℕ) :
    (HomotopyCategory.extendHomologyFunctorIso (C := B) embeddingUpNat n (n : ℤ) rfl).hom.app
        ((HomotopyCategory.quotient B (up ℕ)).obj L) =
      (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
          (L.extend embeddingUpNat) ≫
        (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫
          (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L := by
  let P : HomotopyCategory B (up ℕ) ⥤ B :=
    embeddingUpNat.extendHomotopyFunctor B ⋙ HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)
  let Q : HomotopyCategory B (up ℕ) ⥤ B := HomotopyCategory.homologyFunctor B (up ℕ) n
  let E : HomotopyCategory.quotient B (up ℕ) ⋙ P ≅
      HomotopyCategory.quotient B (up ℕ) ⋙ Q :=
    (Functor.associator (HomotopyCategory.quotient B (up ℕ))
        (embeddingUpNat.extendHomotopyFunctor B)
        (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (embeddingUpNat.extendHomotopyFunctorFactors B)
        (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)) ≪≫
      Functor.associator (embeddingUpNat.extendFunctor B)
        (HomotopyCategory.quotient B (up ℤ))
        (HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)) ≪≫
      Functor.isoWhiskerLeft (embeddingUpNat.extendFunctor B)
        (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)) ≪≫
      HomologicalComplex.extendHomologyFunctorIso embeddingUpNat n (n : ℤ) rfl ≪≫
      (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).symm
  have hstart :
      (HomotopyCategory.extendHomologyFunctorIso (C := B) embeddingUpNat n (n : ℤ) rfl).hom.app
          ((HomotopyCategory.quotient B (up ℕ)).obj L) =
        (Quotient.natTransLift (homotopic B (up ℕ)) E.hom).app
          ((HomotopyCategory.quotient B (up ℕ)).obj L) := rfl
  have hgetter :
      (Quotient.natTransLift (homotopic B (up ℕ)) E.hom).app
          ((HomotopyCategory.quotient B (up ℕ)).obj L) = E.hom.app L :=
    Quotient.natTransLift_app (homotopic B (up ℕ)) P Q E.hom L
  have hcomponent : E.hom.app L =
      (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
          (L.extend embeddingUpNat) ≫
        (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫
          (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L := by
    let X := (embeddingUpNat.extendHomotopyFunctor B).obj
      ((HomotopyCategory.quotient B (up ℕ)).obj L)
    let H := HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)
    let a := (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
      (L.extend embeddingUpNat)
    let b := (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom
    let c := (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L
    have hmap : H.map (𝟙 X) = 𝟙 (H.obj X) := H.map_id X
    have hraw : E.hom.app L = 𝟙 _ ≫ H.map (𝟙 X) ≫ 𝟙 _ ≫ a ≫ b ≫ c := by
      simp only [E, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
        whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
        Functor.associator_inv_app, HomologicalComplex.extendHomologyFunctorIso_hom_app]
      dsimp only [X, H, a, b, c, ComplexShape.Embedding.extendFunctor,
        Functor.comp_obj]
      rfl
    calc
      E.hom.app L =
          𝟙 (H.obj X) ≫ H.map (𝟙 X) ≫ 𝟙 (H.obj X) ≫ a ≫ b ≫ c := hraw
      _ = 𝟙 (H.obj X) ≫ 𝟙 (H.obj X) ≫ 𝟙 (H.obj X) ≫ a ≫ b ≫ c :=
        congrArg (fun z => 𝟙 (H.obj X) ≫ z ≫ 𝟙 (H.obj X) ≫ a ≫ b ≫ c) hmap
      _ = a ≫ b ≫ c :=
        (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))
      _ = (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).hom.app
          (L.extend embeddingUpNat) ≫
          (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫
          (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L := rfl
  exact hstart.trans (hgetter.trans hcomponent)

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in
private theorem homologyFunctorFactors_inv_extendMapHomologyIso_inv
    (K : CochainComplex A ℕ) (n : ℕ) :
    (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).inv.app
        ((F.mapHomologicalComplex (up ℤ)).obj (K.extend ComplexShape.embeddingUpNat)) ≫
      (extendMapHomologyIso F K n).inv =
    (homologyFunctorObjIso _ (n : ℤ)).hom ≫ (extendedHomologyTailIso F K n).hom ≫
      (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app
        ((F.mapHomologicalComplex (up ℕ)).obj K) := by
  let L : CochainComplex B ℕ := (F.mapHomologicalComplex (up ℕ)).obj K
  let T : CochainComplex B ℤ := (F.mapHomologicalComplex (up ℤ)).obj (K.extend embeddingUpNat)
  let E : L.extend embeddingUpNat ≅ T := mapExtendIso F embeddingUpNat K
  let H := HomotopyCategory.homologyFunctor B (up ℤ) (n : ℤ)
  let a := HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)
  let b := (L.extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom
  let c := (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app L
  let m := H.map ((HomotopyCategory.quotient B (up ℤ)).map E.inv)
  let z := HomologicalComplex.homologyMap E.inv (n : ℤ)
  have he : (F.mapHomotopyCategoryExtendIso embeddingUpNat).app
      ((HomotopyCategory.quotient A (up ℕ)).obj K) =
      (HomotopyCategory.quotient B (up ℤ)).mapIso E := by
    apply Iso.ext
    exact F.mapHomotopyCategoryExtendIso_hom_app embeddingUpNat K
  have hinv : (F.mapHomotopyCategoryExtendIso embeddingUpNat).inv.app
      ((HomotopyCategory.quotient A (up ℕ)).obj K) =
      (HomotopyCategory.quotient B (up ℤ)).map E.inv := congrArg Iso.inv he
  have hstart : (extendMapHomologyIso F K n).inv =
      m ≫ (HomotopyCategory.extendHomologyFunctorIso (C := B)
        embeddingUpNat n (n : ℤ) rfl).hom.app
          ((HomotopyCategory.quotient B (up ℕ)).obj L) := by
    change H.map ((F.mapHomotopyCategoryExtendIso embeddingUpNat).inv.app
        ((HomotopyCategory.quotient A (up ℕ)).obj K)) ≫
        (HomotopyCategory.extendHomologyFunctorIso (C := B)
          embeddingUpNat n (n : ℤ) rfl).hom.app
            ((HomotopyCategory.quotient B (up ℕ)).obj L) = _
    exact congrArg (fun f => H.map f ≫
      (HomotopyCategory.extendHomologyFunctorIso (C := B)
        embeddingUpNat n (n : ℤ) rfl).hom.app
          ((HomotopyCategory.quotient B (up ℕ)).obj L)) hinv
  have hext : (HomotopyCategory.extendHomologyFunctorIso (C := B)
      embeddingUpNat n (n : ℤ) rfl).hom.app
        ((HomotopyCategory.quotient B (up ℕ)).obj L) =
      a.hom.app (L.extend embeddingUpNat) ≫ b ≫ c :=
    homotopyExtendHomologyIso_hom_app L n
  have hcomponent : (extendMapHomologyIso F K n).inv =
      m ≫ a.hom.app (L.extend embeddingUpNat) ≫ b ≫ c :=
    hstart.trans (congrArg (fun f => m ≫ f) hext)
  have hnat : a.inv.app T ≫ m = z ≫ a.inv.app (L.extend embeddingUpNat) := by
    change a.inv.app T ≫
        ((HomotopyCategory.quotient B (up ℤ) ⋙ H).map E.inv) =
      (HomologicalComplex.homologyFunctor B (up ℤ) (n : ℤ)).map E.inv ≫
        a.inv.app (L.extend embeddingUpNat)
    exact (a.inv.naturality E.inv).symm
  have hcancel : a.inv.app (L.extend embeddingUpNat) ≫
      a.hom.app (L.extend embeddingUpNat) ≫ b ≫ c = b ≫ c :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ (b ≫ c))
        (a.inv_hom_id_app (L.extend embeddingUpNat))).trans (Category.id_comp _))
  have htail : (extendedHomologyTailIso F K n).hom = z ≫ b := rfl
  calc
    a.inv.app T ≫ (extendMapHomologyIso F K n).inv =
        a.inv.app T ≫ m ≫ a.hom.app (L.extend embeddingUpNat) ≫ b ≫ c :=
      congrArg (fun f => a.inv.app T ≫ f) hcomponent
    _ = (a.inv.app T ≫ m) ≫
        (a.hom.app (L.extend embeddingUpNat) ≫ b ≫ c) := (Category.assoc _ _ _).symm
    _ = (z ≫ a.inv.app (L.extend embeddingUpNat)) ≫
        (a.hom.app (L.extend embeddingUpNat) ≫ b ≫ c) :=
      congrArg (fun f => f ≫ (a.hom.app (L.extend embeddingUpNat) ≫ b ≫ c)) hnat
    _ = z ≫ (a.inv.app (L.extend embeddingUpNat) ≫
        a.hom.app (L.extend embeddingUpNat) ≫ b ≫ c) := Category.assoc _ _ _
    _ = z ≫ b ≫ c := congrArg (fun f => z ≫ f) hcancel
    _ = (z ≫ b) ≫ c := (Category.assoc _ _ _).symm
    _ = (extendedHomologyTailIso F K n).hom ≫ c :=
      congrArg (fun f => f ≫ c) htail.symm
    _ = (homologyFunctorObjIso T (n : ℤ)).hom ≫
        (extendedHomologyTailIso F K n).hom ≫ c := (Category.id_comp _).symm

omit [HasDerivedCategory A] [HasDerivedCategory B] in
private theorem isoRightDerivedObj_inv_injectiveResolution (M : A) (n : ℕ) :
    ((injectiveResolution M).isoRightDerivedObj F n).inv =
      (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app
        ((F.mapHomologicalComplex (up ℕ)).obj (injectiveResolution M).cocomplex) := by
  let I : InjectiveResolution M := injectiveResolution M
  let Q₀ := HomotopyCategory.quotient A (up ℕ)
  let Q₁ := HomotopyCategory.quotient B (up ℕ)
  let R := F.mapHomotopyCategory (up ℕ)
  let L : CochainComplex B ℕ := (F.mapHomologicalComplex (up ℕ)).obj I.cocomplex
  let H := HomotopyCategory.homologyFunctor B (up ℕ) n
  let a := HomotopyCategory.homologyFunctorFactors B (up ℕ) n
  have e : I.iso.inv = 𝟙 (Q₀.obj I.cocomplex) :=
    HomotopyCategory.eq_of_homotopy _ _ (InjectiveResolution.descIdHomotopy _ _)
  have hfhom : (F.mapHomotopyCategoryFactors (up ℕ)).hom.app I.cocomplex =
      𝟙 (Q₁.obj L) := F.mapHomotopyCategoryFactors_hom_app I.cocomplex
  have hfinv : (F.mapHomotopyCategoryFactors (up ℕ)).inv.app I.cocomplex =
      𝟙 (Q₁.obj L) :=
    (Category.comp_id _).symm.trans
      ((congrArg (fun f => (F.mapHomotopyCategoryFactors (up ℕ)).inv.app I.cocomplex ≫ f)
        hfhom.symm).trans
          ((F.mapHomotopyCategoryFactors (up ℕ)).inv_hom_id_app I.cocomplex))
  have hmap : R.map I.iso.inv = 𝟙 (Q₁.obj L) :=
    (congrArg (fun f : Q₀.obj I.cocomplex ⟶ Q₀.obj I.cocomplex => R.map f) e).trans
      (R.map_id (Q₀.obj I.cocomplex))
  have hi : (I.isoRightDerivedToHomotopyCategoryObj F).inv = 𝟙 (Q₁.obj L) := by
    calc
      (I.isoRightDerivedToHomotopyCategoryObj F).inv =
          (F.mapHomotopyCategoryFactors (up ℕ)).inv.app I.cocomplex ≫ R.map I.iso.inv := rfl
      _ = 𝟙 (Q₁.obj L) ≫ R.map I.iso.inv :=
        congrArg (fun f => f ≫ R.map I.iso.inv) hfinv
      _ = 𝟙 (Q₁.obj L) ≫ 𝟙 (Q₁.obj L) :=
        congrArg (fun f => 𝟙 (Q₁.obj L) ≫ f) hmap
      _ = 𝟙 (Q₁.obj L) := Category.id_comp _
  have hhomology : H.map (I.isoRightDerivedToHomotopyCategoryObj F).inv =
      𝟙 (H.obj (Q₁.obj L)) :=
    (congrArg (fun f : Q₁.obj L ⟶ Q₁.obj L => H.map f) hi).trans
      (H.map_id (Q₁.obj L))
  calc
    ((injectiveResolution M).isoRightDerivedObj F n).inv =
        a.inv.app L ≫ H.map (I.isoRightDerivedToHomotopyCategoryObj F).inv := rfl
    _ = a.inv.app L ≫ 𝟙 (H.obj (Q₁.obj L)) :=
      congrArg (fun f => a.inv.app L ≫ f) hhomology
    _ = a.inv.app L := Category.comp_id _

private theorem rightDerivedIso_inv_app_eq (n : ℕ) (M : A) :
    (rightDerivedIso F n).inv.app M = (derivedPlusToStandardObj F M n).hom := by
  let I : InjectiveResolution M := injectiveResolution M
  let L : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat)
  let H := DerivedCategory.Plus.homologyFunctor B (n : ℤ)
  let G := DerivedCategory.homologyFunctor B (n : ℤ)
  let x := H.map (F.rightDerivedFunctorPlus.map
    ((singleIsoResPlusQh (C := A)).hom.app M))
  let y := H.map ((resDerivedIso F).inv.app M)
  let z := (plusHomologyIso (D := B) (n : ℤ)).hom.app
    (F.mapHomotopyCategoryPlus.obj (resPlus.obj M))
  let t := (extendMapHomologyIso F I.cocomplex n).inv
  let q := (DerivedCategory.quotientCompQhIso B).hom.app L
  let a := (DerivedCategory.homologyFunctorFactors B (n : ℤ)).hom.app L
  let b := (HomotopyCategory.homologyFunctorFactors B (up ℤ) (n : ℤ)).inv.app L
  let c := (homologyFunctorObjIso L (n : ℤ)).hom
  let d := (extendedHomologyTailIso F I.cocomplex n).hom
  let e := (HomotopyCategory.homologyFunctorFactors B (up ℕ) n).inv.app
    ((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex)
  have hstd : (rightDerivedIsoRes F n).app M = extendMapHomologyIso F I.cocomplex n := rfl
  have hstdinv : (rightDerivedIsoRes F n).inv.app M = t := congrArg Iso.inv hstd
  have hleft : (rightDerivedIso F n).inv.app M = (x ≫ y ≫ z) ≫ t :=
    (show (rightDerivedIso F n).inv.app M =
      (rightDerivedPlusIsoRes F n).hom.app M ≫ (rightDerivedIsoRes F n).inv.app M from rfl).trans
      ((congrArg (fun f => f ≫ (rightDerivedIsoRes F n).inv.app M)
        (rightDerivedPlusIsoRes_hom_app F (n : ℤ) M)).trans
          (congrArg (fun f => (x ≫ y ≫ z) ≫ f) hstdinv))
  have hx : x = H.map (F.rightDerivedFunctorPlus.map (resolutionDerivedIso I).hom) :=
    congrArg (fun f => H.map (F.rightDerivedFunctorPlus.map f))
      (resolutionDerivedIso_hom_eq M).symm
  have hunit : (resDerivedIso F).inv.app M =
      CategoryTheory.inv (F.rightDerivedFunctorPlusUnith.app (resPlus.obj M)) :=
    IsIso.eq_inv_of_hom_inv_id ((resDerivedIso F).hom_inv_id_app M)
  have hy : y = H.map (CategoryTheory.inv (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))) :=
    congrArg (fun f => H.map f) hunit
  have hd : (derivedPlusResolutionHomologyIso F I n).hom =
      H.map (F.rightDerivedFunctorPlus.map (resolutionDerivedIso I).hom) ≫
        H.map (CategoryTheory.inv (F.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))) :=
    CategoryTheory.Functor.map_comp _ _ _
  have hhead : x ≫ y = (derivedPlusResolutionHomologyIso F I n).hom :=
    (congrArg (fun f => f ≫ y) hx).trans
      ((congrArg (fun f => H.map
        (F.rightDerivedFunctorPlus.map (resolutionDerivedIso I).hom) ≫ f) hy).trans hd.symm)
  have hz : z = G.map q ≫ a ≫ b := by
    refine ((eq_whisker (CategoryTheory.Functor.map_id _ _) _).trans
      (Category.id_comp _)).trans ?_
    exact DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj (C := B) L (n : ℤ)
  have htail : b ≫ t = c ≫ d ≫ e :=
    homologyFunctorFactors_inv_extendMapHomologyIso_inv F I.cocomplex n
  have hiso : (I.isoRightDerivedObj F n).inv = e :=
    isoRightDerivedObj_inv_injectiveResolution F M n
  have hext : (extendedHomologyIso F I.cocomplex n).hom = G.map q ≫ a ≫ c ≫ d := rfl
  have htarget : (derivedPlusToStandardObj F M n).hom =
      (derivedPlusResolutionHomologyIso F I n).hom ≫
        (extendedHomologyIso F I.cocomplex n).hom ≫ (I.isoRightDerivedObj F n).inv := rfl
  calc
    (rightDerivedIso F n).inv.app M = (x ≫ y ≫ z) ≫ t := hleft
    _ = (x ≫ y) ≫ z ≫ t := by simp only [Category.assoc]
    _ = (derivedPlusResolutionHomologyIso F I n).hom ≫ z ≫ t :=
      congrArg (fun f => f ≫ z ≫ t) hhead
    _ = (derivedPlusResolutionHomologyIso F I n).hom ≫ (G.map q ≫ a ≫ b) ≫ t :=
      congrArg (fun f => (derivedPlusResolutionHomologyIso F I n).hom ≫ f ≫ t) hz
    _ = (derivedPlusResolutionHomologyIso F I n).hom ≫ G.map q ≫ a ≫ (b ≫ t) := by
      simp only [Category.assoc]
    _ = (derivedPlusResolutionHomologyIso F I n).hom ≫ G.map q ≫ a ≫ (c ≫ d ≫ e) :=
      congrArg (fun f => (derivedPlusResolutionHomologyIso F I n).hom ≫ G.map q ≫ a ≫ f) htail
    _ = (derivedPlusResolutionHomologyIso F I n).hom ≫ (G.map q ≫ a ≫ c ≫ d) ≫ e := by
      simp only [Category.assoc]
    _ = (derivedPlusResolutionHomologyIso F I n).hom ≫
        (extendedHomologyIso F I.cocomplex n).hom ≫ e :=
      congrArg (fun f => (derivedPlusResolutionHomologyIso F I n).hom ≫ f ≫ e) hext.symm
    _ = (derivedPlusResolutionHomologyIso F I n).hom ≫
        (extendedHomologyIso F I.cocomplex n).hom ≫ (I.isoRightDerivedObj F n).inv :=
      congrArg (fun f => (derivedPlusResolutionHomologyIso F I n).hom ≫
        (extendedHomologyIso F I.cocomplex n).hom ≫ f) hiso.symm
    _ = (derivedPlusToStandardObj F M n).hom := htarget.symm

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The cochain derived unit factors through the unit on the homotopy category. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private theorem unitApp_public (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K =
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
          F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
            F.rightDerivedFunctorPlus.map
              ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K) := by
  simpa using F.rightDerivedFunctorPlusUnit_app K

private theorem nativeCochainUnit_app (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K =
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
          F.rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K) := by
  rw [unitApp_public]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Compatibility of the derived unit with the injective-resolution comparison. -/

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle
open CategoryTheory CategoryTheory.Limits ComplexShape
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

private def derivedPlusResolutionIso {M : A} (I : InjectiveResolution M) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj M) ≅
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)) :=
  F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))).symm

private def resolutionDerivedComparison {M : A} (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor A 0).obj M)) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat)) :=
  DerivedCategory.Plus.ι.mapIso (derivedPlusResolutionIso F I) ≪≫
    (DerivedCategory.quotientCompQhIso B).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat))

private theorem resolutionDerivedComparison_hom {M : A} (I : InjectiveResolution M) :
    (resolutionDerivedComparison F I).hom =
      DerivedCategory.Plus.ι.map (derivedPlusResolutionIso F I).hom ≫
        (DerivedCategory.quotientCompQhIso B).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (I.cocomplex.extend ComplexShape.embeddingUpNat)) := rfl

private theorem ι_map_unit_comp_resolutionDerivedComparison_hom
    {M : A} (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.map
        (F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := A)).obj M)) ≫
      (resolutionDerivedComparison F I).hom =
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (resolutionSingleHom I)) := by
  let S := (singleCochainPlusFunctor (A := A)).obj M
  let T := resolutionCochainPlus I
  let q := (HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)
  let u := F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient A).obj S)
  let v := F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient A).obj T)
  let r := F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map q)
  let s := DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map q)
  let a := (DerivedCategory.Plus.quotientCompQhIso A).hom.app S
  let b := (resolutionDerivedIso I).hom
  let c := (DerivedCategory.Plus.quotientCompQhIso B).inv.app (F.mapCochainComplexPlus.obj S)
  let L₀ : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (up ℤ)).obj ((CochainComplex.singleFunctor A 0).obj M)
  let L₁ : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat)
  let g : L₀ ⟶ L₁ := (F.mapHomologicalComplex (up ℤ)).map (resolutionSingleHom I)
  have hJ : a ≫ b = DerivedCategory.Plus.Qh.map q := by
    apply DerivedCategory.Plus.ι.map_injective
    have h₁ : DerivedCategory.Plus.ι.map a =
        (DerivedCategory.quotientCompQhIso A).hom.app S.obj :=
      DerivedCategory.Plus.quotientCompQhIso_hom_app_hom A S
    have h₂ : DerivedCategory.Plus.ι.map b ≫
        (DerivedCategory.quotientCompQhIso A).hom.app (I.cocomplex.extend embeddingUpNat) =
        DerivedCategory.Q.map (resolutionSingleHom I) := Q_map_resolutionSingleHom I
    have h₃ : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map q) ≫
        (DerivedCategory.quotientCompQhIso A).hom.app (I.cocomplex.extend embeddingUpNat) =
        (DerivedCategory.quotientCompQhIso A).hom.app S.obj ≫
          DerivedCategory.Q.map (resolutionSingleHom I) := by
      change DerivedCategory.Qh.map
          ((HomotopyCategory.quotient A (up ℤ)).map (resolutionSingleHom I)) ≫
          (DerivedCategory.quotientCompQhIso A).hom.app (I.cocomplex.extend embeddingUpNat) = _
      exact DerivedCategory.quotientCompQhIso_hom_naturality (resolutionSingleHom I)
    exact (DerivedCategory.Plus.ι.map_comp a b).trans
      ((cancel_mono ((DerivedCategory.quotientCompQhIso A).app
        (I.cocomplex.extend embeddingUpNat)).hom).mp
          ((Category.assoc _ _ _).trans
            ((congrArg (fun f => DerivedCategory.Plus.ι.map a ≫ f) h₂).trans
              ((congrArg (fun f => f ≫ DerivedCategory.Q.map (resolutionSingleHom I)) h₁).trans
                h₃.symm))))
  have hn : s ≫ v = u ≫ r := F.rightDerivedFunctorPlusUnith.naturality q
  have hunit : u ≫ r ≫ CategoryTheory.inv v = s := by
    calc
      u ≫ r ≫ CategoryTheory.inv v = (u ≫ r) ≫ CategoryTheory.inv v :=
        (Category.assoc _ _ _).symm
      _ = (s ≫ v) ≫ CategoryTheory.inv v :=
        congrArg (fun f => f ≫ CategoryTheory.inv v) hn.symm
      _ = s ≫ (v ≫ CategoryTheory.inv v) := Category.assoc _ _ _
      _ = s ≫ 𝟙 _ := congrArg (fun f => s ≫ f) (IsIso.hom_inv_id v)
      _ = s := Category.comp_id _
  have hd : (derivedPlusResolutionIso F I).hom =
      F.rightDerivedFunctorPlus.map b ≫ CategoryTheory.inv v := rfl
  have hu : F.rightDerivedFunctorPlusUnit.app S =
      c ≫ u ≫ F.rightDerivedFunctorPlus.map a := nativeCochainUnit_app F S
  have hU : F.rightDerivedFunctorPlusUnit.app S ≫ (derivedPlusResolutionIso F I).hom =
      c ≫ s := by
    calc
      F.rightDerivedFunctorPlusUnit.app S ≫ (derivedPlusResolutionIso F I).hom =
          (c ≫ u ≫ F.rightDerivedFunctorPlus.map a) ≫
            (F.rightDerivedFunctorPlus.map b ≫ CategoryTheory.inv v) :=
        (congrArg (fun f => f ≫ (derivedPlusResolutionIso F I).hom) hu).trans
          (congrArg (fun f => (c ≫ u ≫ F.rightDerivedFunctorPlus.map a) ≫ f) hd)
      _ = c ≫ u ≫ (F.rightDerivedFunctorPlus.map a ≫
          F.rightDerivedFunctorPlus.map b) ≫ CategoryTheory.inv v := by simp only [Category.assoc]
      _ = c ≫ u ≫ F.rightDerivedFunctorPlus.map (a ≫ b) ≫ CategoryTheory.inv v :=
        congrArg (fun f => c ≫ u ≫ f ≫ CategoryTheory.inv v)
          (F.rightDerivedFunctorPlus.map_comp a b).symm
      _ = c ≫ u ≫ r ≫ CategoryTheory.inv v :=
        congrArg (fun f => c ≫ u ≫ F.rightDerivedFunctorPlus.map f ≫ CategoryTheory.inv v) hJ
      _ = c ≫ s := congrArg (fun f => c ≫ f) hunit
  have hfactor : (F.mapHomotopyCategory (up ℤ)).map
      ((HomotopyCategory.quotient A (up ℤ)).map (resolutionSingleHom I)) =
      (HomotopyCategory.quotient B (up ℤ)).map g := by
    let f := (F.mapHomotopyCategory (up ℤ)).map
      ((HomotopyCategory.quotient A (up ℤ)).map (resolutionSingleHom I))
    have hx : f ≫ (F.mapHomotopyCategoryFactors (up ℤ)).hom.app
        (I.cocomplex.extend embeddingUpNat) =
        (F.mapHomotopyCategoryFactors (up ℤ)).hom.app S.obj ≫
          (HomotopyCategory.quotient B (up ℤ)).map g :=
      (F.mapHomotopyCategoryFactors (up ℤ)).hom.naturality (resolutionSingleHom I)
    calc
      f = f ≫ (F.mapHomotopyCategoryFactors (up ℤ)).hom.app
          (I.cocomplex.extend embeddingUpNat) :=
        (Category.comp_id f).symm.trans
          (congrArg (fun z => f ≫ z)
            (F.mapHomotopyCategoryFactors_hom_app (I.cocomplex.extend embeddingUpNat)).symm)
      _ = (F.mapHomotopyCategoryFactors (up ℤ)).hom.app S.obj ≫
          (HomotopyCategory.quotient B (up ℤ)).map g := hx
      _ = (HomotopyCategory.quotient B (up ℤ)).map g :=
        (congrArg (fun z => z ≫ (HomotopyCategory.quotient B (up ℤ)).map g)
          (F.mapHomotopyCategoryFactors_hom_app S.obj)).trans (Category.id_comp _)
  have hmap : DerivedCategory.Plus.ι.map s =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map g) :=
    (show DerivedCategory.Plus.ι.map s = DerivedCategory.Qh.map
      ((F.mapHomotopyCategory (up ℤ)).map
        ((HomotopyCategory.quotient A (up ℤ)).map (resolutionSingleHom I))) from rfl).trans
      (congrArg (fun f => DerivedCategory.Qh.map f) hfactor)
  have hc : DerivedCategory.Plus.ι.map c =
      (DerivedCategory.quotientCompQhIso B).inv.app L₀ :=
    DerivedCategory.Plus.quotientCompQhIso_inv_app_hom B (F.mapCochainComplexPlus.obj S)
  have hN : DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map g) ≫
      (DerivedCategory.quotientCompQhIso B).hom.app L₁ =
      (DerivedCategory.quotientCompQhIso B).hom.app L₀ ≫ DerivedCategory.Q.map g :=
    DerivedCategory.quotientCompQhIso_hom_naturality g
  calc
    DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlusUnit.app S) ≫
        (resolutionDerivedComparison F I).hom =
        (DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlusUnit.app S) ≫
          DerivedCategory.Plus.ι.map (derivedPlusResolutionIso F I).hom) ≫
            (DerivedCategory.quotientCompQhIso B).hom.app L₁ :=
      (congrArg (fun f => DerivedCategory.Plus.ι.map
        (F.rightDerivedFunctorPlusUnit.app S) ≫ f) (resolutionDerivedComparison_hom F I)).trans
          (Category.assoc _ _ _).symm
    _ = DerivedCategory.Plus.ι.map
        (F.rightDerivedFunctorPlusUnit.app S ≫ (derivedPlusResolutionIso F I).hom) ≫
          (DerivedCategory.quotientCompQhIso B).hom.app L₁ :=
      congrArg (fun f => f ≫ (DerivedCategory.quotientCompQhIso B).hom.app L₁)
        (DerivedCategory.Plus.ι.map_comp _ _).symm
    _ = DerivedCategory.Plus.ι.map (c ≫ s) ≫
        (DerivedCategory.quotientCompQhIso B).hom.app L₁ :=
      congrArg (fun f => DerivedCategory.Plus.ι.map f ≫
        (DerivedCategory.quotientCompQhIso B).hom.app L₁) hU
    _ = ((DerivedCategory.quotientCompQhIso B).inv.app L₀ ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map g)) ≫
          (DerivedCategory.quotientCompQhIso B).hom.app L₁ :=
      (congrArg (fun f => f ≫ (DerivedCategory.quotientCompQhIso B).hom.app L₁)
        (DerivedCategory.Plus.ι.map_comp c s)).trans
          ((congrArg (fun f => (f ≫ DerivedCategory.Plus.ι.map s) ≫
            (DerivedCategory.quotientCompQhIso B).hom.app L₁) hc).trans
              (congrArg (fun f => ((DerivedCategory.quotientCompQhIso B).inv.app L₀ ≫ f) ≫
                (DerivedCategory.quotientCompQhIso B).hom.app L₁) hmap))
    _ = (DerivedCategory.quotientCompQhIso B).inv.app L₀ ≫
        (DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map g) ≫
          (DerivedCategory.quotientCompQhIso B).hom.app L₁) := Category.assoc _ _ _
    _ = (DerivedCategory.quotientCompQhIso B).inv.app L₀ ≫
        ((DerivedCategory.quotientCompQhIso B).hom.app L₀ ≫ DerivedCategory.Q.map g) :=
      congrArg (fun f => (DerivedCategory.quotientCompQhIso B).inv.app L₀ ≫ f) hN
    _ = DerivedCategory.Q.map g :=
      Iso.inv_hom_id_assoc ((DerivedCategory.quotientCompQhIso B).app L₀) (DerivedCategory.Q.map g)

/-- The coefficient object maps into the cycles of its mapped degree-zero singleton. -/
def singleCyclesHom (M : A) :
    F.obj M ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor A 0).obj M)).cycles 0 :=
  HomologicalComplex.liftCycles _
    (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv) 1 (by simp) (by simp)

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in
@[reassoc (attr := simp)]
theorem singleCyclesHom_iCycles (M : A) :
    singleCyclesHom F M ≫ HomologicalComplex.iCycles _ 0 =
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in
private theorem map_resolutionSingleHom_f_zero (M : A) (I : InjectiveResolution M) :
    F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (resolutionSingleHom I) ≫
          (derivedMapExtendIso F ComplexShape.embeddingUpNat I.cocomplex).hom).f 0 ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom =
      F.map (I.ι.f 0) := by
  have hf : ComplexShape.embeddingUpNat.f 0 = 0 := rfl
  let T : CochainComplex B ℤ := (F.mapHomologicalComplex (up ℤ)).obj
    (I.cocomplex.extend embeddingUpNat)
  let L : CochainComplex B ℕ := (F.mapHomologicalComplex (up ℕ)).obj I.cocomplex
  let g : (F.mapHomologicalComplex (up ℤ)).obj
      ((CochainComplex.singleFunctor A 0).obj M) ⟶ T :=
    (F.mapHomologicalComplex (up ℤ)).map (resolutionSingleHom I)
  let d : T ⟶ L.extend embeddingUpNat :=
    ((F.mapHomologicalComplexExtendIso embeddingUpNat).app I.cocomplex).inv
  have hι : (resolutionSingleHom I).f 0 ≫
      (I.cocomplex.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom =
    (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom ≫ I.ι.f 0 := by
    dsimp only [resolutionSingleHom]
    rw [HomologicalComplex.comp_f,
      HomologicalComplex.extendSingleIso_inv_f _ _ _ _ hf,
      HomologicalComplex.extendMap_f _ _ hf]
    have hNat : (HomologicalComplex.singleObjXSelf (up ℕ) 0 M).inv = 𝟙 M := rfl
    dsimp only [CochainComplex.single₀, CochainComplex.singleFunctor,
      HomologicalComplex.single]
    simp only [hNat, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hraw : (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      (resolutionSingleHom I).f 0 ≫
      (I.cocomplex.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom = I.ι.f 0 := by
    have h := congrArg (fun z => (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫ z) hι
    have hcancel := Iso.inv_hom_id_assoc (HomologicalComplex.singleObjXSelf (up ℤ) 0 M)
      (I.ι.f 0)
    exact h.trans hcancel
  have hd : d.f 0 ≫ (L.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom =
      F.map (I.cocomplex.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom :=
    mapExtendIso_inv_f_eq F embeddingUpNat I.cocomplex 0 0 hf
  change F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      (g ≫ d).f 0 ≫ (L.extendXIso embeddingUpNat (i := 0) (i' := 0) hf).hom = _
  rw [HomologicalComplex.comp_f, Category.assoc, hd]
  have hg : g.f 0 = F.map ((resolutionSingleHom I).f 0) := rfl
  have hmap := congrArg F.map hraw
  have hchart : F.map ((HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      (resolutionSingleHom I).f 0 ≫ (I.cocomplex.extendXIso embeddingUpNat hf).hom) =
    F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      F.map ((resolutionSingleHom I).f 0) ≫
        F.map (I.cocomplex.extendXIso embeddingUpNat hf).hom := by
    simp only [CategoryTheory.Functor.map_comp]
  exact (congrArg (fun z => F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
    z ≫ F.map (I.cocomplex.extendXIso embeddingUpNat hf).hom) hg).trans
      (hchart.symm.trans hmap)

omit [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B] in
private theorem toRightDerivedZero'_eq (M : A) (I : InjectiveResolution M) :
    I.toRightDerivedZero' F =
      singleCyclesHom F M ≫ HomologicalComplex.cyclesMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (resolutionSingleHom I) ≫
          (derivedMapExtendIso F ComplexShape.embeddingUpNat I.cocomplex).hom) 0 ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendCyclesIso
          ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom := by
  let L : CochainComplex B ℕ := (F.mapHomologicalComplex (up ℕ)).obj I.cocomplex
  let S : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (up ℤ)).obj ((CochainComplex.singleFunctor A 0).obj M)
  let f : S ⟶ L.extend embeddingUpNat :=
    (F.mapHomologicalComplex (up ℤ)).map (resolutionSingleHom I) ≫
      (derivedMapExtendIso F embeddingUpNat I.cocomplex).hom
  let e := L.extendCyclesIso embeddingUpNat (j := 0) (j' := 0) rfl
  let x := L.extendXIso embeddingUpNat (i := 0) (i' := 0) rfl
  have he : e.hom ≫ L.iCycles 0 =
      (L.extend embeddingUpNat).iCycles 0 ≫ x.hom :=
    HomologicalComplex.extendCyclesIso_hom_iCycles L embeddingUpNat (j := 0) (j' := 0) rfl
  have hf : HomologicalComplex.cyclesMap f 0 ≫ (L.extend embeddingUpNat).iCycles 0 =
      S.iCycles 0 ≫ f.f 0 := HomologicalComplex.cyclesMap_i f 0
  have hs : singleCyclesHom F M ≫ S.iCycles 0 =
      F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv := singleCyclesHom_iCycles F M
  have h₀ : F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫
      f.f 0 ≫ x.hom = F.map (I.ι.f 0) := map_resolutionSingleHom_f_zero F M I
  apply (cancel_mono (L.iCycles 0)).mp
  calc
    I.toRightDerivedZero' F ≫ L.iCycles 0 = F.map (I.ι.f 0) :=
      I.toRightDerivedZero'_comp_iCycles F
    _ = F.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv ≫ f.f 0 ≫ x.hom := h₀.symm
    _ = (singleCyclesHom F M ≫ S.iCycles 0) ≫ f.f 0 ≫ x.hom :=
      congrArg (fun z => z ≫ f.f 0 ≫ x.hom) hs.symm
    _ = singleCyclesHom F M ≫ (S.iCycles 0 ≫ f.f 0) ≫ x.hom := by
      simp only [Category.assoc]
    _ = singleCyclesHom F M ≫
        (HomologicalComplex.cyclesMap f 0 ≫ (L.extend embeddingUpNat).iCycles 0) ≫ x.hom :=
      congrArg (fun z => singleCyclesHom F M ≫ z ≫ x.hom) hf.symm
    _ = singleCyclesHom F M ≫ HomologicalComplex.cyclesMap f 0 ≫
        ((L.extend embeddingUpNat).iCycles 0 ≫ x.hom) := by simp only [Category.assoc]
    _ = singleCyclesHom F M ≫ HomologicalComplex.cyclesMap f 0 ≫ (e.hom ≫ L.iCycles 0) :=
      congrArg (fun z => singleCyclesHom F M ≫ HomologicalComplex.cyclesMap f 0 ≫ z) he.symm
    _ = (singleCyclesHom F M ≫ HomologicalComplex.cyclesMap f 0 ≫ e.hom) ≫ L.iCycles 0 := by
      simp only [Category.assoc]

private theorem toRightDerivedZero_comp_computedComparison_inv (M : A) :
    F.toRightDerivedZero.app M ≫ (derivedPlusToStandardObj F M 0).inv =
      singleCyclesHom F M ≫ HomologicalComplex.homologyπ _ 0 ≫
        (DerivedCategory.homologyFunctorFactors B 0).inv.app _ ≫
        (DerivedCategory.Plus.homologyFunctor B 0).map
          (F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := A)).obj M)) := by
  let I := injectiveResolution M
  have e₀ : (derivedPlusToStandardObj F M 0).inv =
      (derivedPlusToStandardObjOfResolution F I 0).inv :=
    rfl
  let g : (F.mapHomologicalComplex (up ℤ)).obj
      ((CochainComplex.singleFunctor A 0).obj M) ⟶
        (F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat) :=
    (F.mapHomologicalComplex (up ℤ)).map (resolutionSingleHom I)
  let d : (F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat) ⟶
      ((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extend embeddingUpNat :=
    (derivedMapExtendIso F embeddingUpNat I.cocomplex).hom
  have k₁ := congrArg (DerivedCategory.homologyFunctor B 0).map
    (ι_map_unit_comp_resolutionDerivedComparison_hom F I)
  rw [resolutionDerivedComparison_hom F I] at k₁
  have k₂ : (DerivedCategory.homologyFunctorFactors B 0).inv.app _ ≫
      (DerivedCategory.homologyFunctor B 0).map (DerivedCategory.Q.map g) ≫
        (DerivedCategory.homologyFunctorFactors B 0).hom.app _ =
      HomologicalComplex.homologyMap g 0 := by
    rw [← Functor.comp_map, (DerivedCategory.homologyFunctorFactors B 0).hom.naturality,
      Iso.inv_hom_id_app_assoc]
    rfl
  have k₃ : HomologicalComplex.homologyπ _ 0 ≫ HomologicalComplex.homologyMap g 0 ≫
      HomologicalComplex.homologyMap d 0 ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
          ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom =
      HomologicalComplex.cyclesMap (g ≫ d) 0 ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendCyclesIso
          ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom ≫
        HomologicalComplex.homologyπ _ 0 := by
    have hx := HomologicalComplex.homologyπ_extendHomologyIso_hom
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ComplexShape.embeddingUpNat
        (j := 0) (j' := 0) rfl
    have hg := HomologicalComplex.homologyπ_naturality g 0
    have hd := HomologicalComplex.homologyπ_naturality d 0
    have hm := HomologicalComplex.cyclesMap_comp g d 0
    have hfirst := congrArg (fun z => z ≫ HomologicalComplex.homologyMap d 0 ≫
      (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
        embeddingUpNat (j := 0) (j' := 0) rfl).hom) hg
    have hsecond := congrArg (fun z => HomologicalComplex.cyclesMap g 0 ≫ z ≫
      (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
        embeddingUpNat (j := 0) (j' := 0) rfl).hom) hd
    have hthird := congrArg (fun z => z ≫
      ((((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extend embeddingUpNat).homologyπ 0 ≫
        (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
          embeddingUpNat (j := 0) (j' := 0) rfl).hom)) hm.symm
    have hfourth := congrArg (fun z => HomologicalComplex.cyclesMap (g ≫ d) 0 ≫ z) hx
    calc
      _ = HomologicalComplex.cyclesMap g 0 ≫
          ((F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat)).homologyπ 0 ≫
            HomologicalComplex.homologyMap d 0 ≫
              (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
                embeddingUpNat (j := 0) (j' := 0) rfl).hom := by
        simpa only [Category.assoc] using hfirst
      _ = (HomologicalComplex.cyclesMap g 0 ≫ HomologicalComplex.cyclesMap d 0) ≫
          ((((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extend embeddingUpNat).homologyπ 0 ≫
            (((F.mapHomologicalComplex (up ℕ)).obj I.cocomplex).extendHomologyIso
              embeddingUpNat (j := 0) (j' := 0) rfl).hom) := by
        simpa only [Category.assoc] using hsecond
      _ = _ := by simpa only [Category.assoc] using hthird.trans hfourth
  have k₄ := (toRightDerivedZero'_eq F M I).symm
  let S : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (up ℤ)).obj ((CochainComplex.singleFunctor A 0).obj M)
  let T : CochainComplex B ℤ :=
    (F.mapHomologicalComplex (up ℤ)).obj (I.cocomplex.extend embeddingUpNat)
  let L : CochainComplex B ℕ := (F.mapHomologicalComplex (up ℕ)).obj I.cocomplex
  let H := DerivedCategory.homologyFunctor B 0
  let a := DerivedCategory.homologyFunctorFactors B 0
  let u := F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := A)).obj M)
  let U := DerivedCategory.Plus.ι.map u
  let V := DerivedCategory.Plus.ι.map (derivedPlusResolutionIso F I).hom
  let q := (DerivedCategory.quotientCompQhIso B).hom.app T
  let b := L.extendHomologyIso embeddingUpNat (j := 0) (j' := 0) rfl
  let Z := singleCyclesHom F M ≫ S.homologyπ 0 ≫ a.inv.app S ≫
    (DerivedCategory.Plus.homologyFunctor B 0).map u
  have hunitH : (DerivedCategory.Plus.homologyFunctor B 0).map u = H.map U := rfl
  have hresH : (derivedPlusResolutionHomologyIso F I 0).hom = H.map V := rfl
  have hextH : (extendedHomologyIso F I.cocomplex 0).hom =
      H.map q ≫ a.hom.app T ≫ HomologicalComplex.homologyMap d 0 ≫ b.hom := by
    change H.map q ≫ a.hom.app T ≫
        (𝟙 (T.homology 0) ≫ HomologicalComplex.homologyMap d 0 ≫ b.hom) =
      H.map q ≫ a.hom.app T ≫ HomologicalComplex.homologyMap d 0 ≫ b.hom
    exact congrArg (fun f => H.map q ≫ a.hom.app T ≫ f) (Category.id_comp _)
  have hmaps : H.map U ≫ H.map V ≫ H.map q = H.map (DerivedCategory.Q.map g) :=
    (congrArg (fun f => H.map U ≫ f) (H.map_comp V q).symm).trans
      ((H.map_comp U (V ≫ q)).symm.trans k₁)
  have hZ : Z = singleCyclesHom F M ≫ S.homologyπ 0 ≫ a.inv.app S ≫ H.map U :=
    congrArg (fun f => singleCyclesHom F M ≫ S.homologyπ 0 ≫ a.inv.app S ≫ f) hunitH
  have hkey : Z ≫ (derivedPlusResolutionHomologyIso F I 0).hom ≫
      (extendedHomologyIso F I.cocomplex 0).hom = I.toRightDerivedZero' F ≫ L.homologyπ 0 := by
    calc
      Z ≫ (derivedPlusResolutionHomologyIso F I 0).hom ≫
          (extendedHomologyIso F I.cocomplex 0).hom =
          (singleCyclesHom F M ≫ S.homologyπ 0 ≫ a.inv.app S ≫ H.map U) ≫
            H.map V ≫ (H.map q ≫ a.hom.app T ≫ HomologicalComplex.homologyMap d 0 ≫ b.hom) :=
        (congrArg (fun f => f ≫ (derivedPlusResolutionHomologyIso F I 0).hom ≫
          (extendedHomologyIso F I.cocomplex 0).hom) hZ).trans
            ((congrArg (fun f => (singleCyclesHom F M ≫ S.homologyπ 0 ≫
              a.inv.app S ≫ H.map U) ≫ f ≫ (extendedHomologyIso F I.cocomplex 0).hom) hresH).trans
                (congrArg (fun f => (singleCyclesHom F M ≫ S.homologyπ 0 ≫
                  a.inv.app S ≫ H.map U) ≫ H.map V ≫ f) hextH))
      _ = singleCyclesHom F M ≫ S.homologyπ 0 ≫ a.inv.app S ≫
          (H.map U ≫ H.map V ≫ H.map q) ≫ a.hom.app T ≫
            HomologicalComplex.homologyMap d 0 ≫ b.hom := by simp only [Category.assoc]
      _ = singleCyclesHom F M ≫ S.homologyπ 0 ≫ a.inv.app S ≫
          H.map (DerivedCategory.Q.map g) ≫ a.hom.app T ≫
            HomologicalComplex.homologyMap d 0 ≫ b.hom :=
        congrArg (fun f => singleCyclesHom F M ≫ S.homologyπ 0 ≫ a.inv.app S ≫
          f ≫ a.hom.app T ≫ HomologicalComplex.homologyMap d 0 ≫ b.hom) hmaps
      _ = singleCyclesHom F M ≫ S.homologyπ 0 ≫
          (a.inv.app S ≫ H.map (DerivedCategory.Q.map g) ≫ a.hom.app T) ≫
            HomologicalComplex.homologyMap d 0 ≫ b.hom := by simp only [Category.assoc]
      _ = singleCyclesHom F M ≫ S.homologyπ 0 ≫ HomologicalComplex.homologyMap g 0 ≫
          HomologicalComplex.homologyMap d 0 ≫ b.hom :=
        congrArg (fun f => singleCyclesHom F M ≫ S.homologyπ 0 ≫ f ≫
          HomologicalComplex.homologyMap d 0 ≫ b.hom) k₂
      _ = singleCyclesHom F M ≫ (S.homologyπ 0 ≫ HomologicalComplex.homologyMap g 0 ≫
          HomologicalComplex.homologyMap d 0 ≫ b.hom) := by simp only [Category.assoc]
      _ = singleCyclesHom F M ≫ HomologicalComplex.cyclesMap (g ≫ d) 0 ≫
          (L.extendCyclesIso embeddingUpNat (j := 0) (j' := 0) rfl).hom ≫ L.homologyπ 0 :=
        congrArg (fun f => singleCyclesHom F M ≫ f) k₃
      _ = (singleCyclesHom F M ≫ HomologicalComplex.cyclesMap (g ≫ d) 0 ≫
          (L.extendCyclesIso embeddingUpNat (j := 0) (j' := 0) rfl).hom) ≫ L.homologyπ 0 := by
        simp only [Category.assoc]
      _ = I.toRightDerivedZero' F ≫ L.homologyπ 0 :=
        congrArg (fun f => f ≫ L.homologyπ 0) k₄
  let E := derivedPlusToStandardObj F M 0
  have hE : E.hom = (derivedPlusResolutionHomologyIso F I 0).hom ≫
      (extendedHomologyIso F I.cocomplex 0).hom ≫ (I.isoRightDerivedObj F 0).inv := rfl
  have hπ : (CochainComplex.isoHomologyπ₀ L).hom = L.homologyπ 0 := rfl
  have hzero : F.toRightDerivedZero.app M =
      I.toRightDerivedZero' F ≫ L.homologyπ 0 ≫ (I.isoRightDerivedObj F 0).inv :=
    (I.toRightDerivedZero_eq F).trans
      (congrArg (fun f => I.toRightDerivedZero' F ≫ f ≫ (I.isoRightDerivedObj F 0).inv) hπ)
  have hright : Z ≫ E.hom = F.toRightDerivedZero.app M := by
    calc
      Z ≫ E.hom = (Z ≫ (derivedPlusResolutionHomologyIso F I 0).hom ≫
          (extendedHomologyIso F I.cocomplex 0).hom) ≫ (I.isoRightDerivedObj F 0).inv := by
        rw [hE]
        simp only [Category.assoc]
      _ = (I.toRightDerivedZero' F ≫ L.homologyπ 0) ≫ (I.isoRightDerivedObj F 0).inv :=
        congrArg (fun f => f ≫ (I.isoRightDerivedObj F 0).inv) hkey
      _ = I.toRightDerivedZero' F ≫ L.homologyπ 0 ≫ (I.isoRightDerivedObj F 0).inv :=
        Category.assoc _ _ _
      _ = F.toRightDerivedZero.app M := hzero.symm
  change F.toRightDerivedZero.app M ≫ E.inv = Z
  apply (cancel_mono E.hom).mp
  calc
    (F.toRightDerivedZero.app M ≫ E.inv) ≫ E.hom = F.toRightDerivedZero.app M :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun f => F.toRightDerivedZero.app M ≫ f) E.inv_hom_id).trans
          (Category.comp_id _))
    _ = Z ≫ E.hom := hright.symm

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The degree-zero representative and its class in cohomology. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]

private theorem singleCyclesHom_comp_homologyπ_eq (M : C) :
    singleCyclesHom F M ≫ HomologicalComplex.homologyπ
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor C 0).obj M)) 0 =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj M)).inv ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M)
          0 := by
  let K : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.singleFunctor C 0).obj M)
  let S : CochainComplex D ℤ := (CochainComplex.singleFunctor D 0).obj (F.obj M)
  let f : S ⟶ K :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M
  have hcycles :
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 (F.obj M)).inv ≫
          HomologicalComplex.cyclesMap f 0 = singleCyclesHom F M := by
    apply (cancel_mono (HomologicalComplex.iCycles K 0)).1
    have hf := HomologicalComplex.cyclesMap_i f 0
    rw [Category.assoc, hf]
    have hs : (HomologicalComplex.singleObjCyclesSelfIso (up ℤ) 0 (F.obj M)).inv ≫
        HomologicalComplex.iCycles S 0 =
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (F.obj M)).inv :=
        HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles (c := up ℤ) (j := 0) (A := F.obj M)
    rw [← Category.assoc, hs, singleCyclesHom_iCycles]
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj M)).inv ≫
        f.f 0 = F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Iso.inv_hom_id_assoc]
  have hπ : S.homologyπ 0 ≫ HomologicalComplex.homologyMap f 0 =
      HomologicalComplex.cyclesMap f 0 ≫ K.homologyπ 0 :=
    HomologicalComplex.homologyπ_naturality f 0
  rw [← hcycles, Category.assoc, ← hπ,
    ← Category.assoc, HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Degree-zero cohomology of singleton and quotient comparison maps. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private def actualSingleDerivedUnit (n : ℤ) (M : C) :
    (DerivedCategory.Plus.singleFunctor D n).obj (F.obj M) ⟶
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj M) :=
  (mapSingleQhIso F n).inv.app M ≫
    F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C n).obj M) ≫
      F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) n).inv.app M)

omit [EnoughInjectives C] [HasDerivedCategory C] in
private theorem singleUnitSourceIso_inv_app (n : ℤ) (M : C) :
    (singleUnitSourceIso F n).inv.app M =
      (singleHomologyIso (D := D) n).inv.app (F.obj M) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map ((mapSingleQhIso F n).inv.app M) := by
  simp only [singleUnitSourceIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_inv_app,
    Category.id_comp, Category.comp_id]

private theorem singleUnitTargetIso_hom_app (n : ℤ) (M : C) :
    (singleUnitTargetIso F n).hom.app M =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) n).inv.app M)) := by
  simp only [singleUnitTargetIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

private theorem singleUnit_app_closedForm (n : ℤ) (M : C) :
    (singleUnit F n).app M =
      (singleHomologyIso (D := D) n).inv.app (F.obj M) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (actualSingleDerivedUnit F n M) := by
  have hcomponent : (singleUnit F n).app M =
      (singleUnitSourceIso F n).inv.app M ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlusUnith.app
            ((HomotopyCategory.Plus.singleFunctor C n).obj M)) ≫
        (singleUnitTargetIso F n).hom.app M := by
    dsimp only [singleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
  refine hcomponent.trans ?_
  rw [singleUnitSourceIso_inv_app, singleUnitTargetIso_hom_app,
    actualSingleDerivedUnit]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The singleton comparison and its cochain presentation have the same homology projection. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

private theorem singleHomologyIso_hom_app_cochain (M : D) :
    (singleHomologyIso (D := D) 0).hom.app M =
      (DerivedCategory.homologyFunctorFactors D 0).hom.app
          ((CochainComplex.singleFunctor D 0).obj M) ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom := by
  simp only [DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso,
    DerivedCategory.singleFunctorCompHomologyFunctorIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    HomologicalComplex.homologyFunctorSingleIso_hom_app]
  simp only [DerivedCategory.singleFunctorsPostcompQIso,
    CategoryTheory.Functor.mapIso_hom, Iso.refl_hom, NatTrans.id_app,
    CategoryTheory.Functor.map_id]
  dsimp only [CochainComplex.singleFunctor, Functor.comp_obj]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans rfl)

private theorem singleHomologyIso_inv_app_cochain (M : D) :
    (singleHomologyIso (D := D) 0).inv.app M =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).inv ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app
          ((CochainComplex.singleFunctor D 0).obj M) := by
  have he : (singleHomologyIso (D := D) 0).app M =
      (DerivedCategory.homologyFunctorFactors D 0).app
          ((CochainComplex.singleFunctor D 0).obj M) ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M :=
    Iso.ext (singleHomologyIso_hom_app_cochain M)
  exact congrArg Iso.inv he

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- Components of the singleton comparison after passage to quotient categories. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

omit [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D] in
private theorem nativeMapHomotopyFactors_inv_app (K : HomologicalComplex C (ComplexShape.up ℤ)) :
    (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K =
      𝟙 ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  rfl

omit [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D] in
private theorem mapHomotopySingleIso_inv_app_eq (M : C) :
    (mapHomotopySingleIso F 0).inv.app M =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M) := by
  have hD : (HomotopyCategory.singleFunctorPostcompQuotientIso D 0).hom.app (F.obj M) =
      𝟙 ((HomotopyCategory.singleFunctor D 0).obj (F.obj M)) := rfl
  have hC : (HomotopyCategory.singleFunctorPostcompQuotientIso C 0).inv.app M =
      𝟙 ((HomotopyCategory.singleFunctor C 0).obj M) := rfl
  have hcomponent : (mapHomotopySingleIso F 0).inv.app M =
      (HomotopyCategory.singleFunctorPostcompQuotientIso D 0).hom.app (F.obj M) ≫
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M) ≫
        (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
          ((CochainComplex.singleFunctor C 0).obj M) ≫
        (F.mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((HomotopyCategory.singleFunctorPostcompQuotientIso C 0).inv.app M) := by
    simp only [mapHomotopySingleIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, whiskerRight_app,
      whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, Category.assoc]
  let q := (HomotopyCategory.quotient D (up ℤ)).map
    ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) 0).inv.app M)
  let a := (HomotopyCategory.singleFunctorPostcompQuotientIso D 0).hom.app (F.obj M)
  let b := (F.mapHomotopyCategoryFactors (up ℤ)).inv.app
    ((CochainComplex.singleFunctor C 0).obj M)
  let c := (F.mapHomotopyCategory (up ℤ)).map
    ((HomotopyCategory.singleFunctorPostcompQuotientIso C 0).inv.app M)
  let Y := (HomotopyCategory.quotient D (up ℤ)).obj
    ((F.mapHomologicalComplex (up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj M))
  have hb : b = 𝟙 Y :=
    nativeMapHomotopyFactors_inv_app F ((CochainComplex.singleFunctor C 0).obj M)
  have hc : c = 𝟙 Y :=
    (congrArg (fun f => (F.mapHomotopyCategory (up ℤ)).map f) hC).trans
      ((F.mapHomotopyCategory (up ℤ)).map_id ((HomotopyCategory.singleFunctor C 0).obj M))
  calc
    (mapHomotopySingleIso F 0).inv.app M = a ≫ q ≫ b ≫ c := hcomponent
    _ = q ≫ b ≫ c := (congrArg (fun f => f ≫ q ≫ b ≫ c) hD).trans (Category.id_comp _)
    _ = q ≫ 𝟙 Y ≫ c := congrArg (fun f => q ≫ f ≫ c) hb
    _ = q ≫ c := congrArg (fun f => q ≫ f) (Category.id_comp c)
    _ = q ≫ 𝟙 Y := congrArg (fun f => q ≫ f) hc
    _ = q := Category.comp_id _

omit [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D] in
private theorem ι_map_mapHomotopyPlusSingleIso_inv_app_eq (M : C) :
    (HomotopyCategory.Plus.ι D).map ((mapHomotopyPlusSingleIso F 0).inv.app M) =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M) := by
  let P := HomotopyCategory.Plus.singleFunctor C 0
  let R := F.mapHomotopyCategory (up ℤ)
  let a := (HomotopyCategory.Plus.singleFunctorCompιIso D 0).hom.app (F.obj M)
  let b := (mapHomotopySingleIso F 0).inv.app M
  let c := R.map ((HomotopyCategory.Plus.singleFunctorCompιIso C 0).inv.app M)
  let d := F.mapHomotopyCategoryPlusCompι.inv.app (P.obj M)
  let Y := R.obj ((HomotopyCategory.Plus.ι C).obj (P.obj M))
  have hcomponent : (HomotopyCategory.Plus.ι D).map
      ((mapHomotopyPlusSingleIso F 0).inv.app M) = a ≫ b ≫ c ≫ d := by
    rw [mapHomotopyPlusSingleIso, Functor.fullyFaithfulCancelRight_inv_app, Functor.map_preimage]
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
      whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]
  have ha : a = 𝟙 ((HomotopyCategory.singleFunctor D 0).obj (F.obj M)) := rfl
  have hs : (HomotopyCategory.Plus.singleFunctorCompιIso C 0).inv.app M =
      𝟙 ((HomotopyCategory.Plus.ι C).obj (P.obj M)) := rfl
  have hc : c = 𝟙 Y :=
    (congrArg (fun f => R.map f) hs).trans
      (R.map_id ((HomotopyCategory.Plus.ι C).obj (P.obj M)))
  have hd : d = 𝟙 Y := rfl
  calc
    (HomotopyCategory.Plus.ι D).map ((mapHomotopyPlusSingleIso F 0).inv.app M) =
        a ≫ b ≫ c ≫ d := hcomponent
    _ = b ≫ c ≫ d := (congrArg (fun f => f ≫ b ≫ c ≫ d) ha).trans (Category.id_comp _)
    _ = b ≫ 𝟙 Y ≫ d := congrArg (fun f => b ≫ f ≫ d) hc
    _ = b ≫ d := congrArg (fun f => b ≫ f) (Category.id_comp d)
    _ = b ≫ 𝟙 Y := congrArg (fun f => b ≫ f) hd
    _ = b := Category.comp_id _
    _ = (HomotopyCategory.quotient D (up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) 0).inv.app M) :=
      mapHomotopySingleIso_inv_app_eq F M

omit [EnoughInjectives C] [HasDerivedCategory C] in
private theorem mapSingleQhIso_inv_app_eq (M : C) :
    (mapSingleQhIso F 0).inv.app M =
      (singleQhIso (C := D) 0).hom.app (F.obj M) ≫
        DerivedCategory.Plus.Qh.map ((mapHomotopyPlusSingleIso F 0).inv.app M) := by
  simp only [mapSingleQhIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The cochain and homotopy-category singleton units agree through localization. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

omit [EnoughInjectives C] in
private theorem singleQhIso_hom_app_singleCochain (M : C) :
    (singleQhIso (C := C) 0).hom.app M =
      (DerivedCategory.Plus.quotientCompQhIso C).inv.app
        ((singleCochainPlusFunctor (A := C)).obj M) := by
  let S := DerivedCategory.Plus.singleFunctor C 0
  let T := HomotopyCategory.Plus.singleFunctor C 0 ⋙ DerivedCategory.Plus.Qh
  let J := DerivedCategory.Plus.ι (C := C)
  let e : S ⋙ J ≅ T ⋙ J := DerivedCategory.singleFunctorIsoCompQh C 0
  have hcancel : (singleQhIso (C := C) 0).hom.app M =
      J.preimage (e.hom.app M) :=
    CategoryTheory.Functor.fullyFaithfulCancelRight_hom_app (F := S) (G := T) e M
  have hmap := congrArg J.map hcancel
  have hsingle : e.hom.app M =
      (DerivedCategory.quotientCompQhIso C).inv.app
        ((CochainComplex.singleFunctor C 0).obj M) := by
    change (DerivedCategory.quotientCompQhIso C).inv.app
      ((CochainComplex.singleFunctor C 0).obj M) ≫ 𝟙 _ = _
    exact Category.comp_id _
  apply J.map_injective
  exact hmap.trans ((J.map_preimage _).trans
    (hsingle.trans (DerivedCategory.Plus.quotientCompQhIso_inv_app_hom C
      ((singleCochainPlusFunctor (A := C)).obj M)).symm))

omit [EnoughInjectives C] in
private theorem singleQhIso_inv_app_singleCochain (M : C) :
    (singleQhIso (C := C) 0).inv.app M =
      (DerivedCategory.Plus.quotientCompQhIso C).hom.app
        ((singleCochainPlusFunctor (A := C)).obj M) := by
  have he : (singleQhIso (C := C) 0).app M =
      ((DerivedCategory.Plus.quotientCompQhIso C).app
        ((singleCochainPlusFunctor (A := C)).obj M)).symm :=
    Iso.ext (singleQhIso_hom_app_singleCochain M)
  exact congrArg Iso.inv he

private def singleMapPlus (M : C) :
    (singleCochainPlusFunctor (A := D)).obj (F.obj M) ⟶
      F.mapCochainComplexPlus.obj ((singleCochainPlusFunctor (A := C)).obj M) :=
  ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M)

private def singleCochainDerivedUnit (M : C) :
    (DerivedCategory.Plus.singleFunctor D 0).obj (F.obj M) ⟶
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj M) :=
  DerivedCategory.Plus.Q.map (singleMapPlus F M) ≫
    F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M)

private theorem singleCochainDerivedUnit_closedForm (M : C) :
    singleCochainDerivedUnit F M =
      (singleQhIso (C := D) 0).hom.app (F.obj M) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map
          (singleMapPlus F M)) ≫
        F.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient C).obj
            ((singleCochainPlusFunctor (A := C)).obj M)) ≫
        F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) 0).inv.app M) := by
  let S := (singleCochainPlusFunctor (A := D)).obj (F.obj M)
  let T := F.mapCochainComplexPlus.obj ((singleCochainPlusFunctor (A := C)).obj M)
  let f : S ⟶ T := singleMapPlus F M
  let u := F.rightDerivedFunctorPlusUnith.app
    ((HomotopyCategory.Plus.quotient C).obj ((singleCochainPlusFunctor (A := C)).obj M))
  let v := F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app
    ((singleCochainPlusFunctor (A := C)).obj M))
  let w := F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) 0).inv.app M)
  let a := (DerivedCategory.Plus.quotientCompQhIso D).inv.app T
  let b := (DerivedCategory.Plus.quotientCompQhIso D).inv.app S
  let q := DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map f)
  have hn : DerivedCategory.Plus.Q.map f ≫ a = b ≫ q :=
    (DerivedCategory.Plus.quotientCompQhIso D).inv.naturality f
  have hu : F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M) =
      a ≫ u ≫ v := nativeCochainUnit_app F ((singleCochainPlusFunctor (A := C)).obj M)
  have hb : b = (singleQhIso (C := D) 0).hom.app (F.obj M) :=
    (singleQhIso_hom_app_singleCochain (C := D) (F.obj M)).symm
  have hv : v = w := congrArg (fun z => F.rightDerivedFunctorPlus.map z)
    (singleQhIso_inv_app_singleCochain M).symm
  calc
    singleCochainDerivedUnit F M = DerivedCategory.Plus.Q.map f ≫
        F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M) := rfl
    _ = DerivedCategory.Plus.Q.map f ≫ (a ≫ u ≫ v) :=
      congrArg (fun z => DerivedCategory.Plus.Q.map f ≫ z) hu
    _ = (DerivedCategory.Plus.Q.map f ≫ a) ≫ (u ≫ v) := (Category.assoc _ _ _).symm
    _ = (b ≫ q) ≫ (u ≫ v) := congrArg (fun z => z ≫ (u ≫ v)) hn
    _ = ((singleQhIso (C := D) 0).hom.app (F.obj M) ≫ q) ≫ (u ≫ v) :=
      congrArg (fun z => (z ≫ q) ≫ (u ≫ v)) hb
    _ = ((singleQhIso (C := D) 0).hom.app (F.obj M) ≫ q) ≫ (u ≫ w) :=
      congrArg (fun z => ((singleQhIso (C := D) 0).hom.app (F.obj M) ≫ q) ≫ (u ≫ z)) hv
    _ = (singleQhIso (C := D) 0).hom.app (F.obj M) ≫ q ≫ u ≫ w := by
      simp only [Category.assoc]

private theorem actualSingleDerivedUnit_eq_cochain (M : C) :
    actualSingleDerivedUnit F 0 M = singleCochainDerivedUnit F M := by
  have hmap : (mapHomotopyPlusSingleIso F 0).inv.app M =
      (HomotopyCategory.Plus.quotient D).map (singleMapPlus F M) := by
    apply (HomotopyCategory.Plus.ι D).map_injective
    exact (ι_map_mapHomotopyPlusSingleIso_inv_app_eq F M).trans (by rfl)
  rw [actualSingleDerivedUnit, mapSingleQhIso_inv_app_eq, hmap]
  have h := (singleCochainDerivedUnit_closedForm F M).symm
  dsimp only [singleCochainPlusFunctor, HomotopyCategory.Plus.singleFunctor,
    HomotopyCategory.Plus.singleFunctors, HomotopyCategory.Plus.quotient,
    HomotopyCategory.singleFunctor, HomotopyCategory.singleFunctors,
    SingleFunctors.lift, SingleFunctors.postcomp, ObjectProperty.lift,
    CochainComplex.Plus.ι, CochainComplex.singleFunctor, Functor.comp_obj] at h ⊢
  simp only [ObjectProperty.ι_obj, ObjectProperty.ι_map] at h ⊢
  dsimp only [ObjectProperty.ι, inducedFunctor, Functor.comp_map] at h ⊢
  simpa only [Category.assoc] using h

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

/- The singleton unit sends the degree-zero cycle to its homology class. -/
namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private theorem singleUnit_app_projection (M : C) :
    (singleUnit F 0).app M =
      singleCyclesHom F M ≫ HomologicalComplex.homologyπ
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor C 0).obj M)) 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor C 0).obj M)) ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map
          (F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M)) := by
  let S := (CochainComplex.singleFunctor D 0).obj (F.obj M)
  let K := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.singleFunctor C 0).obj M)
  let f : S ⟶ K :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let q := DerivedCategory.Plus.Q.map (singleMapPlus F M)
  have hn : (DerivedCategory.homologyFunctorFactors D 0).inv.app S ≫ H.map q =
      HomologicalComplex.homologyMap f 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app K :=
    (show HomologicalComplex.homologyMap f 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app K =
      (DerivedCategory.homologyFunctorFactors D 0).inv.app S ≫ H.map q from
        (DerivedCategory.homologyFunctorFactors D 0).inv.naturality f).symm
  let u := F.rightDerivedFunctorPlusUnit.app ((singleCochainPlusFunctor (A := C)).obj M)
  let e := (singleHomologyIso (D := D) 0).inv.app (F.obj M)
  let a := (HomologicalComplex.singleObjHomologySelfIso (up ℤ) 0 (F.obj M)).inv
  let b := (DerivedCategory.homologyFunctorFactors D 0).inv.app S
  let c := (DerivedCategory.homologyFunctorFactors D 0).inv.app K
  have hcycle : singleCyclesHom F M ≫ K.homologyπ 0 =
      a ≫ HomologicalComplex.homologyMap f 0 := singleCyclesHom_comp_homologyπ_eq F M
  calc
    (singleUnit F 0).app M = e ≫ H.map (actualSingleDerivedUnit F 0 M) :=
      singleUnit_app_closedForm F 0 M
    _ = e ≫ H.map (singleCochainDerivedUnit F M) :=
      congrArg (fun z => e ≫ H.map z) (actualSingleDerivedUnit_eq_cochain F M)
    _ = (a ≫ b) ≫ H.map (q ≫ u) :=
      congrArg (fun z => z ≫ H.map (q ≫ u)) (singleHomologyIso_inv_app_cochain (F.obj M))
    _ = (a ≫ b) ≫ (H.map q ≫ H.map u) :=
      congrArg (fun z => (a ≫ b) ≫ z) (H.map_comp q u)
    _ = a ≫ (b ≫ H.map q) ≫ H.map u := by simp only [Category.assoc]
    _ = a ≫ (HomologicalComplex.homologyMap f 0 ≫ c) ≫ H.map u :=
      congrArg (fun z => a ≫ z ≫ H.map u) hn
    _ = (a ≫ HomologicalComplex.homologyMap f 0) ≫ c ≫ H.map u := by simp only [Category.assoc]
    _ = (singleCyclesHom F M ≫ K.homologyπ 0) ≫ c ≫ H.map u :=
      congrArg (fun z => z ≫ c ≫ H.map u) hcycle.symm
    _ = singleCyclesHom F M ≫ K.homologyπ 0 ≫ c ≫ H.map u := by simp only [Category.assoc]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle

namespace CategoryTheory.Functor
open CategoryTheory CategoryTheory.Limits
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

namespace RightDerivedFunctorPlusSingle

/-- The degree-zero comparison `H⁰(R⁺F(single 0 -)) ≅ R⁰F` carries
the singleton unit `F ⟶ H⁰(R⁺F(single 0 -))` to `F ⟶ R⁰F`. -/
theorem singleUnit_comp_rightDerivedIso_inv :
    singleUnit F 0 ≫
        (rightDerivedIso F 0).inv = F.toRightDerivedZero := by
  ext M
  change (singleUnit F 0).app M ≫
      (rightDerivedIso F 0).inv.app M = F.toRightDerivedZero.app M
  rw [rightDerivedIso_inv_app_eq, singleUnit_app_projection]
  exact ((Iso.comp_inv_eq (derivedPlusToStandardObj F M 0)).1
    (toRightDerivedZero_comp_computedComparison_inv F M)).symm

end RightDerivedFunctorPlusSingle

end CategoryTheory.Functor
