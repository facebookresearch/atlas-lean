/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Tactic.NormNum

/-!
# Rational classes through the bounded-to-total comparison

The source is the actual injective rational module, concentrated in degree zero.
The functor forgets rational scalar multiplication. Raw cycles and homology classes
are formed before either derived unit, and multiplication by three gives the second
class. The total-model reader uses its independently earned computing unit and the
native homology comparison for a single complex. It never uses the inverse of the
comparison under test to choose an input or to define a reader.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.RightDerivedFunctorPlusUnbounded

private abbrev C := ModuleCat.{0} ℚ
private abbrev D := AddCommGrpCat.{0}
private abbrev A : C := ModuleCat.of ℚ ℚ
private abbrev F : C ⥤ D := forget₂ C D

private def rationalNumerals (n : ℕ) : OfNat (F.obj A) n := by
  change OfNat ℚ n
  infer_instance

attribute [local instance] rationalNumerals

private instance derivedC : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
private instance derivedD : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

private instance injectiveModule (M : C) : Injective M := by
  letI : Module.Injective ℚ M := Module.injective_of_isSemisimpleRing ℚ M
  exact Module.injective_object_of_injective_module ℚ M

private def P : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩

private instance : P.obj.IsKInjective := by
  letI : P.obj.IsStrictlyGE 0 := by dsimp [P]; infer_instance
  exact CochainComplex.isKInjective_of_injective P.obj 0

private def coefficient : A ⟶ A :=
  ModuleCat.ofHom ((3 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

private def coefficientComplex : P ⟶ P :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map coefficient)

private abbrev S : CochainComplex D ℤ := (CochainComplex.singleFunctor D 0).obj (F.obj A)
private abbrev R : CochainComplex D ℤ :=
  (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.obj
private abbrev H := DerivedCategory.homologyFunctor D 0
private abbrev Hraw := HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0
private abbrev K := (HomotopyCategory.Plus.quotient C).obj P
private abbrev T := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
private abbrev RF := T.totalRightDerived DerivedCategory.Qh
  (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
private abbrev α := T.totalRightDerivedUnit DerivedCategory.Qh
  (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

private def replacements (X : CochainComplex C ℤ) :=
  CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C) X

private def comparison := F.rightDerivedFunctorPlusUnboundedIso replacements RF α
private def termwiseComparison := F.rightDerivedFunctorPlusToUnbounded replacements RF α
private abbrev Gsource :=
  (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ DerivedCategory.Plus.ι
private abbrev Gtarget := DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.ι ⋙ RF)

private def cycleMap : F.obj A ⟶ S.cycles 0 :=
  HomologicalComplex.liftCycles S
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).inv
    1 (by simp) (by simp)

private theorem cycleMap_eq : cycleMap =
    (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 (F.obj A)).inv := by
  apply (cancel_mono (S.iCycles 0)).1
  have h₁ : cycleMap ≫ S.iCycles 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).inv :=
    HomologicalComplex.liftCycles_i _ _ _ _ _
  have h₂ :
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 (F.obj A)).inv ≫
        S.iCycles 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).inv :=
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles _ _ _
  exact h₁.trans h₂.symm

private def rawOne : S.homology 0 := (S.homologyπ 0).hom (cycleMap.hom (1 : ℚ))
private def rawThree : S.homology 0 :=
  (HomologicalComplex.homologyMap
    ((CochainComplex.singleFunctor D 0).map (F.map coefficient)) 0).hom rawOne

private def singleReader :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj A)

private theorem raw_one_value : singleReader.hom.hom rawOne = (1 : ℚ) := by
  have h : cycleMap ≫ S.homologyπ 0 ≫ singleReader.hom = 𝟙 (F.obj A) := by
    have hπ := HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ_assoc
      (ComplexShape.up ℤ) 0 (F.obj A) singleReader.hom
    have hi : (HomologicalComplex.singleObjHomologySelfIso
        (ComplexShape.up ℤ) 0 (F.obj A)).inv ≫ singleReader.hom = 𝟙 (F.obj A) :=
      singleReader.inv_hom_id
    exact (congrArg (fun f => f ≫ S.homologyπ 0 ≫ singleReader.hom) cycleMap_eq).trans
      (hπ.trans hi)
  exact congrArg (fun f : F.obj A ⟶ F.obj A => f.hom (1 : ℚ)) h

private theorem raw_three_value : singleReader.hom.hom rawThree = (3 : ℚ) := by
  have h := congrArg (fun f : S.homology 0 ⟶ F.obj A => f.hom rawOne)
    (HomologicalComplex.singleObjHomologySelfIso_hom_naturality
      (ComplexShape.up ℤ) 0 (F.map coefficient))
  change singleReader.hom.hom rawThree =
    (F.map coefficient).hom (singleReader.hom.hom rawOne) at h
  rw [raw_one_value] at h
  have hc : (F.map coefficient).hom (1 : ℚ) = 3 := by
    change (3 : ℚ) * 1 = 3
    exact mul_one _
  exact h.trans hc

private def mappedSingle :=
  HomologicalComplex.homologyMapIso
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app A) 0
private def mappedHomologyNatural := Functor.isoWhiskerRight
  (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0) Hraw
private def mappedCycleMap : F.obj A ⟶ R.cycles 0 :=
  HomologicalComplex.liftCycles R
    (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv)
    1 (by simp) (by
      have hd : ((CochainComplex.singleFunctor C 0).obj A).d 0 1 = 0 := rfl
      have hm := (congrArg F.map hd).trans
        (F.map_zero (((CochainComplex.singleFunctor C 0).obj A).X 0)
          (((CochainComplex.singleFunctor C 0).obj A).X 1))
      exact (congrArg (fun f =>
        F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫ f) hm).trans
          CategoryTheory.Limits.comp_zero)
private def mappedOne : R.homology 0 := (R.homologyπ 0).hom (mappedCycleMap.hom (1 : ℚ))
private def mappedThree : R.homology 0 :=
  (Hraw.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map coefficientComplex.hom)).hom
    mappedOne
private def rawReader : R.homology 0 ⟶ F.obj A := mappedSingle.hom ≫ singleReader.hom

private theorem mappedCycleMap_eq : cycleMap ≫ HomologicalComplex.cyclesMap
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A) 0 =
      mappedCycleMap := by
  apply (cancel_mono (R.iCycles 0)).1
  let f : S ⟶ R :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A
  have hmap : HomologicalComplex.cyclesMap f 0 ≫ R.iCycles 0 = S.iCycles 0 ≫ f.f 0 :=
    HomologicalComplex.cyclesMap_i f 0
  have hcyc : cycleMap ≫ S.iCycles 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).inv :=
    HomologicalComplex.liftCycles_i _ _ _ _ _
  have hcomp : f.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).hom ≫
        F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv :=
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self F (ComplexShape.up ℤ) 0 A
  have hretain :
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).inv ≫ f.f 0 =
        F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv :=
    (congrArg (fun z =>
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).inv ≫ z) hcomp).trans
      (Iso.inv_hom_id_assoc _ _)
  have hl : (cycleMap ≫ HomologicalComplex.cyclesMap f 0) ≫ R.iCycles 0 =
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun z => cycleMap ≫ z) hmap).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z => z ≫ f.f 0) hcyc).trans hretain)))
  have hr : mappedCycleMap ≫ R.iCycles 0 =
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv :=
    HomologicalComplex.liftCycles_i _ _ _ _ _
  exact hl.trans hr.symm

private theorem mapped_one_eq : mappedOne = mappedSingle.inv.hom rawOne := by
  have hn := HomologicalComplex.homologyπ_naturality
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A) 0
  have h : cycleMap ≫ S.homologyπ 0 ≫ mappedSingle.inv =
      mappedCycleMap ≫ R.homologyπ 0 :=
    (congrArg (fun z => cycleMap ≫ z) hn).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun z => z ≫ R.homologyπ 0) mappedCycleMap_eq))
  exact (congrArg (fun f : F.obj A ⟶ R.homology 0 => f.hom (1 : ℚ)) h).symm

private theorem mapped_three_eq : mappedThree = mappedSingle.inv.hom rawThree := by
  have hn := mappedHomologyNatural.inv.naturality coefficient
  change HomologicalComplex.homologyMap
      ((CochainComplex.singleFunctor D 0).map (F.map coefficient)) 0 ≫ mappedSingle.inv =
    mappedSingle.inv ≫
      Hraw.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map coefficientComplex.hom) at hn
  have h := congrArg (fun f : S.homology 0 ⟶ R.homology 0 => f.hom rawOne) hn
  exact (congrArg
    (Hraw.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map coefficientComplex.hom)).hom
    mapped_one_eq).trans h.symm

private theorem mapped_reader (x : S.homology 0) :
    rawReader.hom (mappedSingle.inv.hom x) = singleReader.hom.hom x := by
  have h : mappedSingle.inv ≫ rawReader = singleReader.hom := by
    exact (Category.assoc mappedSingle.inv mappedSingle.hom singleReader.hom).symm.trans
      ((congrArg (fun z => z ≫ singleReader.hom) mappedSingle.inv_hom_id).trans
        (Category.id_comp _))
  exact congrArg (fun f : S.homology 0 ⟶ F.obj A => f.hom x) h

private theorem mapped_one_value : rawReader.hom mappedOne = (1 : ℚ) :=
  (congrArg rawReader.hom mapped_one_eq).trans ((mapped_reader rawOne).trans raw_one_value)

private theorem mapped_three_value : rawReader.hom mappedThree = (3 : ℚ) :=
  (congrArg rawReader.hom mapped_three_eq).trans ((mapped_reader rawThree).trans raw_three_value)

private def sourceHomologyIso :
    Gsource ⋙ H ≅ (F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D) ⋙ Hraw :=
  Functor.isoWhiskerRight
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F.mapCochainComplexPlus (DerivedCategory.Plus.QCompιIso D) ≪≫
      (Functor.associator _ _ _).symm) H ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D)
      (DerivedCategory.homologyFunctorFactors D 0)

private theorem sourceHomologyIso_hom : sourceHomologyIso.hom.app P =
    (DerivedCategory.homologyFunctorFactors D 0).hom.app R := by
  simp only [sourceHomologyIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, DerivedCategory.Plus.QCompιIso_hom_app,
    Functor.map_id, Category.id_comp, Category.comp_id]
  exact (congrArg (fun f => f ≫
    (DerivedCategory.homologyFunctorFactors D 0).hom.app R)
      (H.map_id (DerivedCategory.Q.obj (F.mapCochainComplexPlus.obj P).obj))).trans
        (Category.id_comp _)

private def sourceOne : H.obj (Gsource.obj P) := (sourceHomologyIso.inv.app P).hom mappedOne
private def sourceThree : H.obj (Gsource.obj P) :=
  (sourceHomologyIso.inv.app P).hom mappedThree
private def sourceReader := sourceHomologyIso.hom.app P ≫ rawReader

private theorem source_reader (x : R.homology 0) :
    sourceReader.hom ((sourceHomologyIso.inv.app P).hom x) = rawReader.hom x := by
  have h : sourceHomologyIso.inv.app P ≫ sourceReader = rawReader := by
    dsimp only [sourceReader]
    rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  exact congrArg (fun f : R.homology 0 ⟶ F.obj A => f.hom x) h

private theorem source_one_value : sourceReader.hom sourceOne = (1 : ℚ) :=
  (source_reader mappedOne).trans mapped_one_value

private theorem source_three_value : sourceReader.hom sourceThree = (3 : ℚ) :=
  (source_reader mappedThree).trans mapped_three_value

private def termDerivedIso : T.obj ((HomotopyCategory.Plus.ι C).obj K) ≅
    DerivedCategory.Q.obj R :=
  DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app P.obj) ≪≫
    (DerivedCategory.quotientCompQhIso D).app R
private def termIso := H.mapIso termDerivedIso
private instance : IsIso (α.app ((HomotopyCategory.Plus.ι C).obj K)) :=
  T.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh RF α P.obj
private def unitIso := asIso (H.map (α.app ((HomotopyCategory.Plus.ι C).obj K)))
private def chartIso := H.mapIso (RF.mapIso ((DerivedCategory.quotientCompQhIso C).app P.obj))
private def totalReader : H.obj (Gtarget.obj P) ⟶ F.obj A :=
  chartIso.inv ≫ unitIso.inv ≫ termIso.hom ≫
    (DerivedCategory.homologyFunctorFactors D 0).hom.app R ≫ rawReader

private theorem reader_cancel {E : Type*} [Category E]
    {A B C D X : E} (x : A ≅ B) (u : B ≅ C) (c : C ≅ D) (r : A ⟶ X) :
    (x.hom ≫ u.hom ≫ c.hom) ≫ c.inv ≫ u.inv ≫ x.inv ≫ r = r := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]

private theorem comparison_flow : H.map (termwiseComparison.app P) =
    termIso.inv ≫ unitIso.hom ≫ chartIso.hom := by
  have hx : termDerivedIso.inv =
      (DerivedCategory.quotientCompQhIso D).inv.app R ≫
        DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app P.obj) := rfl
  have h₀ := F.rightDerivedFunctorPlusToUnbounded_cochain_unit replacements RF α P
  have h₁ : termwiseComparison.app P =
      termDerivedIso.inv ≫ α.app ((HomotopyCategory.Plus.ι C).obj K) ≫
        RF.map ((DerivedCategory.quotientCompQhIso C).hom.app P.obj) :=
    h₀.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫
        (α.app ((HomotopyCategory.Plus.ι C).obj K) ≫
          RF.map ((DerivedCategory.quotientCompQhIso C).hom.app P.obj))) hx.symm))
  have hm : H.map (termwiseComparison.app P) =
      H.map termDerivedIso.inv ≫ H.map (α.app ((HomotopyCategory.Plus.ι C).obj K)) ≫
        H.map (RF.map ((DerivedCategory.quotientCompQhIso C).hom.app P.obj)) := by
    simpa only [Functor.map_comp] using congrArg H.map h₁
  have hc : H.map (RF.map ((DerivedCategory.quotientCompQhIso C).hom.app P.obj)) =
      chartIso.hom := by
    exact congrArg (fun f => H.map (RF.map f))
      (show (DerivedCategory.quotientCompQhIso C).hom.app P.obj =
        ((DerivedCategory.quotientCompQhIso C).app P.obj).hom from rfl)
  exact hm.trans (congrArg (fun f => termIso.inv ≫ unitIso.hom ≫ f) hc)

private theorem comparison_reader : H.map (termwiseComparison.app P) ≫ totalReader =
    sourceReader := by
  have h := congrArg (fun z => z ≫ totalReader) comparison_flow
  have hc := reader_cancel termIso.symm unitIso chartIso
    ((DerivedCategory.homologyFunctorFactors D 0).hom.app R ≫ rawReader)
  have hs : (DerivedCategory.homologyFunctorFactors D 0).hom.app R ≫ rawReader =
      sourceReader := congrArg (fun z => z ≫ rawReader) sourceHomologyIso_hom.symm
  exact h.trans (hc.trans hs)

private def outputOne := (H.map (termwiseComparison.app P)).hom sourceOne
private def outputThree := (H.map (termwiseComparison.app P)).hom sourceThree

private theorem output_one_value : totalReader.hom outputOne = (1 : ℚ) :=
  (congrArg (fun f : H.obj (Gsource.obj P) ⟶ F.obj A => f.hom sourceOne)
    comparison_reader).trans source_one_value

private theorem output_three_value : totalReader.hom outputThree = (3 : ℚ) :=
  (congrArg (fun f : H.obj (Gsource.obj P) ⟶ F.obj A => f.hom sourceThree)
    comparison_reader).trans source_three_value

private theorem mapped_coefficient :
    (Hraw.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map coefficientComplex.hom)).hom
      mappedOne = mappedThree := rfl

private theorem source_coefficient :
    (H.map (Gsource.map coefficientComplex)).hom sourceOne = sourceThree := by
  have hn := sourceHomologyIso.inv.naturality coefficientComplex
  change Hraw.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map coefficientComplex.hom) ≫
      sourceHomologyIso.inv.app P =
    sourceHomologyIso.inv.app P ≫ H.map (Gsource.map coefficientComplex) at hn
  have h := congrArg (fun f : R.homology 0 ⟶ H.obj (Gsource.obj P) => f.hom mappedOne) hn
  exact h.symm.trans (congrArg (sourceHomologyIso.inv.app P).hom mapped_coefficient)

private theorem explicit_flow (x : H.obj (Gsource.obj P)) :
    totalReader.hom
        ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom
          ((H.map ((DerivedCategory.Plus.ι (C := D)).map
            (F.rightDerivedFunctorPlusUnit.app P))).hom x)) =
      totalReader.hom ((H.map (termwiseComparison.app P)).hom x) := by
  have h := F.rightDerivedFunctorPlusToUnbounded_app replacements RF α P
  have hm := congrArg H.map h
  rw [Functor.map_comp] at hm
  exact (congrArg (fun f : H.obj (Gsource.obj P) ⟶ H.obj (Gtarget.obj P) =>
    totalReader.hom (f.hom x)) hm).symm

private theorem homology_comparison_component :
    (F.rightDerivedFunctorPlusUnboundedHomologyIso replacements RF α 0).hom.app
        (DerivedCategory.Plus.Q.obj P) =
      H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P)) := by
  let X := DerivedCategory.Plus.Q.obj P
  let a : F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0 ≅
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι) ⋙ H :=
    (Functor.associator F.rightDerivedFunctorPlus (DerivedCategory.Plus.ι (C := D)) H).symm
  let b := Functor.isoWhiskerRight comparison H
  let c := Functor.associator (DerivedCategory.Plus.ι (C := C)) RF H
  have he : (F.rightDerivedFunctorPlusUnboundedHomologyIso replacements RF α 0).hom.app X =
      a.hom.app X ≫ b.hom.app X ≫ c.hom.app X := by
    exact show (a ≪≫ b ≪≫ c).hom.app X = _ from rfl
  have ha : a.hom.app X = 𝟙 _ :=
    Functor.associator_inv_app F.rightDerivedFunctorPlus (DerivedCategory.Plus.ι (C := D)) H X
  have hb : b.hom.app X = H.map (comparison.hom.app X) := rfl
  have hc : c.hom.app X = 𝟙 _ :=
    Functor.associator_hom_app (DerivedCategory.Plus.ι (C := C)) RF H X
  exact he.trans ((congrArg (fun f => f ≫ b.hom.app X ≫ c.hom.app X) ha).trans
    ((Category.id_comp _).trans
      ((congrArg (fun f => b.hom.app X ≫ f) hc).trans
        ((Category.comp_id _).trans hb))))

example : Injective A := inferInstance

example : P.obj.IsKInjective := inferInstance

example : sourceReader.hom sourceOne = (1 : ℚ) :=
  source_one_value

example : sourceReader.hom sourceThree = (3 : ℚ) :=
  source_three_value

example : sourceOne ≠ 0 := by
  intro h
  have hv := congrArg sourceReader.hom h
  rw [source_one_value, map_zero] at hv
  norm_num at hv

example : sourceThree ≠ 0 := by
  intro h
  have hv := congrArg sourceReader.hom h
  rw [source_three_value, map_zero] at hv
  norm_num at hv

example : sourceThree ≠ sourceOne := by
  intro h
  have hv := congrArg sourceReader.hom h
  rw [source_three_value, source_one_value] at hv
  norm_num at hv

example : totalReader.hom
    ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom
      ((H.map ((DerivedCategory.Plus.ι (C := D)).map
        (F.rightDerivedFunctorPlusUnit.app P))).hom sourceOne)) = (1 : ℚ) := by
  exact (explicit_flow sourceOne).trans output_one_value

example : totalReader.hom
    ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom
      ((H.map ((DerivedCategory.Plus.ι (C := D)).map
        (F.rightDerivedFunctorPlusUnit.app P))).hom sourceThree)) = (3 : ℚ) := by
  exact (explicit_flow sourceThree).trans output_three_value

example : totalReader.hom
    (((F.rightDerivedFunctorPlusUnboundedHomologyIso replacements RF α 0).hom.app
        (DerivedCategory.Plus.Q.obj P)).hom
      ((H.map ((DerivedCategory.Plus.ι (C := D)).map
        (F.rightDerivedFunctorPlusUnit.app P))).hom sourceThree)) = (3 : ℚ) := by
  rw [homology_comparison_component]
  exact (explicit_flow sourceThree).trans output_three_value

example : outputThree ≠ outputOne := by
  intro h
  have hv := congrArg totalReader.hom h
  rw [output_three_value, output_one_value] at hv
  norm_num at hv

example : outputThree ≠ 0 := by
  intro h
  have hv := congrArg totalReader.hom h
  rw [output_three_value, map_zero] at hv
  norm_num at hv

example : Gsource.map coefficientComplex ≫ termwiseComparison.app P =
    termwiseComparison.app P ≫ Gtarget.map coefficientComplex :=
  termwiseComparison.naturality coefficientComplex

example : totalReader.hom
    ((H.map (Gsource.map coefficientComplex ≫ termwiseComparison.app P)).hom sourceOne) =
      (3 : ℚ) := by
  rw [Functor.map_comp]
  change totalReader.hom
    ((H.map (termwiseComparison.app P)).hom
      ((H.map (Gsource.map coefficientComplex)).hom sourceOne)) = 3
  rw [source_coefficient]
  exact output_three_value

example : totalReader.hom
    ((H.map (termwiseComparison.app P ≫ Gtarget.map coefficientComplex)).hom sourceOne) =
      (3 : ℚ) := by
  have hn := termwiseComparison.naturality coefficientComplex
  have h := congrArg (fun f : Gsource.obj P ⟶ Gtarget.obj P =>
    totalReader.hom ((H.map f).hom sourceOne)) hn
  exact h.symm.trans (by
    rw [Functor.map_comp]
    change totalReader.hom
      ((H.map (termwiseComparison.app P)).hom
        ((H.map (Gsource.map coefficientComplex)).hom sourceOne)) = 3
    rw [source_coefficient]
    exact output_three_value)

end MathlibExtTest.RightDerivedFunctorPlusUnbounded
