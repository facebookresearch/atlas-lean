/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.Algebra.Homology.FullSubcategory
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# First Ext through bounded and unbounded right derivation

For an abelian category C with enough injectives, an injective resolution of Y
computes the first right derived functor of Hom_C(X,-) on the degree-zero complex
Y. The same resolution computes an unbounded right derived functor when every
cochain complex admits a K-injective resolution.

The two readers below use the augmentation to the supplied injective resolution
and the computing units on that resolution. The Ext reader is the quotient of
Hom cocycles by incoming boundaries. The bounded-to-unbounded comparison is used
only to prove that these independently constructed readers agree. Y is not
assumed injective and Hom_C(X,-) is not assumed exact.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v wC wD

namespace CategoryTheory.BoundedUnboundedExtOne

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasExt.{v} C] [HasDerivedCategory.{wC} C]
  [HasDerivedCategory.{wD} AddCommGrpCat.{v}]

/-- The additive functor $\operatorname{Hom}_C(X,-)$, with its ordinary postcomposition maps. -/
abbrev homFunctor (X : C) : C ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (Opposite.op X)

/-- An object of C regarded as a bounded-below complex concentrated in degree zero. -/
def single (Y : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj Y, 0, inferInstance⟩

/-- Extend an injective resolution by zero to integer degrees and regard it as
a bounded-below complex of C. Its terms remain injective. -/
def model {Y : C} (R : InjectiveResolution Y) : CochainComplex.Plus C := by
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ R.cochainComplex inferInstance
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L
      (InjectiveObject.ι C) 0]
    change R.cochainComplex.IsStrictlyGE 0
    infer_instance
  exact (InjectiveObject.ι C).mapCochainComplexPlus.obj ⟨L, 0, hL⟩

@[simp]
theorem model_obj {Y : C} (R : InjectiveResolution Y) :
    (model R).obj = R.cochainComplex := rfl

/-- The injective-resolution augmentation, as a map of bounded-below complexes. -/
def augmentation {Y : C} (R : InjectiveResolution Y) : single Y ⟶ model R :=
  ObjectProperty.homMk R.ι'

instance {Y : C} (R : InjectiveResolution Y) : QuasiIso (augmentation R).hom := by
  change QuasiIso R.ι'
  infer_instance

instance {Y : C} (R : InjectiveResolution Y) : (model R).obj.IsKInjective := by
  change R.cochainComplex.IsKInjective
  exact CochainComplex.isKInjective_of_injective R.cochainComplex 0

/-- The termwise Hom complex, followed by localization and inclusion. -/
abbrev termwise (X : C) : CochainComplex.Plus C ⥤ DerivedCategory AddCommGrpCat.{v} :=
  ((homFunctor X).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙
    DerivedCategory.Plus.ι

/-- The included bounded-below right derived functor of $\operatorname{Hom}_C(X,-)$. -/
abbrev bounded (X : C) : CochainComplex.Plus C ⥤ DerivedCategory AddCommGrpCat.{v} :=
  DerivedCategory.Plus.Q ⋙
    ((homFunctor X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι)

/-- For any functor `RF` from the derived category of `C` to the derived category of
abelian groups, compose bounded-below localization and inclusion with `RF`. This defines its
restriction to bounded-below cochain complexes. -/
abbrev unbounded (RF : DerivedCategory C ⥤ DerivedCategory AddCommGrpCat.{v}) :
    CochainComplex.Plus C ⥤ DerivedCategory AddCommGrpCat.{v} :=
  DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.ι ⋙ RF)

/-- For objects `X,Y` of an abelian category and an injective resolution `R` of `Y`,
the short complex in degrees 0,1,2 of termwise Hom on `R.cochainComplex` is isomorphic
to the corresponding short complex of `DerivedCoyoneda.mappedCocomplex X R`. -/
def injectiveResolutionHomShortComplexIso (X : C) {Y : C} (R : InjectiveResolution Y) :
    (((homFunctor X).mapHomologicalComplex (.up ℤ)).obj R.cochainComplex).sc 1 ≅
      (DerivedCoyoneda.mappedCocomplex X R).sc 1 := by
  let F := homFunctor X
  let L := (F.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex
  let N := DerivedCoyoneda.mappedCocomplex X R
  let e : L.sc' 0 1 2 ≅ N.sc' 0 1 2 := by
    refine ShortComplex.isoMk
      (F.mapIso (R.cochainComplexXIso 0 0 rfl))
      (F.mapIso (R.cochainComplexXIso 1 1 rfl))
      (F.mapIso (R.cochainComplexXIso 2 2 rfl)) ?_ ?_
    · change F.map (R.cochainComplexXIso 0 0 rfl).hom ≫
          F.map (R.cocomplex.d 0 1) =
        F.map (R.cochainComplex.d 0 1) ≫ F.map (R.cochainComplexXIso 1 1 rfl).hom
      rw [← F.map_comp, ← F.map_comp]
      congr 1
      rw [R.cochainComplex_d 0 1 0 1 rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change F.map (R.cochainComplexXIso 1 1 rfl).hom ≫
          F.map (R.cocomplex.d 1 2) =
        F.map (R.cochainComplex.d 1 2) ≫ F.map (R.cochainComplexXIso 2 2 rfl).hom
      rw [← F.map_comp, ← F.map_comp]
      congr 1
      rw [R.cochainComplex_d 1 2 1 2 rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (L.isoSc' 0 1 2
      (ComplexShape.prev_eq' _ (ComplexShape.up_mk 0 1 rfl))
      (ComplexShape.next_eq' _ (ComplexShape.up_mk 1 2 rfl))) ≪≫ e ≪≫
    (N.isoSc' 0 1 2
      (ComplexShape.prev_eq' _ (ComplexShape.up_mk 0 1 rfl))
      (ComplexShape.next_eq' _ (ComplexShape.up_mk 1 2 rfl))).symm

/-- First cohomology of Hom_C(X,I) for a supplied injective resolution I of Y
is the first Ext group, using the quotient of resolution cocycles. -/
def modelRawIso (X : C) {Y : C} (R : InjectiveResolution Y) :
    (((homFunctor X).mapHomologicalComplex (.up ℤ)).obj R.cochainComplex).homology 1 ≅
      AddCommGrpCat.of (Abelian.Ext.{v} X Y 1) :=
  ShortComplex.homologyMapIso (injectiveResolutionHomShortComplexIso X R) ≪≫
    (DerivedCoyoneda.homologyDataExt X R 1).homologyIso

/-- For an injective resolution `R` of `Y`, first cohomology of the localized termwise
Hom complex on the bounded-below resolution model is `Ext¹_C(X,Y)`, with the indicated
Ext groups and derived categories. -/
private def modelReader (X : C) {Y : C} (R : InjectiveResolution Y) :
    (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).obj ((termwise X).obj (model R)) ≅
      AddCommGrpCat.of (Abelian.Ext.{v} X Y 1) :=
  (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 1).app
      (((homFunctor X).mapHomologicalComplex (.up ℤ)).obj R.cochainComplex) ≪≫
    modelRawIso X R

private def boundedUnit (X : C) (K : CochainComplex.Plus C) :
    (termwise X).obj K ⟶ (bounded X).obj K :=
  (DerivedCategory.Plus.ι (C := AddCommGrpCat.{v})).map
    ((homFunctor X).rightDerivedFunctorPlusUnit.app K)

private instance bounded_model_unit_isIso (X : C) {Y : C} (R : InjectiveResolution Y) :
    IsIso (boundedUnit X (model R)) := by
  dsimp only [boundedUnit, model]
  infer_instance

private instance augmentation_Q_isIso {Y : C} (R : InjectiveResolution Y) :
    IsIso (DerivedCategory.Plus.Q.map (augmentation R)) :=
  Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
    (augmentation R) (by change QuasiIso R.ι'; infer_instance)

private instance bounded_augmentation_isIso (X : C) {Y : C} (R : InjectiveResolution Y) :
    IsIso ((bounded X).map (augmentation R)) := by
  dsimp only [bounded, Functor.comp_map]
  infer_instance

/-- First cohomology of the bounded-below right derived Hom functor on $Y[0]$
is $\operatorname{Ext}^1_C(X,Y)$, for the supplied injective resolution `R` of `Y`. -/
def boundedIso (X : C) {Y : C} (R : InjectiveResolution Y) :
    (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).obj ((bounded X).obj (single Y)) ≅
      AddCommGrpCat.of (Abelian.Ext.{v} X Y 1) := by
  letI : IsIso (DerivedCategory.Plus.Q.map (augmentation R)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
      (augmentation R) (by change QuasiIso R.ι'; infer_instance)
  letI : IsIso ((bounded X).map (augmentation R)) := by
    dsimp only [bounded, Functor.comp_map]
    infer_instance
  letI : IsIso ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{v})).map
      ((homFunctor X).rightDerivedFunctorPlusUnit.app (model R))) := by
    dsimp only [model]
    infer_instance
  exact (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).mapIso
    (asIso ((bounded X).map (augmentation R))) ≪≫
    ((DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).mapIso (asIso
      ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{v})).map
        ((homFunctor X).rightDerivedFunctorPlusUnit.app (model R))))).symm ≪≫ (
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 1).app
          (((homFunctor X).mapHomologicalComplex (.up ℤ)).obj R.cochainComplex) ≪≫
        modelRawIso X R
    )

section Unbounded

variable (X : C)
  (hC : ∀ K : CochainComplex C ℤ, ∃ (I : CochainComplex C ℤ) (q : K ⟶ I),
    I.IsKInjective ∧ QuasiIso q)
  (RF : DerivedCategory C ⥤ DerivedCategory AddCommGrpCat.{v})
  (α : (homFunctor X).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))]

/-- Let `C` be an abelian category with the indicated derived categories, and let `X` be an
object of `C`. For any functor `RF : DerivedCategory C ⥤ DerivedCategory AddCommGrpCat.{v}`
and any natural transformation `α` from
`(homFunctor X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` to
`DerivedCategory.Qh ⋙ RF`, the quotient and localization comparisons give its component on a
bounded-below cochain complex. Here `homFunctor X` is $\operatorname{Hom}_C(X,-)$, and the
definition accepts any such `α`. -/
def unboundedUnit (K : CochainComplex.Plus C) :
    (termwise X).obj K ⟶ (unbounded RF).obj K :=
  (DerivedCategory.quotientCompQhIso AddCommGrpCat.{v}).inv.app
      (((homFunctor X).mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
    DerivedCategory.Qh.map
      (((homFunctor X).mapHomotopyCategoryFactors (.up ℤ)).inv.app K.obj) ≫
    α.app ((HomotopyCategory.quotient C (.up ℤ)).obj K.obj) ≫
    RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K.obj)

include hC in
private theorem unbounded_model_unit_isIso {Y : C} (R : InjectiveResolution Y) :
    IsIso (unboundedUnit X RF α (model R)) := by
  letI : R.cochainComplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective R.cochainComplex 0
  let T := (homFunctor X).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  letI : T.HasPointwiseRightDerivedFunctor (HomotopyCategory.quasiIso C (.up ℤ)) :=
    T.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions hC
  letI : IsIso (α.app ((HomotopyCategory.quotient C (.up ℤ)).obj R.cochainComplex)) :=
    T.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh RF α R.cochainComplex
  dsimp only [unboundedUnit]
  change IsIso
    ((DerivedCategory.quotientCompQhIso AddCommGrpCat.{v}).inv.app
        (((homFunctor X).mapHomologicalComplex (.up ℤ)).obj R.cochainComplex) ≫
      DerivedCategory.Qh.map
        (((homFunctor X).mapHomotopyCategoryFactors (.up ℤ)).inv.app R.cochainComplex) ≫
      α.app ((HomotopyCategory.quotient C (.up ℤ)).obj R.cochainComplex) ≫
      RF.map ((DerivedCategory.quotientCompQhIso C).hom.app R.cochainComplex))
  infer_instance

private instance unbounded_augmentation_isIso {Y : C} (R : InjectiveResolution Y) :
    IsIso ((unbounded RF).map (augmentation R)) := by
  dsimp only [unbounded, Functor.comp_map]
  infer_instance

include hC in
/-- Let `C` be an abelian category with enough injectives in which every cochain complex admits
a quasi-isomorphism to a K-injective complex (`hC`), and let `RF` be a right derived functor of
`(homFunctor X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along
`DerivedCategory.Qh` for quasi-isomorphisms, with unit `α`, where `homFunctor X` is the Hom
functor $\operatorname{Hom}_C(X,-)$ with values in abelian groups. For an injective resolution `R`
of `Y`, this
is an isomorphism from the first cohomology of `RF` at $Y[0]$ to $\operatorname{Ext}^1_C(X,Y)$. -/
def unboundedIso {Y : C} (R : InjectiveResolution Y) :
    (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).obj ((unbounded RF).obj (single
      Y)) ≅ AddCommGrpCat.of (Abelian.Ext.{v} X Y 1) := by
  letI : IsIso (DerivedCategory.Plus.Q.map (augmentation R)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
      (augmentation R) (by change QuasiIso R.ι'; infer_instance)
  letI : IsIso ((unbounded RF).map (augmentation R)) := by
    dsimp only [unbounded, Functor.comp_map]
    infer_instance
  letI : IsIso (unboundedUnit X RF α (model R)) := by
    exact unbounded_model_unit_isIso X hC RF α R
  exact (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).mapIso (asIso ((unbounded
    RF).map (augmentation R))) ≪≫
    ((DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).mapIso (asIso (unboundedUnit X RF
      α (model R)))).symm ≪≫ (
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 1).app
          (((homFunctor X).mapHomologicalComplex (.up ℤ)).obj R.cochainComplex) ≪≫
        modelRawIso X R
    )

private theorem unit_comparison (K : CochainComplex.Plus C) :
    boundedUnit X K ≫
      ((homFunctor X).rightDerivedFunctorPlusUnboundedIso hC RF α).hom.app
        (DerivedCategory.Plus.Q.obj K) = unboundedUnit X RF α K :=
  ((homFunctor X).rightDerivedFunctorPlusToUnbounded_app hC RF α K).symm.trans
    ((homFunctor X).rightDerivedFunctorPlusToUnbounded_cochain_unit hC RF α K)

/-- Let `C` be an abelian category with enough injectives and the indicated Ext groups and
derived categories, and let `X` and `Y` be objects of `C`. Assume every integer-indexed cochain
complex in `C` admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right
derived functor of `(homFunctor X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh`
along `DerivedCategory.Qh` for quasi-isomorphisms, with unit `α`.

The bounded-to-unbounded comparison preserves the two independently computed
$\operatorname{Ext}^1$ readers on the degree-zero complex $Y[0]$. -/
theorem comparison_reader {Y : C} (R : InjectiveResolution Y) :
    (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map (((homFunctor
      X).rightDerivedFunctorPlusUnboundedIso hC RF α).hom.app
        (DerivedCategory.Plus.Q.obj (single Y))) ≫
      (unboundedIso X hC RF α R).hom = (boundedIso X R).hom := by
  letI := unbounded_model_unit_isIso X hC RF α R
  let E := (homFunctor X).rightDerivedFunctorPlusUnboundedIso hC RF α
  let P := single Y
  let I := model R
  let q := augmentation R
  let b := asIso (boundedUnit X I)
  let a := asIso (unboundedUnit X RF α I)
  have hu : b.hom ≫ E.hom.app (DerivedCategory.Plus.Q.obj I) = a.hom :=
    unit_comparison X hC RF α I
  have htail : E.hom.app (DerivedCategory.Plus.Q.obj I) ≫ a.inv = b.inv := by
    apply (cancel_mono a.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hu]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hn : E.hom.app (DerivedCategory.Plus.Q.obj P) ≫ (unbounded RF).map q =
      (bounded X).map q ≫ E.hom.app (DerivedCategory.Plus.Q.obj I) :=
    (E.hom.naturality (DerivedCategory.Plus.Q.map q)).symm
  have ht : E.hom.app (DerivedCategory.Plus.Q.obj P) ≫ (unbounded RF).map q ≫ a.inv =
      (bounded X).map q ≫ b.inv := by
    rw [← Category.assoc, hn, Category.assoc, htail]
  have hm := congrArg (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map ht
  simp only [Functor.map_comp] at hm
  change (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map (E.hom.app
    (DerivedCategory.Plus.Q.obj P)) ≫
      ((DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map ((unbounded RF).map q) ≫
        (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map a.inv ≫ (modelReader X
        R).hom) =
    (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map ((bounded X).map q) ≫
      (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map b.inv ≫ (modelReader X
      R).hom
  simpa only [Category.assoc] using congrArg (fun f => f ≫ (modelReader X R).hom) hm

/-- Let `C` be an abelian category with enough injectives and the indicated Ext groups and
derived categories. For an injective resolution `R` of `Y` and a class `e` in
$\operatorname{Ext}^1_C(X,Y)$,
apply the inverse bounded-below injective-resolution reader to obtain a class in the first
cohomology of the bounded-below right derived Hom functor at $Y[0]$. -/
def boundedClass {Y : C} (R : InjectiveResolution Y) (e : Abelian.Ext.{v} X Y 1) :
    (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).obj ((bounded X).obj (single Y))
      := (boundedIso X R).inv.hom e

include hC in
/-- Let `C` be an abelian category with enough injectives and the indicated Ext groups and
derived categories, and let `X` and `Y` be objects of `C`. Assume every integer-indexed cochain
complex in `C` admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right
derived functor of `(homFunctor X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh`
along `DerivedCategory.Qh` for quasi-isomorphisms, with unit `α`.

A class in $\operatorname{Ext}^1_C(X,Y)$ corresponds to a class in the first cohomology of
the unbounded right derived Hom functor at $Y[0]$, using the supplied injective resolution `R`. -/
def unboundedClass {Y : C} (R : InjectiveResolution Y) (e : Abelian.Ext.{v} X Y 1) :
    (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).obj ((unbounded RF).obj (single
      Y)) := (unboundedIso X hC RF α R).inv.hom e

/-- Let `C` be an abelian category with enough injectives and the indicated Ext groups and
derived categories, and let `X` and `Y` be objects of `C`. Assume every integer-indexed cochain
complex in `C` admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right
derived functor of `(homFunctor X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh`
along `DerivedCategory.Qh` for quasi-isomorphisms, with unit `α`.

The comparison carries the bounded-below class of $e$ to its unbounded class. -/
theorem comparison_class {Y : C} (R : InjectiveResolution Y)
    (e : Abelian.Ext.{v} X Y 1) :
    ((DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map (((homFunctor
      X).rightDerivedFunctorPlusUnboundedIso hC RF α).hom.app
      (DerivedCategory.Plus.Q.obj (single Y)))).hom (boundedClass X R e) =
        unboundedClass X hC RF α R e := by
  let B := boundedIso X R
  let U := unboundedIso X hC RF α R
  apply (Iso.addCommGroupIsoToAddEquiv U).injective
  have hr := ConcreteCategory.congr_hom (comparison_reader X hC RF α R)
    (boundedClass X R e)
  have hB := ConcreteCategory.congr_hom B.inv_hom_id e
  have hU := ConcreteCategory.congr_hom U.inv_hom_id e
  change U.hom.hom
      (((DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map (((homFunctor
        X).rightDerivedFunctorPlusUnboundedIso hC RF α).hom.app
        (DerivedCategory.Plus.Q.obj (single Y)))).hom (B.inv.hom e)) =
    U.hom.hom (U.inv.hom e)
  exact hr.trans (hB.trans hU.symm)

end Unbounded

private theorem termwise_single_one_eq_zero (X Y : C)
    (x : (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).obj ((termwise X).obj (single
      Y))) : x = 0 := by
  let F := homFunctor X
  let K := (F.mapHomologicalComplex (.up ℤ)).obj ((single Y).obj)
  let e : (DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).obj ((termwise X).obj
    (single Y)) ≅
      ((CochainComplex.singleFunctor AddCommGrpCat.{v} 0).obj (F.obj Y)).homology 1 :=
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 1).app K ≪≫
      HomologicalComplex.homologyMapIso
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app Y) 1
  have hz := HomologicalComplex.isZero_single_obj_homology (.up ℤ) 0 (F.obj Y) 1
    (by decide : (1 : ℤ) ≠ 0)
  have hv : e.hom.hom x = 0 := by
    simpa using ConcreteCategory.congr_hom
      (hz.eq_of_src (𝟙 _) 0) (e.hom.hom x)
  apply (Iso.addCommGroupIsoToAddEquiv e).injective
  change e.hom.hom x = e.hom.hom 0
  rw [hv, map_zero]

/-- Let `C` be an abelian category with enough injectives, let `R` be an injective resolution
of `Y`, and let `e` be a nonzero class in $\operatorname{Ext}^1_C(X,Y)$. Then the component at
$Y[0]$ of the unit
`(homFunctor X).rightDerivedFunctorPlusUnit`, which goes from the termwise image of $Y[0]$ under
the Hom functor $\operatorname{Hom}_C(X,-)$ to the bounded-below right derived functor of
$\operatorname{Hom}_C(X,-)$ at $Y[0]$,
is not invertible. -/
theorem not_isIso_boundedUnit_of_ext_one_ne_zero (X : C) {Y : C}
    (R : InjectiveResolution Y) (e : Abelian.Ext.{v} X Y 1) (he : e ≠ 0) :
    ¬ IsIso ((homFunctor X).rightDerivedFunctorPlusUnit.app (single Y)) := by
  intro h
  letI : IsIso ((homFunctor X).rightDerivedFunctorPlusUnit.app (single Y)) := h
  letI : IsIso (boundedUnit X (single Y)) := by
    dsimp only [boundedUnit]
    infer_instance
  let u := asIso ((DerivedCategory.homologyFunctor (AddCommGrpCat.{v}) (1 : ℤ)).map (boundedUnit X
    (single Y)))
  let c := (boundedIso X R).inv.hom e
  have hc : c ≠ 0 := by
    intro hc0
    have hc1 := congrArg (boundedIso X R).hom.hom hc0
    have hi := ConcreteCategory.congr_hom (boundedIso X R).inv_hom_id e
    exact he (hi.symm.trans (hc1.trans (map_zero _)))
  let x := u.inv.hom c
  have hx : x = 0 := termwise_single_one_eq_zero X Y x
  have hc0 : c = 0 := by
    calc
      c = u.hom.hom x := (ConcreteCategory.congr_hom u.inv_hom_id c).symm
      _ = 0 := by rw [hx]; exact map_zero _
  exact hc hc0

end CategoryTheory.BoundedUnboundedExtOne
