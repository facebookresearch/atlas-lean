/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Exact functors and homology on derived categories

An additive exact functor `F : C ⥤ D` commutes with derived-category
homology. The native short-complex homology comparison supplies the
physical cochain comparison, which is descended through localization.
The resulting isomorphism retains the original quotient functor `Q`
and the native exact-functor and homology factorization maps.

The two abelian categories, their morphism universes and their chosen
derived-category universes are independent. No preservation of injective
objects or resolutions is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization

universe uC vC uD vD uA vA wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev exactComplexHomologyComparison (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n ≅
      HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F :=
  isoWhiskerLeft (HomologicalComplex.shortComplexFunctor C (.up ℤ) n)
    (ShortComplex.homologyFunctorIso F)

@[instance_reducible]
private def exactDerivedHomologyLiftingLeft (n : ℤ) :
    Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n) :=
  ⟨(associator DerivedCategory.Q F.mapDerivedCategory
      (DerivedCategory.homologyFunctor D n)).symm ≪≫
    isoWhiskerRight F.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor D n) ≪≫
    associator (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
      (DerivedCategory.homologyFunctor D n) ≪≫
    isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.homologyFunctorFactors D n)⟩

@[instance_reducible]
private def exactDerivedHomologyLiftingRight (n : ℤ) :
    Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C n ⋙ F) :=
  ⟨(associator DerivedCategory.Q (DerivedCategory.homologyFunctor C n) F).symm ≪≫
    isoWhiskerRight (DerivedCategory.homologyFunctorFactors C n) F⟩

/-- The exact functor induced on derived categories commutes naturally
with homology, by localization of the native physical comparison. -/
@[no_expose]
def mapDerivedCategoryHomologyIso (n : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n ≅
      DerivedCategory.homologyFunctor C n ⋙ F := by
  letI := exactDerivedHomologyLiftingLeft F n
  letI := exactDerivedHomologyLiftingRight F n
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ))
    (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
    (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n)
    (DerivedCategory.homologyFunctor C n ⋙ F)
    (exactComplexHomologyComparison F n)

/-- On the original cochain complex, the forward comparison is exactly
the native quotient-factorization maps and short-complex homology map. -/
theorem mapDerivedCategoryHomologyIso_hom_app_Q (K : CochainComplex C ℤ) (n : ℤ) :
    (mapDerivedCategoryHomologyIso F n).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor D n).map
          (F.mapDerivedCategoryFactors.hom.app K) ≫
        (DerivedCategory.homologyFunctorFactors D n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        ((K.sc n).mapHomologyIso F).hom ≫
        F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app K) := by
  let _ := exactDerivedHomologyLiftingLeft F n
  let _ := exactDerivedHomologyLiftingRight F n
  change (Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ))
    (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
    (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n)
    (DerivedCategory.homologyFunctor C n ⋙ F)
    (exactComplexHomologyComparison F n).hom).app (DerivedCategory.Q.obj K) = _
  refine (Localization.liftNatTrans_app ..).trans ?_
  let H := DerivedCategory.homologyFunctor D n
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  let A := H.obj (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K))
  let B := H.obj (DerivedCategory.Q.obj L)
  let W := F.obj (K.homology n)
  let Z := F.obj ((DerivedCategory.homologyFunctor C n).obj (DerivedCategory.Q.obj K))
  let p : A ⟶ B := H.map (F.mapDerivedCategoryFactors.hom.app K)
  let q : B ⟶ L.homology n := (DerivedCategory.homologyFunctorFactors D n).hom.app L
  let c : L.homology n ⟶ W := ((K.sc n).mapHomologyIso F).hom
  let t : W ⟶ Z := F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app K)
  change (𝟙 A ≫ p ≫ 𝟙 B ≫ q) ≫ c ≫ (t ≫ 𝟙 Z) = p ≫ q ≫ c ≫ t
  have hLeft : 𝟙 A ≫ p ≫ 𝟙 B ≫ q = p ≫ q :=
    Eq.trans (Category.id_comp (p ≫ 𝟙 B ≫ q))
      (congrArg (fun k : B ⟶ L.homology n => p ≫ k) (Category.id_comp q))
  exact Eq.trans
    (congrArg (fun k : A ⟶ L.homology n => k ≫ c ≫ (t ≫ 𝟙 Z)) hLeft)
    (Eq.trans (Category.assoc p q (c ≫ t ≫ 𝟙 Z))
      (congrArg (fun k : W ⟶ Z => p ≫ q ≫ c ≫ k) (Category.comp_id t)))

/-- The inverse has the same original quotient and physical coordinates,
in the reverse order. -/
theorem mapDerivedCategoryHomologyIso_inv_app_Q (K : CochainComplex C ℤ) (n : ℤ) :
    (mapDerivedCategoryHomologyIso F n).inv.app (DerivedCategory.Q.obj K) =
      F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K) ≫
        ((K.sc n).mapHomologyIso F).inv ≫
        (DerivedCategory.homologyFunctorFactors D n).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (DerivedCategory.homologyFunctor D n).map
          (F.mapDerivedCategoryFactors.inv.app K) := by
  let _ := exactDerivedHomologyLiftingLeft F n
  let _ := exactDerivedHomologyLiftingRight F n
  change (Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ))
    (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
    (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
    (DerivedCategory.homologyFunctor C n ⋙ F)
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n)
    (exactComplexHomologyComparison F n).inv).app (DerivedCategory.Q.obj K) = _
  refine (Localization.liftNatTrans_app ..).trans ?_
  let H := DerivedCategory.homologyFunctor D n
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  let A := H.obj (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K))
  let B := H.obj (DerivedCategory.Q.obj L)
  let W := F.obj (K.homology n)
  let Z := F.obj ((DerivedCategory.homologyFunctor C n).obj (DerivedCategory.Q.obj K))
  let p : B ⟶ A := H.map (F.mapDerivedCategoryFactors.inv.app K)
  let q : L.homology n ⟶ B := (DerivedCategory.homologyFunctorFactors D n).inv.app L
  let c : W ⟶ L.homology n := ((K.sc n).mapHomologyIso F).inv
  let t : Z ⟶ W := F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K)
  change (𝟙 Z ≫ t) ≫ c ≫ (((q ≫ 𝟙 B) ≫ p) ≫ 𝟙 A) = t ≫ c ≫ q ≫ p
  have hRight : ((q ≫ 𝟙 B) ≫ p) ≫ 𝟙 A = q ≫ p :=
    Eq.trans (Category.comp_id ((q ≫ 𝟙 B) ≫ p))
      (congrArg (fun k : L.homology n ⟶ B => k ≫ p) (Category.comp_id q))
  exact Eq.trans
    (congrArg (fun k : L.homology n ⟶ A => (𝟙 Z ≫ t) ≫ c ≫ k) hRight)
    (congrArg (fun k : Z ⟶ W => k ≫ c ≫ q ≫ p) (Category.id_comp t))

/-- The original cochain quotient square retains the physical homology
comparison, rather than replacing it by a chosen object isomorphism. -/
@[reassoc]
theorem mapDerivedCategoryHomologyIso_Q_square (K : CochainComplex C ℤ) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map
        (F.mapDerivedCategoryFactors.hom.app K) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
      ((K.sc n).mapHomologyIso F).hom =
      (mapDerivedCategoryHomologyIso F n).hom.app (DerivedCategory.Q.obj K) ≫
        F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K) := by
  simp only [mapDerivedCategoryHomologyIso_hom_app_Q, Category.assoc,
    ← F.map_comp, Iso.inv_hom_id_app]
  let H := DerivedCategory.homologyFunctor D n
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  let W := F.obj (K.homology n)
  let p := H.map (F.mapDerivedCategoryFactors.hom.app K)
  let q := (DerivedCategory.homologyFunctorFactors D n).hom.app L
  let c : L.homology n ⟶ W := ((K.sc n).mapHomologyIso F).hom
  have hc : c ≫ F.map (𝟙 (K.homology n)) = c :=
    Eq.trans (congrArg (fun k : W ⟶ W => c ≫ k) (F.map_id (K.homology n)))
      (Category.comp_id c)
  exact congrArg (fun k : L.homology n ⟶ W => p ≫ q ≫ k) hc.symm

/-- The inverse cochain quotient square gives the map needed before
applying a coefficient functor to inverse-image cohomology. -/
@[reassoc]
theorem mapDerivedCategoryHomologyIso_Q_inv_square (K : CochainComplex C ℤ) (n : ℤ) :
    (mapDerivedCategoryHomologyIso F n).inv.app (DerivedCategory.Q.obj K) ≫
      (DerivedCategory.homologyFunctor D n).map
        (F.mapDerivedCategoryFactors.hom.app K) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj K) =
      F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K) ≫
        ((K.sc n).mapHomologyIso F).inv := by
  simp only [mapDerivedCategoryHomologyIso_inv_app_Q, Category.assoc]
  let H := DerivedCategory.homologyFunctor D n
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  let B := H.obj (DerivedCategory.Q.obj L)
  let d := F.mapDerivedCategoryFactors.app K
  let e : B ≅ L.homology n := (DerivedCategory.homologyFunctorFactors D n).app L
  let p := F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K)
  let c : F.obj (K.homology n) ⟶ L.homology n := ((K.sc n).mapHomologyIso F).inv
  have hc : e.inv ≫ H.map d.inv ≫ H.map d.hom ≫ e.hom = 𝟙 (L.homology n) :=
    Eq.trans (congrArg (fun k : B ⟶ L.homology n => e.inv ≫ k)
      ((H.mapIso d).inv_hom_id_assoc e.hom)) e.inv_hom_id
  exact Eq.trans
    (congrArg (fun k : L.homology n ⟶ L.homology n => p ≫ c ≫ k) hc)
    (congrArg (fun k : F.obj (K.homology n) ⟶ L.homology n => p ≫ k) (Category.comp_id c))

/-- The constructed comparison commutes with actual morphisms in the
original derived category. -/
@[reassoc]
theorem mapDerivedCategoryHomologyIso_hom_naturality (n : ℤ)
    {K L : DerivedCategory C} (f : K ⟶ L) :
    (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f) ≫
        (mapDerivedCategoryHomologyIso F n).hom.app L =
      (mapDerivedCategoryHomologyIso F n).hom.app K ≫
        F.map ((DerivedCategory.homologyFunctor C n).map f) :=
  (mapDerivedCategoryHomologyIso F n).hom.naturality f

section Coefficients

variable {A : Type uA} [Category.{vA} A]
  (ΓC : C ⥤ A) (ΓD : D ⥤ A) (τ : ΓC ⟶ F ⋙ ΓD)

/-- The original coefficient transformation applied to cohomology,
followed by the earned inverse-image homology comparison. -/
def derivedCohomologyCoefficientMap (n : ℤ) :
    DerivedCategory.homologyFunctor C n ⋙ ΓC ⟶
      F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n ⋙ ΓD :=
  whiskerLeft (DerivedCategory.homologyFunctor C n) τ ≫
    (associator (DerivedCategory.homologyFunctor C n) F ΓD).inv ≫
    (isoWhiskerRight (mapDerivedCategoryHomologyIso F n).symm ΓD).hom ≫
    (associator F.mapDerivedCategory (DerivedCategory.homologyFunctor D n) ΓD).hom

theorem derivedCohomologyCoefficientMap_app (n : ℤ) (K : DerivedCategory C) :
    (derivedCohomologyCoefficientMap F ΓC ΓD τ n).app K =
      τ.app ((DerivedCategory.homologyFunctor C n).obj K) ≫
        ΓD.map ((mapDerivedCategoryHomologyIso F n).inv.app K) := by
  change τ.app ((DerivedCategory.homologyFunctor C n).obj K) ≫ 𝟙 _ ≫
    ΓD.map ((mapDerivedCategoryHomologyIso F n).inv.app K) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- On the original complex, the same coefficient map is read through
the physical short-complex comparison and the native quotient charts. -/
@[reassoc]
theorem derivedCohomologyCoefficientMap_Q_square (K : CochainComplex C ℤ) (n : ℤ) :
    ΓC.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K) ≫
      τ.app (K.homology n) ≫ ΓD.map (((K.sc n).mapHomologyIso F).inv) =
      (derivedCohomologyCoefficientMap F ΓC ΓD τ n).app (DerivedCategory.Q.obj K) ≫
        ΓD.map ((DerivedCategory.homologyFunctor D n).map
          (F.mapDerivedCategoryFactors.hom.app K) ≫
          (DerivedCategory.homologyFunctorFactors D n).hom.app
            ((F.mapHomologicalComplex (.up ℤ)).obj K)) := by
  simp only [derivedCohomologyCoefficientMap_app, Category.assoc]
  rw [← ΓD.map_comp, mapDerivedCategoryHomologyIso_Q_inv_square, ΓD.map_comp]
  let X := (DerivedCategory.homologyFunctor C n).obj (DerivedCategory.Q.obj K)
  let Y := K.homology n
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  let h : X ⟶ Y := (DerivedCategory.homologyFunctorFactors C n).hom.app K
  let t : F.obj Y ⟶ L.homology n := ((K.sc n).mapHomologyIso F).inv
  have hn : ΓC.map h ≫ τ.app Y = τ.app X ≫ ΓD.map (F.map h) := τ.naturality h
  exact Eq.trans (Category.assoc (ΓC.map h) (τ.app Y) (ΓD.map t)).symm
    (Eq.trans (congrArg (fun k : ΓC.obj X ⟶ ΓD.obj (F.obj Y) => k ≫ ΓD.map t) hn)
      (Category.assoc (τ.app X) (ΓD.map (F.map h)) (ΓD.map t)))

end Coefficients

end CategoryTheory.Functor
