/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.FullSubcategory

/-!
# Bounded-below injective complexes and the bounded-below right-derived functor

Let C and D be abelian categories, let C have enough injectives, and let
F : C → D be additive. A quasi-isomorphism u : K → J of bounded-below
cochain complexes, with injective terms in J, identifies F(J) with R⁺F(K).
The comparison preserves the derived unit and is natural in commuting
augmentation squares, cochain homotopies, and natural transformations of F.
Applying cohomology gives Hⁿ(F(J)) ≅ Hⁿ(R⁺F(K)) for every integer n.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "QD" => (DerivedCategory.Plus.Q : CochainComplex.Plus D ⥤ DerivedCategory.Plus D)
local notation "HP" => DerivedCategory.Plus.homologyFunctor D

private def injectivePlusLift (J : CochainComplex.Plus C)
    [∀ n : ℤ, Injective (J.obj.X n)] : CochainComplex.Plus (InjectiveObject C) := by
  let b := Classical.choose J.property
  letI : J.obj.IsStrictlyGE b := Classical.choose_spec J.property
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective C) J.obj (fun n => inferInstance)
  refine ⟨L, ⟨b, ?_⟩⟩
  apply (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff
    (K := L) (InjectiveObject.ι C) b).mp
  change J.obj.IsStrictlyGE b
  infer_instance

/-- A bounded-below complex with injective terms is K-injective. -/
theorem boundedInjectiveModel_isKInjective (J : CochainComplex.Plus C)
    [∀ n : ℤ, Injective (J.obj.X n)] : J.obj.IsKInjective := by
  obtain ⟨b, hb⟩ := J.property
  let _ : J.obj.IsStrictlyGE b := hb
  exact CochainComplex.isKInjective_of_injective J.obj b

variable (F : C ⥤ D) [F.Additive]

local instance nativeUnit_isIso_at_injectiveModel (J : CochainComplex.Plus C)
    [∀ n : ℤ, Injective (J.obj.X n)] : IsIso (F.rightDerivedFunctorPlusUnit.app J) := by
  change IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj (injectivePlusLift J)))
  infer_instance

local instance localizedModelUnit_isIso {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] : IsIso ((QC).map u) :=
  Localization.inverts QC (CochainComplex.Plus.quasiIso C) u (by
    change QuasiIso u.hom
    infer_instance)

/-- The unit at J and the inverse of the localized quasi-isomorphism u give F(J) ≅ R⁺F(K). -/
def boundedInjectiveModelDerivedPlusIso {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] :
    (QD).obj (F.mapCochainComplexPlus.obj J) ≅ F.rightDerivedFunctorPlus.obj ((QC).obj K) :=
  asIso (F.rightDerivedFunctorPlusUnit.app J) ≪≫
    (F.rightDerivedFunctorPlus.mapIso (asIso ((QC).map u))).symm

/-- Composing F(u) with the comparison gives the derived unit at K. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_unit {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] :
    (QD).map (F.mapCochainComplexPlus.map u) ≫ (boundedInjectiveModelDerivedPlusIso F u).hom =
      F.rightDerivedFunctorPlusUnit.app K := by
  simp only [boundedInjectiveModelDerivedPlusIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_inv]
  have hNatural :
      (QD).map (F.mapCochainComplexPlus.map u) ≫ F.rightDerivedFunctorPlusUnit.app J =
        F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map ((QC).map u) :=
    F.rightDerivedFunctorPlusUnit.naturality u
  have hCancel : (QC).map u ≫ (asIso ((QC).map u)).inv = 𝟙 ((QC).obj K) := by
    simpa only [asIso_hom] using (asIso ((QC).map u)).hom_inv_id
  rw [← Category.assoc, hNatural, Category.assoc, ← Functor.map_comp, hCancel]
  let R := F.rightDerivedFunctorPlus
  let X := (QC).obj K
  let η : (QD).obj (F.mapCochainComplexPlus.obj K) ⟶ R.obj X :=
    F.rightDerivedFunctorPlusUnit.app K
  exact Eq.trans (congrArg (fun a : R.obj X ⟶ R.obj X => η ≫ a) (R.map_id X))
    (Category.comp_id η)

/-- Composing the comparison with R⁺F(u) gives the derived unit at J. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_localizedUnit
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] :
    (boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map u) =
      F.rightDerivedFunctorPlusUnit.app J := by
  simp only [boundedInjectiveModelDerivedPlusIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_inv]
  have hCancel : (asIso ((QC).map u)).inv ≫ (QC).map u = 𝟙 ((QC).obj J) := by
    simpa only [asIso_hom] using (asIso ((QC).map u)).inv_hom_id
  rw [Category.assoc, ← Functor.map_comp, hCancel]
  let R := F.rightDerivedFunctorPlus
  let X := (QC).obj J
  let η : (QD).obj (F.mapCochainComplexPlus.obj J) ⟶ R.obj X :=
    F.rightDerivedFunctorPlusUnit.app J
  exact Eq.trans (congrArg (fun a : R.obj X ⟶ R.obj X => η ≫ a) (R.map_id X))
    (Category.comp_id η)

private theorem boundedInjectiveModelDerivedPlusIso_naturality_localized
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : (QC).map u ≫ (QC).map g = (QC).map f ≫ (QC).map u') :
    (QD).map (F.mapCochainComplexPlus.map g) ≫ (boundedInjectiveModelDerivedPlusIso F u').hom =
      (boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map f) := by
  apply (cancel_mono (F.rightDerivedFunctorPlus.map ((QC).map u'))).mp
  rw [Category.assoc, boundedInjectiveModelDerivedPlusIso_localizedUnit]
  calc
    (QD).map (F.mapCochainComplexPlus.map g) ≫ F.rightDerivedFunctorPlusUnit.app J' =
        F.rightDerivedFunctorPlusUnit.app J ≫ F.rightDerivedFunctorPlus.map ((QC).map g) :=
      F.rightDerivedFunctorPlusUnit.naturality g
    _ = ((boundedInjectiveModelDerivedPlusIso F u).hom ≫
          F.rightDerivedFunctorPlus.map ((QC).map u)) ≫
          F.rightDerivedFunctorPlus.map ((QC).map g) := by
      rw [boundedInjectiveModelDerivedPlusIso_localizedUnit]
    _ = (boundedInjectiveModelDerivedPlusIso F u).hom ≫
          F.rightDerivedFunctorPlus.map ((QC).map u ≫ (QC).map g) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (boundedInjectiveModelDerivedPlusIso F u).hom ≫
          F.rightDerivedFunctorPlus.map ((QC).map f ≫ (QC).map u') := by rw [h]
    _ = ((boundedInjectiveModelDerivedPlusIso F u).hom ≫
          F.rightDerivedFunctorPlus.map ((QC).map f)) ≫
          F.rightDerivedFunctorPlus.map ((QC).map u') := by
      rw [Functor.map_comp, Category.assoc]

/-- The comparison is natural in a commuting square of augmentations. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_naturality
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : u ≫ g = f ≫ u') :
    (QD).map (F.mapCochainComplexPlus.map g) ≫ (boundedInjectiveModelDerivedPlusIso F u').hom =
      (boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map f) := by
  apply boundedInjectiveModelDerivedPlusIso_naturality_localized F u u' f g
  simpa only [Functor.map_comp] using congrArg (QC).map h

/-- An augmentation square up to cochain homotopy gives the same naturality equation. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_naturality_homotopy
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : Homotopy (u.hom ≫ g.hom) (f.hom ≫ u'.hom)) :
    (QD).map (F.mapCochainComplexPlus.map g) ≫ (boundedInjectiveModelDerivedPlusIso F u').hom =
      (boundedInjectiveModelDerivedPlusIso F u).hom ≫ F.rightDerivedFunctorPlus.map ((QC).map f) := by
  apply boundedInjectiveModelDerivedPlusIso_naturality_localized F u u' f g
  apply DerivedCategory.Plus.ι.map_injective
  change DerivedCategory.Q.map u.hom ≫ DerivedCategory.Q.map g.hom =
    DerivedCategory.Q.map f.hom ≫ DerivedCategory.Q.map u'.hom
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact DerivedCategory.Q_map_eq_of_homotopy C h

private theorem boundedPlus_homology_postcomp
    {K L : CochainComplex.Plus D} {A : DerivedCategory.Plus D}
    (f : K ⟶ L) (g : (QD).obj L ⟶ A) (n : ℤ) :
    homologyMap f.hom n ≫ (DerivedCategory.homologyFunctorFactors D n).inv.app L.obj ≫
        (HP n).map g =
      (DerivedCategory.homologyFunctorFactors D n).inv.app K.obj ≫
        (HP n).map ((QD).map f ≫ g) := by
  let H := HP n
  let eK : K.obj.homology n ⟶ H.obj ((QD).obj K) :=
    (DerivedCategory.homologyFunctorFactors D n).inv.app K.obj
  let eL : L.obj.homology n ⟶ H.obj ((QD).obj L) :=
    (DerivedCategory.homologyFunctorFactors D n).inv.app L.obj
  let v : K.obj.homology n ⟶ L.obj.homology n := homologyMap f.hom n
  let q : H.obj ((QD).obj K) ⟶ H.obj ((QD).obj L) := H.map ((QD).map f)
  let w : H.obj ((QD).obj L) ⟶ H.obj A := H.map g
  have hNat : v ≫ eL = eK ≫ q :=
    (DerivedCategory.homologyFunctorFactors D n).inv.naturality f.hom
  change v ≫ eL ≫ w = eK ≫ H.map ((QD).map f ≫ g)
  exact Eq.trans (Category.assoc v eL w).symm
    (Eq.trans (congrArg (fun z : K.obj.homology n ⟶ H.obj ((QD).obj L) => z ≫ w) hNat)
      (Eq.trans (Category.assoc eK q w)
        (congrArg (fun z : H.obj ((QD).obj K) ⟶ H.obj A => eK ≫ z)
          (H.map_comp ((QD).map f) g).symm)))

private theorem boundedPlus_homology_square
    {K L : CochainComplex.Plus D} {A B : DerivedCategory.Plus D}
    (f : K ⟶ L) (u : (QD).obj K ⟶ A) (v : (QD).obj L ⟶ B)
    (g : A ⟶ B) (h : (QD).map f ≫ v = u ≫ g) (n : ℤ) :
    homologyMap f.hom n ≫ (DerivedCategory.homologyFunctorFactors D n).inv.app L.obj ≫
        (HP n).map v =
      ((DerivedCategory.homologyFunctorFactors D n).inv.app K.obj ≫ (HP n).map u) ≫
        (HP n).map g := by
  let H := HP n
  let eK : K.obj.homology n ⟶ H.obj ((QD).obj K) :=
    (DerivedCategory.homologyFunctorFactors D n).inv.app K.obj
  have hSquare : H.map ((QD).map f ≫ v) = H.map u ≫ H.map g :=
    Eq.trans (congrArg (fun z : (QD).obj K ⟶ B => H.map z) h) (H.map_comp u g)
  exact Eq.trans (boundedPlus_homology_postcomp f v n)
    (Eq.trans (congrArg (fun z : H.obj ((QD).obj K) ⟶ H.obj B => eK ≫ z) hSquare)
      (Category.assoc eK (H.map u) (H.map g)).symm)

/-- Cohomology of the bounded injective complex gives Hⁿ(F(J)) ≅ Hⁿ(R⁺F(K)). -/
def boundedInjectiveModelRightDerivedPlusCohomologyIso
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj J.obj).homology n ≅
      (HP n).obj (F.rightDerivedFunctorPlus.obj ((QC).obj K)) :=
  ((DerivedCategory.homologyFunctorFactors D n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj J.obj)).symm ≪≫
    (HP n).mapIso (boundedInjectiveModelDerivedPlusIso F u)

/-- The cohomology morphism induced by the derived unit at a bounded-below complex. -/
def rightDerivedPlusCohomologyUnit (K : CochainComplex.Plus C) (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology n ⟶
      (HP n).obj (F.rightDerivedFunctorPlus.obj ((QC).obj K)) :=
  (DerivedCategory.homologyFunctorFactors D n).inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
    (HP n).map (F.rightDerivedFunctorPlusUnit.app K)

/-- The cohomology map of F(u) followed by the comparison equals the cohomology unit at K. -/
@[reassoc]
theorem boundedInjectiveModelRightDerivedPlusCohomologyIso_unit
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom) n ≫
        (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom =
      rightDerivedPlusCohomologyUnit F K n := by
  let A := F.mapCochainComplexPlus.obj K
  let B := F.rightDerivedFunctorPlus.obj ((QC).obj K)
  let H := HP n
  let e : A.obj.homology n ⟶ H.obj ((QD).obj A) :=
    (DerivedCategory.homologyFunctorFactors D n).inv.app A.obj
  exact Eq.trans
    (boundedPlus_homology_postcomp (F.mapCochainComplexPlus.map u)
      (boundedInjectiveModelDerivedPlusIso F u).hom n)
    (congrArg (fun z : (QD).obj A ⟶ B => e ≫ H.map z)
      (boundedInjectiveModelDerivedPlusIso_unit F u))

/-- The cohomology comparison is natural in a commuting square of augmentations. -/
@[reassoc]
theorem boundedInjectiveModelRightDerivedPlusCohomologyIso_naturality
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : u ≫ g = f ≫ u') (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫
        (boundedInjectiveModelRightDerivedPlusCohomologyIso F u' n).hom =
      (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom ≫
        (HP n).map (F.rightDerivedFunctorPlus.map ((QC).map f)) := by
  exact boundedPlus_homology_square (F.mapCochainComplexPlus.map g)
    (boundedInjectiveModelDerivedPlusIso F u).hom
    (boundedInjectiveModelDerivedPlusIso F u').hom
    (F.rightDerivedFunctorPlus.map ((QC).map f))
    (boundedInjectiveModelDerivedPlusIso_naturality F u u' f g h) n

/-- The cohomology comparison is natural in augmentation squares up to cochain homotopy. -/
@[reassoc]
theorem boundedInjectiveModelRightDerivedPlusCohomologyIso_naturality_homotopy
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J')
    (h : Homotopy (u.hom ≫ g.hom) (f.hom ≫ u'.hom)) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g.hom) n ≫
        (boundedInjectiveModelRightDerivedPlusCohomologyIso F u' n).hom =
      (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom ≫
        (HP n).map (F.rightDerivedFunctorPlus.map ((QC).map f)) := by
  exact boundedPlus_homology_square (F.mapCochainComplexPlus.map g)
    (boundedInjectiveModelDerivedPlusIso F u).hom
    (boundedInjectiveModelDerivedPlusIso F u').hom
    (F.rightDerivedFunctorPlus.map ((QC).map f))
    (boundedInjectiveModelDerivedPlusIso_naturality_homotopy F u u' f g h) n

/-- The comparison commutes with natural transformations between additive functors. -/
@[reassoc]
theorem boundedInjectiveModelDerivedPlusIso_coefficient
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] :
    (boundedInjectiveModelDerivedPlusIso F u).hom ≫ α.rightDerivedFunctorPlus.app ((QC).obj K) =
      (QD).map (α.mapCochainComplexPlus.app J) ≫ (boundedInjectiveModelDerivedPlusIso G u).hom := by
  simp only [boundedInjectiveModelDerivedPlusIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_inv]
  rw [Category.assoc, α.rightDerivedFunctorPlus.naturality (asIso ((QC).map u)).inv,
    ← Category.assoc, α.rightDerivedFunctorPlus_fac_app J, Category.assoc]

/-- The cohomology comparison commutes with natural transformations between additive functors. -/
@[reassoc]
theorem boundedInjectiveModelRightDerivedPlusCohomologyIso_coefficient
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
    {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app J.obj) n ≫
        (boundedInjectiveModelRightDerivedPlusCohomologyIso G u n).hom =
      (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom ≫
        (HP n).map (α.rightDerivedFunctorPlus.app ((QC).obj K)) := by
  exact boundedPlus_homology_square (α.mapCochainComplexPlus.app J)
    (boundedInjectiveModelDerivedPlusIso F u).hom
    (boundedInjectiveModelDerivedPlusIso G u).hom
    (α.rightDerivedFunctorPlus.app ((QC).obj K))
    (boundedInjectiveModelDerivedPlusIso_coefficient F α u).symm n

/-- The cohomology unit commutes with natural transformations between additive functors. -/
@[reassoc]
theorem rightDerivedPlusCohomologyUnit_coefficient
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (K : CochainComplex.Plus C) (n : ℤ) :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app K.obj) n ≫
        rightDerivedPlusCohomologyUnit G K n =
      rightDerivedPlusCohomologyUnit F K n ≫
        (HP n).map (α.rightDerivedFunctorPlus.app ((QC).obj K)) := by
  exact boundedPlus_homology_square (α.mapCochainComplexPlus.app K)
    (F.rightDerivedFunctorPlusUnit.app K) (G.rightDerivedFunctorPlusUnit.app K)
    (α.rightDerivedFunctorPlus.app ((QC).obj K))
    (α.rightDerivedFunctorPlus_fac_app K).symm n

end CategoryTheory.Functor
