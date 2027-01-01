/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.HomotopySingleMapShiftCoherence
public import MathlibExt.CategoryTheory.Shift.SingleFunctorsLiftInverse

/-!
# The actual bounded-homotopy source singleton map respects shifts

The original bounded singleton comparison is the fully faithful preimage
of the native homotopy singleton comparison. Its shift square is lifted
through the original bounded inclusion, using the native singleton lift
and the exact termwise-functor factorization.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor HomologicalComplex

universe uC vC uD vD

private theorem homotopySingleShift_map_ι
    {C : Type uC} [Category.{vC} C] [Abelian C]
    (m a b : ℤ) (hab : m + a = b) (X : C) :
    ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso m a b hab).inv.app X)
        (HomotopyCategory.Plus.ι C) =
      ((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X := by
  let I := HomotopyCategory.Plus.ι C
  let A := (HomotopyCategory.Plus.singleFunctor C a).obj X
  let B := (HomotopyCategory.Plus.singleFunctor C b).obj X
  let s : ShiftedHom A B m :=
    ((HomotopyCategory.Plus.singleFunctors C).shiftIso m a b hab).inv.app X
  let t : ShiftedHom (I.obj A) (I.obj B) m :=
    ((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X
  let T := CategoryTheory.shiftFunctor (HomotopyCategory C (.up ℤ)) m
  have h : ShiftedHom.map s I = 𝟙 (I.obj A) ≫ t ≫ T.map (𝟙 (I.obj B)) :=
    SingleFunctors.map_lift_shiftIso_inv_app (HomotopyCategory.singleFunctors C)
      I (fun n => HomotopyCategory.Plus.singleFunctor C n)
      (fun n => HomotopyCategory.Plus.singleFunctorCompιIso C n) m a b hab X
  change ShiftedHom.map s I = t
  have hMapId : T.map (𝟙 (I.obj B)) = 𝟙 ((I.obj B)⟦m⟧) :=
    T.map_id (I.obj B)
  have ht : t ≫ T.map (𝟙 (I.obj B)) = t :=
    Eq.trans (congrArg (fun k : (I.obj B)⟦m⟧ ⟶ (I.obj B)⟦m⟧ => t ≫ k) hMapId)
      (Category.comp_id (t : I.obj A ⟶ (I.obj B)⟦m⟧))
  exact Eq.trans h (Eq.trans (Category.id_comp _) ht)

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The actual fully faithful preimage of the native singleton map is
compatible with the original bounded singleton shifts. -/
theorem mapBoundedHomotopySingle_shift_coherence (m a b : ℤ) (hab : m + a = b) (X : C) :
    let E : ∀ n : ℤ,
        (F.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.singleFunctor C n).obj X) ≅
          (HomotopyCategory.singleFunctor D n).obj (F.obj X) :=
      fun n => (F.mapHomotopyCategoryFactors (.up ℤ)).app
        ((CochainComplex.singleFunctor C n).obj X) ≪≫
        (HomotopyCategory.quotient D (.up ℤ)).mapIso
          ((singleMapHomologicalComplex F (.up ℤ) n).app X)
    let p : ∀ n : ℤ,
        F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C n).obj X) ≅
          (HomotopyCategory.Plus.singleFunctor D n).obj (F.obj X) :=
      fun n => (HomotopyCategory.Plus.ι D).preimageIso (E n)
    (p a).hom ≫ ((HomotopyCategory.Plus.singleFunctors D).shiftIso m a b hab).inv.app
        (F.obj X) =
      ShiftedHom.map (((HomotopyCategory.Plus.singleFunctors C).shiftIso m a b hab).inv.app X)
        F.mapHomotopyCategoryPlus ≫ (p b).hom⟦m⟧' := by
  dsimp only
  let E : ∀ n : ℤ,
      (F.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.singleFunctor C n).obj X) ≅
        (HomotopyCategory.singleFunctor D n).obj (F.obj X) :=
    fun n => (F.mapHomotopyCategoryFactors (.up ℤ)).app
      ((CochainComplex.singleFunctor C n).obj X) ≪≫
      (HomotopyCategory.quotient D (.up ℤ)).mapIso
        ((singleMapHomologicalComplex F (.up ℤ) n).app X)
  let p : ∀ n : ℤ,
      F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C n).obj X) ≅
        (HomotopyCategory.Plus.singleFunctor D n).obj (F.obj X) :=
    fun n => (HomotopyCategory.Plus.ι D).preimageIso (E n)
  let Ka := (HomotopyCategory.Plus.singleFunctor C a).obj X
  let Kb := (HomotopyCategory.Plus.singleFunctor C b).obj X
  let La := (HomotopyCategory.Plus.singleFunctor D a).obj (F.obj X)
  let Lb := (HomotopyCategory.Plus.singleFunctor D b).obj (F.obj X)
  let s : ShiftedHom Ka Kb m :=
    ((HomotopyCategory.Plus.singleFunctors C).shiftIso m a b hab).inv.app X
  let t : ShiftedHom La Lb m :=
    ((HomotopyCategory.Plus.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X)
  let IC := HomotopyCategory.Plus.ι C
  let ID := HomotopyCategory.Plus.ι D
  have hp (n : ℤ) : ID.map (p n).hom = (E n).hom := by
    let K := F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C n).obj X)
    let L := (HomotopyCategory.Plus.singleFunctor D n).obj (F.obj X)
    let u : ID.obj K ⟶ ID.obj L := (E n).hom
    change ID.map (ID.preimage (X := K) (Y := L) u) = u
    exact ID.map_preimage u
  have hf : ShiftedHom.map (ShiftedHom.map s F.mapHomotopyCategoryPlus) ID =
      ShiftedHom.map (ShiftedHom.map s IC) (F.mapHomotopyCategory (.up ℤ)) := by
    have hComp : ShiftedHom.map s (F.mapHomotopyCategoryPlus ⋙ ID) =
        ShiftedHom.map s (IC ⋙ F.mapHomotopyCategory (.up ℤ)) := by
      have hNative := ShiftedHom.map_naturality_1 s F.mapHomotopyCategoryPlusCompι
      simp only [mapHomotopyCategoryPlusCompι, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
        Iso.refl_inv, Iso.refl_hom, NatTrans.id_app, Functor.map_id,
        Category.comp_id] at hNative
      let w : (F.mapHomotopyCategoryPlus ⋙ ID).obj Ka ⟶
          ((F.mapHomotopyCategoryPlus ⋙ ID).obj Kb)⟦m⟧ :=
        ShiftedHom.map s (F.mapHomotopyCategoryPlus ⋙ ID)
      exact Eq.trans (Category.id_comp w).symm hNative
    exact Eq.trans (ShiftedHom.comp_map s F.mapHomotopyCategoryPlus ID).symm
      (Eq.trans hComp (ShiftedHom.comp_map s IC (F.mapHomotopyCategory (.up ℤ))))
  have h : ID.map (p a).hom ≫ ShiftedHom.map t ID =
      ShiftedHom.map (ShiftedHom.map s F.mapHomotopyCategoryPlus) ID ≫
        (ID.map (p b).hom)⟦m⟧' := by
    rw [hp a, hp b, hf]
    rw [show ShiftedHom.map t ID =
      ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X) from
      homotopySingleShift_map_ι m a b hab (F.obj X)]
    rw [show ShiftedHom.map s IC =
      ((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X from
      homotopySingleShift_map_ι m a b hab X]
    change (E a).hom ≫ ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app
        (F.obj X) =
      ShiftedHom.map (((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X)
        (F.mapHomotopyCategory (.up ℤ)) ≫ (E b).hom⟦m⟧'
    exact F.mapHomotopySingle_shift_coherence m a b hab X
  change (p a).hom ≫ t = ShiftedHom.map s F.mapHomotopyCategoryPlus ≫ (p b).hom⟦m⟧'
  apply ID.map_injective
  apply (cancel_mono ((ID.commShiftIso m).hom.app
    ((HomotopyCategory.Plus.singleFunctor D b).obj (F.obj X)))).1
  change ShiftedHom.map ((p a).hom ≫ t) ID =
    ShiftedHom.map (ShiftedHom.map s F.mapHomotopyCategoryPlus ≫ (p b).hom⟦m⟧') ID
  simpa only [ShiftedHom.map, Functor.map_comp, Category.assoc,
    ID.commShiftIso_hom_naturality] using h

end CategoryTheory.Functor
