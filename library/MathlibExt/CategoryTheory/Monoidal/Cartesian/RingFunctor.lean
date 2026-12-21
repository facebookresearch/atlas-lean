/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Transport of internal rings

A strong monoidal functor between braided Cartesian categories sends the additive group and
multiplicative monoid of an internal ring to their image structures. Both distributivity laws are
transported. The braiding of a Cartesian category is necessarily the canonical swap, and the
compatibility of the given monoidal structure of the functor with these swaps follows from its
product comparison, so no braided-functor hypothesis is required.

The ring and commutative-ring functors act on carrier arrows by `F.map`. Natural transformations
between the monoidal functors induce ring transformations with the original components. A natural
isomorphism induces both original carrier components, forward and inverse.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj MonoidalCategory

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]

namespace Functor

/-- In braided Cartesian categories, whose braidings are necessarily the canonical swaps, every
monoidal functor `F` satisfies `μ[F,X,Y] ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫
μ[F,Y,X]` for its own tensor comparison `μ[F]`. -/
@[reassoc]
lemma Monoidal.μ_map_braiding (F : C ⥤ D) [F.Monoidal] (X Y : C) :
    LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ LaxMonoidal.μ F Y X := by
  let braided := Braided.ofChosenFiniteProducts F
  have hMonoidal : braided.toMonoidal = ‹F.Monoidal› := Subsingleton.elim _ _
  have hBraiding := braided.braided X Y
  rw [hMonoidal] at hBraiding
  exact hBraiding

omit [BraidedCategory C] [BraidedCategory D] in
/-- For strong monoidal `F` between Cartesian categories, if `m : A ⊗ B ⟶ B` distributes over
`a : B ⊗ B ⟶ B` on the left, i.e. `(A ◁ a) ≫ m = lift ((A ◁ fst) ≫ m) ((A ◁ snd) ≫ m) ≫ a`, then
the image arrows `μ[F,A,B] ≫ F.map m` and `μ[F,B,B] ≫ F.map a` satisfy the same equation. -/
lemma map_distrib_left (F : C ⥤ D) [F.Monoidal]
    {A B : C} (m : A ⊗ B ⟶ B) (a : B ⊗ B ⟶ B)
    (h : (A ◁ a) ≫ m =
      lift (((A ◁ fst B B) ≫ m)) (((A ◁ snd B B) ≫ m)) ≫ a) :
    (F.obj A ◁ (LaxMonoidal.μ F B B ≫ F.map a)) ≫
        LaxMonoidal.μ F A B ≫ F.map m =
      lift
        ((F.obj A ◁ fst (F.obj B) (F.obj B)) ≫ LaxMonoidal.μ F A B ≫ F.map m)
        ((F.obj A ◁ snd (F.obj B) (F.obj B)) ≫ LaxMonoidal.μ F A B ≫ F.map m) ≫
          LaxMonoidal.μ F B B ≫ F.map a := by
  have hf : A ◁ fst B B = lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B) := by
    ext <;> simp
  have hs : A ◁ snd B B = lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ snd B B) := by
    ext <;> simp
  rw [hf, hs] at h
  have hf' : F.obj A ◁ fst (F.obj B) (F.obj B) =
      lift (fst (F.obj A) _) (snd (F.obj A) (F.obj B ⊗ F.obj B) ≫ fst _ _) := by
    ext <;> simp
  have hs' : F.obj A ◁ snd (F.obj B) (F.obj B) =
      lift (fst (F.obj A) _) (snd (F.obj A) (F.obj B ⊗ F.obj B) ≫ snd _ _) := by
    ext <;> simp
  rw [hf', hs']
  apply (cancel_epi (OplaxMonoidal.δ F A (B ⊗ B) ≫
    (F.obj A ◁ OplaxMonoidal.δ F B B))).1
  simpa only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Monoidal.whiskerLeft_δ_μ_assoc, OplaxMonoidal.δ_natural_right_assoc,
    Monoidal.δ_μ_assoc, Monoidal.lift_μ_assoc, Monoidal.lift_μ, OplaxMonoidal.δ_fst,
    OplaxMonoidal.δ_snd, OplaxMonoidal.δ_fst_assoc, OplaxMonoidal.δ_snd_assoc,
    CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc, CartesianMonoidalCategory.comp_lift_assoc,
    CartesianMonoidalCategory.comp_lift, ← F.map_comp] using congrArg F.map h

omit [BraidedCategory C] [BraidedCategory D] in
/-- For strong monoidal `F` between Cartesian categories, if `m : A ⊗ B ⟶ B` satisfies right
distributivity `(a ▷ B) ≫ m = lift ((fst ▷ B) ≫ m) ((snd ▷ B) ≫ m) ≫ b` over `a : A ⊗ A ⟶ A`
and `b : B ⊗ B ⟶ B`, then the image arrows `μ[F,-,-] ≫ F.map (-)` satisfy the same equation. -/
lemma map_distrib_right (F : C ⥤ D) [F.Monoidal]
    {A B : C} (a : A ⊗ A ⟶ A) (m : A ⊗ B ⟶ B) (b : B ⊗ B ⟶ B)
    (h : (a ▷ B) ≫ m = lift ((fst A A ▷ B) ≫ m) ((snd A A ▷ B) ≫ m) ≫ b) :
    ((LaxMonoidal.μ F A A ≫ F.map a) ▷ F.obj B) ≫
        LaxMonoidal.μ F A B ≫ F.map m =
      lift
        ((fst (F.obj A) (F.obj A) ▷ F.obj B) ≫ LaxMonoidal.μ F A B ≫ F.map m)
        ((snd (F.obj A) (F.obj A) ▷ F.obj B) ≫ LaxMonoidal.μ F A B ≫ F.map m) ≫
          LaxMonoidal.μ F B B ≫ F.map b := by
  have hf : fst A A ▷ B = lift (fst (A ⊗ A) B ≫ fst A A) (snd (A ⊗ A) B) := by
    ext <;> simp
  have hs : snd A A ▷ B = lift (fst (A ⊗ A) B ≫ snd A A) (snd (A ⊗ A) B) := by
    ext <;> simp
  rw [hf, hs] at h
  have hf' : fst (F.obj A) (F.obj A) ▷ F.obj B =
      lift (fst (F.obj A ⊗ F.obj A) (F.obj B) ≫ fst _ _) (snd _ _) := by
    ext <;> simp
  have hs' : snd (F.obj A) (F.obj A) ▷ F.obj B =
      lift (fst (F.obj A ⊗ F.obj A) (F.obj B) ≫ snd _ _) (snd _ _) := by
    ext <;> simp
  rw [hf', hs']
  apply (cancel_epi (OplaxMonoidal.δ F (A ⊗ A) B ≫
    (OplaxMonoidal.δ F A A ▷ F.obj B))).1
  simpa only [Category.assoc, comp_whiskerRight, Monoidal.whiskerRight_δ_μ_assoc,
    OplaxMonoidal.δ_natural_left_assoc, Monoidal.δ_μ_assoc, Monoidal.lift_μ_assoc,
    Monoidal.lift_μ, OplaxMonoidal.δ_fst, OplaxMonoidal.δ_snd,
    OplaxMonoidal.δ_fst_assoc, OplaxMonoidal.δ_snd_assoc,
    CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
    CartesianMonoidalCategory.whiskerRight_fst_assoc,
    CartesianMonoidalCategory.whiskerRight_snd_assoc, CartesianMonoidalCategory.comp_lift_assoc,
    CartesianMonoidalCategory.comp_lift, ← F.map_comp] using congrArg F.map h

/-- For a strong monoidal `F : C ⥤ D` between braided Cartesian categories and `RingObj R`,
the ring on `F.obj R` has zero `ε[F] ≫ F.map ζ[R]`, unit `ε[F] ≫ F.map η[R]`, addition
`μ[F,R,R] ≫ F.map σ[R]`, multiplication `μ[F,R,R] ≫ F.map μ[R]` and negation
`F.map AddGrpObj.neg`. -/
@[reducible]
def ringObjObj (F : C ⥤ D) [F.Monoidal] (R : C) [RingObj R] : RingObj (F.obj R) := by
  letI : AddGrpObj (F.obj R) := addGrpObjObj (F := F)
  letI : IsCommAddMonObj (F.obj R) := by
    constructor
    change (β_ (F.obj R) (F.obj R)).hom ≫ LaxMonoidal.μ F R R ≫ F.map σ[R] =
      LaxMonoidal.μ F R R ≫ F.map σ[R]
    rw [← Monoidal.μ_map_braiding_assoc, ← F.map_comp, IsCommAddMonObj.add_comm]
  letI : MonObj (F.obj R) := monObjObj (F := F) R
  exact
    { toAddGrpObj := inferInstance
      toIsCommAddMonObj := inferInstance
      toMonObj := inferInstance
      mul_add := map_distrib_left F μ[R] σ[R] (RingObj.mul_add R)
      add_mul := map_distrib_right F σ[R] μ[R] σ[R] (RingObj.add_mul R) }

/-- For a strong monoidal `F : C ⥤ D` between braided Cartesian categories and `CommRingObj R`,
the commutative ring on `F.obj R` has the operations of `ringObjObj F R`. -/
@[reducible]
def commRingObjObj (F : C ⥤ D) [F.Monoidal] (R : C) [CommRingObj R] : CommRingObj (F.obj R) := by
  letI : RingObj (F.obj R) := ringObjObj F R
  letI : F.LaxBraided :=
    { toLaxMonoidal := inferInstance
      braided := Monoidal.μ_map_braiding F }
  letI : IsCommMonObj (F.obj R) := isCommMonObj_obj (F := F)
  exact { toRingObj := inferInstance, toIsCommMonObj := inferInstance }

/-- For a strong monoidal `F : C ⥤ D` between braided Cartesian categories, the functor
`RingObjCat C ⥤ RingObjCat D` has object carrier `F.obj R.X`, ring structure `ringObjObj F R.X`
and morphism carrier `F.map f.hom`. -/
@[simps, implicit_reducible]
def mapRingObj (F : C ⥤ D) [F.Monoidal] : RingObjCat C ⥤ RingObjCat D where
  obj R := { X := F.obj R.X, ringObj := ringObjObj F R.X }
  map {_R _S} f :=
    let hAdd : IsAddMonHom (F.map f.hom) := inferInstance
    let hMul : IsMonHom (F.map f.hom) := inferInstance
    { hom := F.map f.hom
      isRingHom := { toIsAddMonHom := hAdd, toIsMonHom := hMul } }
  map_id R := RingObjCat.hom_ext (F.map_id R.X)
  map_comp f g := RingObjCat.hom_ext (F.map_comp f.hom g.hom)

/-- For a strong monoidal `F : C ⥤ D` between braided Cartesian categories, the functor
`CommRingObjCat C ⥤ CommRingObjCat D` has object carrier `F.obj R.X`, ring structure
`commRingObjObj F R.X` and morphism carrier `F.map f.hom`. -/
@[simps, implicit_reducible]
def mapCommRingObj (F : C ⥤ D) [F.Monoidal] : CommRingObjCat C ⥤ CommRingObjCat D where
  obj R := { X := F.obj R.X, commRingObj := commRingObjObj F R.X }
  map {_R _S} f :=
    let hAdd : IsAddMonHom (F.map f.hom) := inferInstance
    let hMul : IsMonHom (F.map f.hom) := inferInstance
    { hom := F.map f.hom
      isRingHom := { toIsAddMonHom := hAdd, toIsMonHom := hMul } }
  map_id R := CommRingObjCat.hom_ext (F.map_id R.X)
  map_comp f g := CommRingObjCat.hom_ext (F.map_comp f.hom g.hom)

/-- For a natural transformation `α : F ⟶ G` between strong monoidal functors of braided Cartesian
categories and an internal ring `R`, the carrier arrow `α.app R.X` preserves zero, addition, unit
and multiplication of the transported rings. -/
lemma isRingHom_app {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) (R : RingObjCat C) :
    IsRingHom (R₁ := (F.mapRingObj.obj R).X) (R₂ := (G.mapRingObj.obj R).X) (α.app R.X) :=
  let fAdd := (mapAddMonNatTrans α).app (.mk R.X)
  let fMul := (mapMonNatTrans α).app (.mk R.X)
  { toIsAddMonHom := fAdd.isAddMonHom_hom
    toIsMonHom := fMul.isMonHom_hom }

/-- For strong monoidal functors `F,G : C ⥤ D` between braided Cartesian categories and a natural
transformation `α : F ⟶ G`, the transformation `F.mapRingObj ⟶ G.mapRingObj` has carrier
component `α.app R.X` at `R`. -/
@[simps, implicit_reducible]
def mapRingObjNatTrans {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) :
    F.mapRingObj ⟶ G.mapRingObj where
  app R := { hom := α.app R.X, isRingHom := isRingHom_app α R }
  naturality _ _ f := RingObjCat.hom_ext (α.naturality f.hom)

/-- For strong monoidal functors `F,G : C ⥤ D` between braided Cartesian categories and a natural
transformation `α : F ⟶ G`, the transformation `F.mapCommRingObj ⟶ G.mapCommRingObj` has carrier
component `α.app R.X` at `R`. -/
@[simps!]
def mapCommRingObjNatTrans {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) :
    F.mapCommRingObj ⟶ G.mapCommRingObj where
  app R :=
    { hom := α.app R.X
      isRingHom := isRingHom_app α ((CommRingObjCat.forget₂RingObjCat C).obj R) }
  naturality _ _ f := CommRingObjCat.hom_ext (α.naturality f.hom)

/-- For strong monoidal functors `F,G : C ⥤ D` between braided Cartesian categories and a natural
isomorphism `e : F ≅ G`, the isomorphism `F.mapRingObj ≅ G.mapRingObj` has forward carrier
`e.hom.app R.X` and inverse carrier `e.inv.app R.X` at `R`. -/
@[simps! hom_app_hom inv_app_hom]
def mapRingObjNatIso {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (e : F ≅ G) :
    F.mapRingObj ≅ G.mapRingObj where
  hom := mapRingObjNatTrans e.hom
  inv := mapRingObjNatTrans e.inv
  hom_inv_id := by
    apply NatTrans.ext
    funext R
    apply RingObjCat.hom_ext
    exact e.hom_inv_id_app R.X
  inv_hom_id := by
    apply NatTrans.ext
    funext R
    apply RingObjCat.hom_ext
    exact e.inv_hom_id_app R.X

/-- For strong monoidal functors `F,G : C ⥤ D` between braided Cartesian categories and a natural
isomorphism `e : F ≅ G`, the isomorphism `F.mapCommRingObj ≅ G.mapCommRingObj` has forward carrier
`e.hom.app R.X` and inverse carrier `e.inv.app R.X` at `R`. -/
@[simps! hom_app_hom inv_app_hom]
def mapCommRingObjNatIso {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (e : F ≅ G) :
    F.mapCommRingObj ≅ G.mapCommRingObj where
  hom := mapCommRingObjNatTrans e.hom
  inv := mapCommRingObjNatTrans e.inv
  hom_inv_id := by
    apply NatTrans.ext
    funext R
    apply CommRingObjCat.hom_ext
    exact e.hom_inv_id_app R.X
  inv_hom_id := by
    apply NatTrans.ext
    funext R
    apply CommRingObjCat.hom_ext
    exact e.inv_hom_id_app R.X

end Functor

end CategoryTheory
