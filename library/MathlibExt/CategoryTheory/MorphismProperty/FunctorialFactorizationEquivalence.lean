/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the ATLAS development in PR #6275:
https://github.com/facebookresearch/atlas-lean/blob/cf9dc0e690eabebfa763b01cf3492e08ef822c88/MathlibExt/CategoryTheory/MorphismProperty/FunctorialFactorizationEquivalence.lean
The linked source has the same Meta copyright and ATLAS license as this file.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.Equivalence

/-!
# Original functorial factorization data along an explicit equivalence

The given intermediate functor and natural maps are moved using exactly the
provided inverse, unit and counit. The source category receives no model or
desired factorization as an input.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
noncomputable section
universe vC vD uC uD
open CategoryTheory

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {W₁ W₂ : MorphismProperty D} [W₁.RespectsIso] [W₂.RespectsIso]

/-- Use `Z := e.functor.mapArrow ⋙ data.Z ⋙ e.inverse`. At `f`, write `a := e.functor.mapArrow.obj
f`; the maps are `e.unitIso.hom.app f.left ≫ e.inverse.map (data.i.app a)` and `e.inverse.map
(data.p.app a) ≫ e.unitIso.inv.app f.right`. -/
def ofEquivalence (data : FunctorialFactorizationData W₁ W₂) (e : C ≌ D) :
    FunctorialFactorizationData (W₁.inverseImage e.functor) (W₂.inverseImage e.functor) where
  Z := e.functor.mapArrow ⋙ data.Z ⋙ e.inverse
  i :=
    { app f := e.unitIso.hom.app f.left ≫
        e.inverse.map (data.i.app (e.functor.mapArrow.obj f))
      naturality := by
        intro f g φ
        have hd : e.functor.map φ.left ≫ data.i.app (e.functor.mapArrow.obj g) =
            data.i.app (e.functor.mapArrow.obj f) ≫ data.Z.map (e.functor.mapArrow.map φ) :=
          data.i.naturality (e.functor.mapArrow.map φ)
        have hu : φ.left ≫ e.unitIso.hom.app g.left =
            e.unitIso.hom.app f.left ≫ e.inverse.map (e.functor.map φ.left) := by
          simpa only [Functor.id_map, Functor.comp_map] using e.unitIso.hom.naturality φ.left
        change φ.left ≫ (e.unitIso.hom.app g.left ≫
            e.inverse.map (data.i.app (e.functor.mapArrow.obj g))) =
          (e.unitIso.hom.app f.left ≫ e.inverse.map (data.i.app (e.functor.mapArrow.obj f))) ≫
            e.inverse.map (data.Z.map (e.functor.mapArrow.map φ))
        rw [← Category.assoc, hu]
        rw [Category.assoc, ← e.inverse.map_comp, hd, e.inverse.map_comp, Category.assoc] }
  p :=
    { app f := e.inverse.map (data.p.app (e.functor.mapArrow.obj f)) ≫
        e.unitIso.inv.app f.right
      naturality := by
        intro f g φ
        have hd : data.Z.map (e.functor.mapArrow.map φ) ≫ data.p.app (e.functor.mapArrow.obj g) =
            data.p.app (e.functor.mapArrow.obj f) ≫ e.functor.map φ.right :=
          data.p.naturality (e.functor.mapArrow.map φ)
        have hu : e.inverse.map (e.functor.map φ.right) ≫ e.unitIso.inv.app g.right =
            e.unitIso.inv.app f.right ≫ φ.right := by
          simpa only [Functor.id_map, Functor.comp_map] using e.unitIso.inv.naturality φ.right
        change e.inverse.map (data.Z.map (e.functor.mapArrow.map φ)) ≫
            (e.inverse.map (data.p.app (e.functor.mapArrow.obj g)) ≫ e.unitIso.inv.app g.right) =
          (e.inverse.map (data.p.app (e.functor.mapArrow.obj f)) ≫
            e.unitIso.inv.app f.right) ≫ φ.right
        rw [← Category.assoc, ← e.inverse.map_comp, hd, e.inverse.map_comp,
          Category.assoc, hu, Category.assoc] }
  fac := by
    ext f
    change (e.unitIso.hom.app f.left ≫ e.inverse.map (data.i.app (e.functor.mapArrow.obj f))) ≫
        (e.inverse.map (data.p.app (e.functor.mapArrow.obj f)) ≫ e.unitIso.inv.app f.right) = f.hom
    have hd : data.i.app (e.functor.mapArrow.obj f) ≫ data.p.app (e.functor.mapArrow.obj f) =
        e.functor.map f.hom := data.fac_app
    have hu : f.hom ≫ e.unitIso.hom.app f.right =
        e.unitIso.hom.app f.left ≫ e.inverse.map (e.functor.map f.hom) := by
      simpa only [Functor.id_map, Functor.comp_map] using e.unitIso.hom.naturality f.hom
    rw [Category.assoc, ← Category.assoc (e.inverse.map _) (e.inverse.map _) _,
      ← e.inverse.map_comp, hd, ← Category.assoc, ← hu,
      Category.assoc, e.unitIso.hom_inv_id_app]
    simpa only [Functor.id_obj] using Category.comp_id f.hom
  hi f := by
    have hc : e.functor.map (e.inverse.map (data.i.app (e.functor.mapArrow.obj f))) ≫
        e.counitIso.hom.app (data.Z.obj (e.functor.mapArrow.obj f)) =
      e.counitIso.hom.app (e.functor.obj f.left) ≫ data.i.app (e.functor.mapArrow.obj f) := by
      simpa only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj,
        Arrow.leftFunc_obj, Functor.mapArrow_obj, Arrow.mk_left] using
        e.counitIso.hom.naturality (data.i.app (e.functor.mapArrow.obj f))
    have h : (Iso.refl (e.functor.obj f.left)).hom ≫ data.i.app (e.functor.mapArrow.obj f) =
        e.functor.map (e.unitIso.hom.app f.left ≫
          e.inverse.map (data.i.app (e.functor.mapArrow.obj f))) ≫
        (e.counitIso.app (data.Z.obj (e.functor.mapArrow.obj f))).hom := by
      simp only [Iso.refl_hom, Iso.app_hom, Category.id_comp, Functor.map_comp]
      rw [Category.assoc, hc, ← Category.assoc,
        e.functor_unitIso_comp f.left]
      symm
      simpa only [Arrow.leftFunc_obj, Functor.mapArrow_obj, Arrow.mk_left] using
        Category.id_comp (data.i.app (e.functor.mapArrow.obj f))
    let q : CategoryTheory.Arrow.mk (e.functor.map (e.unitIso.hom.app f.left ≫
        e.inverse.map (data.i.app (e.functor.mapArrow.obj f)))) ≅
        CategoryTheory.Arrow.mk (data.i.app (e.functor.mapArrow.obj f)) :=
      CategoryTheory.Arrow.isoMk (Iso.refl (e.functor.obj f.left))
      (e.counitIso.app (data.Z.obj (e.functor.mapArrow.obj f))) h
    exact (W₁.arrow_mk_iso_iff q).2 (data.hi (e.functor.mapArrow.obj f))
  hp f := by
    have hu : e.functor.map (e.unitIso.inv.app f.right) =
        e.counitIso.hom.app (e.functor.obj f.right) := (e.counit_app_functor f.right).symm
    have hc : e.functor.map (e.inverse.map (data.p.app (e.functor.mapArrow.obj f))) ≫
        e.counitIso.hom.app (e.functor.obj f.right) =
      e.counitIso.hom.app (data.Z.obj (e.functor.mapArrow.obj f)) ≫
        data.p.app (e.functor.mapArrow.obj f) := by
      simpa only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj,
        Arrow.rightFunc_obj, Functor.mapArrow_obj, Arrow.mk_right] using
        e.counitIso.hom.naturality (data.p.app (e.functor.mapArrow.obj f))
    have h : (e.counitIso.app (data.Z.obj (e.functor.mapArrow.obj f))).hom ≫
        data.p.app (e.functor.mapArrow.obj f) =
      e.functor.map (e.inverse.map (data.p.app (e.functor.mapArrow.obj f)) ≫
        e.unitIso.inv.app f.right) ≫ (Iso.refl (e.functor.obj f.right)).hom := by
      simp only [Iso.refl_hom, Iso.app_hom, Functor.map_comp]
      rw [hu]
      have hid := Category.comp_id
        (e.functor.map (e.inverse.map (data.p.app (e.functor.mapArrow.obj f))) ≫
          e.counitIso.hom.app (e.functor.obj f.right))
      simpa only [Functor.id_obj, Functor.comp_obj, Arrow.rightFunc_obj, Functor.mapArrow_obj,
        Arrow.mk_right] using hc.symm.trans hid.symm
    let q : CategoryTheory.Arrow.mk (e.functor.map (e.inverse.map (data.p.app
      (e.functor.mapArrow.obj f)) ≫
        e.unitIso.inv.app f.right)) ≅ CategoryTheory.Arrow.mk (data.p.app (e.functor.mapArrow.obj
          f)) :=
      CategoryTheory.Arrow.isoMk (e.counitIso.app (data.Z.obj (e.functor.mapArrow.obj f)))
      (Iso.refl (e.functor.obj f.right)) h
    exact (W₂.arrow_mk_iso_iff q).2 (data.hp (e.functor.mapArrow.obj f))

/-- `(data.ofEquivalence e).Z = e.functor.mapArrow ⋙ data.Z ⋙ e.inverse`. -/
theorem ofEquivalence_Z (data : FunctorialFactorizationData W₁ W₂) (e : C ≌ D) :
    (data.ofEquivalence e).Z = e.functor.mapArrow ⋙ data.Z ⋙ e.inverse := rfl

/-- The middle object at `f` is `e.inverse.obj (data.Z.obj (e.functor.mapArrow.obj f))`. -/
theorem ofEquivalence_Z_obj (data : FunctorialFactorizationData W₁ W₂) (e : C ≌ D) (f : Arrow C) :
    (data.ofEquivalence e).Z.obj f = e.inverse.obj (data.Z.obj (e.functor.mapArrow.obj f)) := rfl

/-- The middle map on `φ` is `e.inverse.map (data.Z.map (e.functor.mapArrow.map φ))`. -/
theorem ofEquivalence_Z_map (data : FunctorialFactorizationData W₁ W₂) (e : C ≌ D)
    {f g : Arrow C} (φ : f ⟶ g) :
    (data.ofEquivalence e).Z.map φ = e.inverse.map (data.Z.map (e.functor.mapArrow.map φ)) := rfl

/-- The inclusion at `f` is `e.unitIso.hom.app f.left ≫ e.inverse.map (data.i.app
(e.functor.mapArrow.obj f))`. -/
theorem ofEquivalence_i_app (data : FunctorialFactorizationData W₁ W₂) (e : C ≌ D) (f : Arrow C) :
    (data.ofEquivalence e).i.app f = e.unitIso.hom.app f.left ≫
      e.inverse.map (data.i.app (e.functor.mapArrow.obj f)) := rfl

/-- The projection at `f` is `e.inverse.map (data.p.app (e.functor.mapArrow.obj f)) ≫
e.unitIso.inv.app f.right`. -/
theorem ofEquivalence_p_app (data : FunctorialFactorizationData W₁ W₂) (e : C ≌ D) (f : Arrow C) :
    (data.ofEquivalence e).p.app f = e.inverse.map (data.p.app (e.functor.mapArrow.obj f)) ≫
      e.unitIso.inv.app f.right := rfl

/-- The isomorphism `(data.ofEquivalence e).Z ⋙ e.functor ≅ e.functor.mapArrow ⋙ data.Z` has
component `e.counitIso.app (data.Z.obj (e.functor.mapArrow.obj f))`. -/
def ofEquivalenceZComparisonIso (data : FunctorialFactorizationData W₁ W₂) (e : C ≌ D) :
    (data.ofEquivalence e).Z ⋙ e.functor ≅ e.functor.mapArrow ⋙ data.Z :=
  NatIso.ofComponents (fun f => e.counitIso.app (data.Z.obj (e.functor.mapArrow.obj f)))
    (fun φ => by
      change e.functor.map (e.inverse.map (data.Z.map (e.functor.mapArrow.map φ))) ≫
          e.counitIso.hom.app _ = e.counitIso.hom.app _ ≫ data.Z.map (e.functor.mapArrow.map φ)
      simpa only [Functor.comp_map, Functor.id_map] using
        e.counitIso.hom.naturality (data.Z.map (e.functor.mapArrow.map φ)))

/-- For `z := (data.ofEquivalenceZComparisonIso e).hom.app f`, `e.functor.map ((data.ofEquivalence
e).i.app f) ≫ z = data.i.app (e.functor.mapArrow.obj f)`. -/
theorem ofEquivalence_mapped_i (data : FunctorialFactorizationData W₁ W₂)
    (e : C ≌ D) (f : Arrow C) :
    e.functor.map ((data.ofEquivalence e).i.app f) ≫
      (data.ofEquivalenceZComparisonIso e).hom.app f = data.i.app (e.functor.mapArrow.obj f) := by
  change e.functor.map (e.unitIso.hom.app f.left ≫
      e.inverse.map (data.i.app (e.functor.mapArrow.obj f))) ≫
    e.counitIso.hom.app (data.Z.obj (e.functor.mapArrow.obj f)) = _
  have hc : e.functor.map (e.inverse.map (data.i.app (e.functor.mapArrow.obj f))) ≫
      e.counitIso.hom.app (data.Z.obj (e.functor.mapArrow.obj f)) =
    e.counitIso.hom.app (e.functor.obj f.left) ≫ data.i.app (e.functor.mapArrow.obj f) := by
    simpa only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj,
      Arrow.leftFunc_obj, Functor.mapArrow_obj, Arrow.mk_left] using
      e.counitIso.hom.naturality (data.i.app (e.functor.mapArrow.obj f))
  rw [Functor.map_comp, Category.assoc, hc,
    ← Category.assoc, e.functor_unitIso_comp f.left]
  simpa only [Arrow.leftFunc_obj, Functor.mapArrow_obj, Arrow.mk_left] using
    Category.id_comp (data.i.app (e.functor.mapArrow.obj f))

/-- For `z := (data.ofEquivalenceZComparisonIso e).hom.app f`, `z ≫ data.p.app
(e.functor.mapArrow.obj f) = e.functor.map ((data.ofEquivalence e).p.app f)`. -/
theorem ofEquivalence_mapped_p (data : FunctorialFactorizationData W₁ W₂)
    (e : C ≌ D) (f : Arrow C) :
    (data.ofEquivalenceZComparisonIso e).hom.app f ≫ data.p.app (e.functor.mapArrow.obj f) =
      e.functor.map ((data.ofEquivalence e).p.app f) := by
  change e.counitIso.hom.app (data.Z.obj (e.functor.mapArrow.obj f)) ≫ _ =
    e.functor.map (e.inverse.map (data.p.app (e.functor.mapArrow.obj f)) ≫
      e.unitIso.inv.app f.right)
  rw [Functor.map_comp, ← e.counit_app_functor f.right]
  symm
  simpa only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj,
    Arrow.rightFunc_obj, Functor.mapArrow_obj, Arrow.mk_right] using
    e.counitIso.hom.naturality (data.p.app (e.functor.mapArrow.obj f))

end CategoryTheory.MorphismProperty.FunctorialFactorizationData

namespace CategoryTheory.MorphismProperty

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {W₁ W₂ : MorphismProperty D} [W₁.RespectsIso] [W₂.RespectsIso]

/-- Functorial factorization for `W₁.inverseImage e.functor` and `W₂.inverseImage e.functor` is
equivalent to functorial factorization for `W₁` and `W₂`, assuming both respect isomorphisms. -/
theorem hasFunctorialFactorization_inverseImage_iff (e : C ≌ D) :
    HasFunctorialFactorization (W₁.inverseImage e.functor) (W₂.inverseImage e.functor) ↔
      HasFunctorialFactorization W₁ W₂ := by
  constructor
  · rintro ⟨⟨data⟩⟩
    refine ⟨⟨(data.ofEquivalence e.symm).ofLE ?_ ?_⟩⟩
    · intro X Y f hf
      let q : CategoryTheory.Arrow.mk (e.functor.map (e.inverse.map f)) ≅
          CategoryTheory.Arrow.mk f :=
        ((Functor.mapArrowFunctor D D).mapIso e.counitIso).app (CategoryTheory.Arrow.mk f)
      exact (W₁.arrow_mk_iso_iff q).1 hf
    · intro X Y f hf
      let q : CategoryTheory.Arrow.mk (e.functor.map (e.inverse.map f)) ≅
          CategoryTheory.Arrow.mk f :=
        ((Functor.mapArrowFunctor D D).mapIso e.counitIso).app (CategoryTheory.Arrow.mk f)
      exact (W₂.arrow_mk_iso_iff q).1 hf
  · rintro ⟨⟨data⟩⟩
    exact ⟨⟨data.ofEquivalence e⟩⟩

end CategoryTheory.MorphismProperty
