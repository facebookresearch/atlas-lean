/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffinePointSections
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Pairs of stack objects and sections

Add a section to each object and require arrows to preserve it. The projection
to the original fibre detects equalities, so the coherence laws descend to
those of the given stack.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AlgebraicGeometry.StackVectorBundles

open CategoryTheory CategoryTheory.Limits Opposite
open StackCycleGeometry StackFibreModels StackAffineModules

variable {S : Scheme.{0}} {X : Stack S}

namespace Sections
open Pseudofunctor.CoGrothendieck

@[expose] public section

variable {M : FPModule X} {T U V : Over S}

/-- For an `FPModule` on a stack over a small scheme, an object of the fibre over a test
scheme together with a compatible family of sections at that object. -/
structure Pair (M : FPModule X) (T : Over S) where
  obj : X.Fibre T
  val : Sections M (point T obj)

/-- View a fibre arrow of a stack over a small scheme as a total arrow using
`Pseudofunctor.CoGrothendieck.ι`. -/
abbrev vert {x y : X.Fibre T} (k : x ⟶ y) : point T x ⟶ point T y :=
  (ι X.toPseudofunctor T).map k

/-- For a slice arrow over a small scheme and a stack object over its target, take
the canonical total arrow
`Pseudofunctor.CoGrothendieck.cartesianLift`. -/
abbrev cart (f : U ⟶ T) (x : X.Fibre T) :
    point U ((pull X f).obj x) ⟶ point T x :=
  cartesianLift (F := X.toPseudofunctor) x f

namespace Pair

instance instCategory : Category.{0} (Pair M T) where
  Hom x y := {k : x.obj ⟶ y.obj // res (vert (X := X) k) y.val = x.val}
  id x := ⟨𝟙 _, by unfold vert; erw [(ι X.toPseudofunctor T).map_id]; exact res_id _⟩
  comp {x y z} k l := ⟨k.val ≫ l.val, by
    unfold vert
    erw [(ι X.toPseudofunctor T).map_comp, res_comp, l.property, k.property]⟩
  id_comp k := Subtype.ext (Category.id_comp _)
  comp_id k := Subtype.ext (Category.comp_id _)
  assoc k l m := Subtype.ext (Category.assoc ..)

/-- Over a test scheme, forget the section of the given `FPModule` on a stack over a
small scheme. -/
def forget (M : FPModule X) (T : Over S) : Pair M T ⥤ X.Fibre T where
  obj x := x.obj
  map f := f.val

/-- For two pairs over the same test scheme, an isomorphism of their stack objects lifts
whenever its forward map preserves the chosen sections of the `FPModule`. -/
def iso {x y : Pair M T} (e : x.obj ≅ y.obj) (h : res (vert (X := X) e.hom) y.val = x.val) :
    x ≅ y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← h, ← res_comp]
    unfold vert
    erw [← (ι X.toPseudofunctor T).map_comp, e.inv_hom_id, (ι X.toPseudofunctor T).map_id]
    exact res_id _⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

instance instGroupoid : IsGroupoid (Pair M T) where
  all_isIso {x y} k := by
    have : IsIso k.val := (X.isGroupoid T).all_isIso _
    exact (iso (x := x) (y := y) (asIso k.val) k.property).isIso_hom

end Pair

/-- For a stack over a small scheme, the vertical and cartesian parts of any total
arrow compose to that arrow, by
`Pseudofunctor.CoGrothendieck.Hom.congr` applied to the left identity law. -/
theorem vert_cart (f : U ⟶ T) {x : X.Fibre T} {y : X.Fibre U} (k : y ⟶ (pull X f).obj x) :
    vert (X := X) k ≫ cart f x = (⟨f, k⟩ : Hom (point U y) (point T x)) := by
  have h := Hom.congr (Category.id_comp (cart (X := X) f x))
  refine Hom.ext _ _ (Category.id_comp _) ?_
  change (k ≫ (𝟙 (point U ((pull X f).obj x)) : point U ((pull X f).obj x) ⟶ _).fiber) ≫ _ = k ≫ _
  rw [Category.assoc]
  refine (congrArg (k ≫ ·) h).trans ?_
  change k ≫ 𝟙 _ ≫ _ = _
  exact congrArg (k ≫ ·) (Category.id_comp _)

theorem cart_natural (f : U ⟶ T) {x y : X.Fibre T} (k : x ⟶ y) :
    vert (X := X) ((pull X f).map k) ≫ cart f y = cart f x ≫ vert (X := X) k := by
  rw [vert_cart]
  symm
  let l : point U ((pull X f).obj x) ⟶ point T y := ⟨f, (pull X f).map k⟩
  have h := Hom.congr (Category.comp_id l)
  refine Hom.ext _ _ (Category.comp_id _) ?_
  change 𝟙 _ ≫ (pull X f).map (k ≫ _) ≫ _ = _
  rw [Category.id_comp, Functor.map_comp, Category.assoc]
  exact h

/-- For an `FPModule` on a stack over a small scheme, reindex pairs along a slice arrow
by restricting their sections along the canonical total arrow. -/
def reindex (M : FPModule X) (f : U ⟶ T) : Pair M T ⥤ Pair M U where
  obj x := ⟨(pull X f).obj x.obj, res (cart f x.obj) x.val⟩
  map {x y} k := ⟨(pull X f).map k.val, by
    change res _ (res _ _) = res _ _
    rw [← res_comp, cart_natural, res_comp, k.property]⟩
  map_id x := Subtype.ext ((pull X f).map_id x.obj)
  map_comp k l := Subtype.ext ((pull X f).map_comp k.val l.val)

end
variable {M : FPModule X} {T U V : Over S}

/-- For an `FPModule` on a stack over a small scheme, reindexing pairs along the identity
of a test scheme preserves the chosen section under the stack unit. -/
@[expose] public def unitIso (M : FPModule X) (T : Over S) : reindex M (𝟙 T) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x => Pair.iso
    ((Cat.Hom.toNatIso (X.toPseudofunctor.mapId ⟨op T⟩)).app x.obj) (by
      have h : vert (X := X) ((X.toPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app x.obj) =
          cart (X := X) (𝟙 T) x.obj := by
        refine Hom.ext _ _ (by rfl) ?_
        simp [vert, cart, ← Cat.Hom₂.comp_app]
      exact congrArg (fun g => res g x.val) h))
    (fun {x y} k => Subtype.ext ((X.toPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.naturality k.val))

/-- For an `FPModule` on a stack over a small scheme, compare successive restrictions of
pairs with restriction along the composite of two maps in the slice. -/
@[expose] public def compIso (M : FPModule X) (f : U ⟶ T) (g : V ⟶ U) :
    reindex M (g ≫ f) ≅ reindex M f ⋙ reindex M g :=
  NatIso.ofComponents (fun x => Pair.iso
    ((Cat.Hom.toNatIso (X.toPseudofunctor.mapComp f.op.toLoc g.op.toLoc)).app x.obj) (by
      change res _ (res _ (res _ _)) = res _ _
      rw [← res_comp, ← res_comp, vert_cart]
      congr 1
      refine Hom.ext _ _ (by rfl) ?_
      simp only [point, Functor.comp_obj, Cat.Hom.comp_toFunctor, Iso.app_hom, cart,
        categoryStruct_comp_base, op_comp, Quiver.Hom.comp_toLoc, categoryStruct_comp_fiber,
        Cat.Hom.toNatIso_hom, eqToHom_refl, Category.comp_id]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      simp [← Cat.Hom₂.comp_app]))
    (fun {x y} k => Subtype.ext
      ((X.toPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.naturality k.val))

open CategoryTheory.Bicategory

/-- Two arrows between pairs for the same `FPModule` over a test scheme are equal if
their underlying fibre maps agree, by `Subtype.ext`. -/
public theorem eq_of_map {x y : Pair M T} {f g : x ⟶ y}
    (h : (Pair.forget M T).map f = (Pair.forget M T).map g) : f = g := Subtype.ext h

/-- For an `FPModule` on a relative stack over a small scheme, the groupoids of
pairs with compatible sections form a pseudofunctor on the same slice site. -/
@[expose] public def pairs (M : FPModule X) :
    Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0,1} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun T => Cat.of (Pair M T.unop))
    (fun f => (reindex M f.unop).toCatHom)
    (fun T => Cat.Hom.isoMk (unitIso M T.unop))
    (fun f g => Cat.Hom.isoMk (compIso M f.unop g.unop)) ?_ ?_ ?_
  · intro a b c d f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply eq_of_map
    have e := X.toPseudofunctor.map₂_associator_app f.toLoc g.toLoc h.toLoc x.obj
    rw [Strict.associator_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app] at e
    rw [Cat.eqToHom_app, eqToHom_map]
    simp only [Cat.Hom₂.comp_app]
    erw [Category.id_comp]
    exact e.symm
  · intro a b f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply eq_of_map
    have e := X.toPseudofunctor.map₂_left_unitor_app f.toLoc x.obj
    rw [Strict.leftUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app] at e
    rw [Cat.eqToHom_app, eqToHom_map]
    simp only [Cat.Hom₂.comp_app]
    erw [Category.comp_id]
    exact e.symm
  · intro a b f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply eq_of_map
    have e := X.toPseudofunctor.map₂_right_unitor_app f.toLoc x.obj
    rw [Strict.rightUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app] at e
    rw [Cat.eqToHom_app, eqToHom_map]
    simp only [Cat.Hom₂.comp_app]
    erw [Category.comp_id (obj := Pair M b.unop)]
    exact e.symm

/-- For an `FPModule` on a stack over a small scheme, forgetting the section of a pair
defines a strong transformation to the given stack. -/
@[expose] public def projection (M : FPModule X) :
    Pseudofunctor.StrongTrans (pairs M) X.toPseudofunctor where
  app a := (Pair.forget M a.as.unop).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro a b f g η
    have he : f = g := Discrete.ext (Discrete.eq_of_hom η)
    subst g
    have e : η = 𝟙 f := Subsingleton.elim _ _
    simp [e]
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext x
    simp
    rfl
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Functor.comp_obj, Iso.refl_hom,
      Category.id_comp, Cat.whiskerLeft_toNatTrans, Functor.whiskerLeft_app, whiskerLeft_id,
      id_whiskerRight, Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans,
      Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app]
    erw [Category.comp_id, Category.comp_id]
    rfl

end Sections
end AlgebraicGeometry.StackVectorBundles
