/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-!
# Transport in the Grothendieck category of a pseudofunctor

Factor the composite of an arrow and a chosen transport through
the transport over the composite. Associativity of these factorizations
keeps track of the equalities between base indices.
-/

open CategoryTheory CategoryTheory.Bicategory

universe u v w t

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {S : Type u} [Category.{v} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{w, t}}
    {X Y Z : Grothendieck F} {b : S}

/-- The target over `b` of the specified pseudofunctor transport. -/
public abbrev transport (X : Grothendieck F) (g : X.base ⟶ b) : Grothendieck F :=
  ⟨b, (F.map g.toLoc).toFunctor.obj X.fiber⟩

/-- The arrow with base `g` and identity fibre component. -/
@[expose] public def transportHom (X : Grothendieck F) (g : X.base ⟶ b) :
    X ⟶ X.transport g := ⟨g, 𝟙 _⟩

/-- The vertical arrow given by a map of the fibre, with the unit isomorphism
of the pseudofunctor inserted. -/
@[expose] public def vertical {x y : F.obj ⟨b⟩} (u : x ⟶ y) :
    (⟨b, x⟩ : Grothendieck F) ⟶ ⟨b, y⟩ :=
  ⟨𝟙 _, (F.mapId ⟨b⟩).hom.toNatTrans.app x ≫ u⟩

private lemma comp_vertical {x y : F.obj ⟨b⟩} (h : X ⟶ (⟨b, x⟩ : Grothendieck F))
    (u : x ⟶ y) :
    h ≫ vertical u = (⟨h.base, h.fiber ≫ u⟩ : X ⟶ (⟨b, y⟩ : Grothendieck F)) := by
  have e := Hom.congr (Category.comp_id h).symm
  refine Hom.ext _ _ (Category.comp_id _) ?_
  change _ ≫ _ ≫ _ ≫ _ ≫ u = h.fiber ≫ u
  conv_rhs => rw [e]
  rw [Category.assoc]
  congr 1
  erw [← Category.assoc _ _ u, ← Category.assoc _ _ u]
  rfl

/-- The fibre comparison over a further arrow `g`, including the compositor
of the pseudofunctor. -/
@[expose] public def comparison (h : X ⟶ Y) (g : Y.base ⟶ b) :
    (X.transport (h.base ≫ g)).fiber ⟶ (Y.transport g).fiber :=
  (h ≫ Y.transportHom g).fiber

/-- Transporting the target after `h` factors through transport from the
source over the composite, followed by the vertical comparison. -/
public lemma transport_square (h : X ⟶ Y) (g : Y.base ⟶ b) :
    h ≫ Y.transportHom g =
      X.transportHom (h.base ≫ g) ≫ vertical (comparison h g) := by
  erw [comp_vertical]
  change _ = (⟨h.base ≫ g, 𝟙 _ ≫ comparison h g⟩ : X ⟶ Y.transport g)
  rw [Category.id_comp]
  rfl

/-- The comparison of an identity is the canonical change of base index. -/
public lemma comparison_id (g : X.base ⟶ b) :
    comparison (𝟙 X) g = eqToHom (by
      change (X.transport (𝟙 _ ≫ g)).fiber = _
      rw [Category.id_comp]) := by
  have e := Hom.congr (Category.id_comp (X.transportHom g))
  exact e.trans (Category.comp_id _)

/-- Comparisons compose after identifying the two associations of the
composite base arrow. -/
public lemma comparison_comp (h : X ⟶ Y) (k : Y ⟶ Z) (g : Z.base ⟶ b) :
    comparison (h ≫ k) g =
      eqToHom (by change (X.transport ((h.base ≫ k.base) ≫ g)).fiber = _
                  rw [Category.assoc]) ≫ comparison h (k.base ≫ g) ≫ comparison k g := by
  have e : (h ≫ k) ≫ Z.transportHom g =
      (⟨h.base ≫ k.base ≫ g, comparison h (k.base ≫ g) ≫ comparison k g⟩ :
        X ⟶ Z.transport g) := by
    erw [Category.assoc, transport_square k, ← Category.assoc, comp_vertical]
    rfl
  exact Hom.congr e

/-- The vertical unitor retracts transport over the identity. -/
public lemma transportHom_unit (X : Grothendieck F) :
    X.transportHom (𝟙 _) ≫ vertical ((F.mapId ⟨X.base⟩).hom.toNatTrans.app X.fiber) =
      𝟙 X := by
  erw [comp_vertical]
  change (⟨𝟙 _, 𝟙 _ ≫ _⟩ : X ⟶ X) = _
  erw [Category.id_comp]
  rfl

/-- The comparison of a chosen transport with further transport is
an isomorphism because the compositor is invertible. -/
public lemma comparison_transportHom_isIso {a : S} (X : Grothendieck F)
    (g : X.base ⟶ a) (k : a ⟶ b) : IsIso (comparison (X.transportHom g) k) := by
  change IsIso ((F.mapComp g.toLoc k.toLoc).hom.toNatTrans.app X.fiber ≫
    (F.map k.toLoc).toFunctor.map (𝟙 _) ≫ 𝟙 _)
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  infer_instance

end CategoryTheory.Pseudofunctor.Grothendieck
