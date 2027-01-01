/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Comparing cones with epic legs

Suppose the vertices and corresponding objects of two cones are isomorphic,
and these isomorphisms commute with the cone legs. If the source legs are epic,
the object isomorphisms are natural and the two limit properties are equivalent.
-/

public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.Limits.Cone

universe u v uJ vJ

variable {J : Type uJ} [Category.{vJ} J] {C : Type u} [Category.{v} C]
variable {F G : J ⥤ C} (c : Cone F) (d : Cone G)
variable (e : c.pt ≅ d.pt) (component : ∀ j, F.obj j ≅ G.obj j)
variable (hepi : ∀ j, Epi (c.π.app j))
variable (comm : ∀ j, c.π.app j ≫ (component j).hom = e.hom ≫ d.π.app j)

/-- The object isomorphisms of compatible cones are natural when the source legs are epic. -/
@[expose]
def diagramIsoOfEpiLegs : F ≅ G :=
  NatIso.ofComponents component (fun {i j} f => by
    let _ : Epi (c.π.app i) := hepi i
    apply (cancel_epi (c.π.app i)).1
    calc
      c.π.app i ≫ F.map f ≫ (component j).hom =
          (c.π.app i ≫ F.map f) ≫ (component j).hom :=
        (Category.assoc (c.π.app i) (F.map f) (component j).hom).symm
      _ = c.π.app j ≫ (component j).hom :=
        congrArg (fun a : c.pt ⟶ F.obj j => a ≫ (component j).hom) (c.w f)
      _ = e.hom ≫ d.π.app j := comm j
      _ = e.hom ≫ d.π.app i ≫ G.map f :=
        congrArg (fun a : d.pt ⟶ G.obj j => e.hom ≫ a) (d.w f).symm
      _ = (e.hom ≫ d.π.app i) ≫ G.map f :=
        (Category.assoc e.hom (d.π.app i) (G.map f)).symm
      _ = (c.π.app i ≫ (component i).hom) ≫ G.map f :=
        congrArg (fun a : c.pt ⟶ G.obj i => a ≫ G.map f) (comm i).symm
      _ = c.π.app i ≫ (component i).hom ≫ G.map f :=
        Category.assoc (c.π.app i) (component i).hom (G.map f))

/-- The diagram comparison has the prescribed components. -/
@[simp]
theorem diagramIsoOfEpiLegs_hom_app (j : J) :
    (diagramIsoOfEpiLegs c d e component hepi comm).hom.app j = (component j).hom :=
  rfl

/-- On the identified diagrams, the cones are isomorphic by the prescribed vertex map. -/
@[expose]
def postcomposeIsoOfEpiLegs :
    (Cone.postcompose (diagramIsoOfEpiLegs c d e component hepi comm).hom).obj c ≅ d :=
  Cone.ext e fun j => by
    change c.π.app j ≫ (diagramIsoOfEpiLegs c d e component hepi comm).hom.app j = e.hom ≫ d.π.app j
    rw [diagramIsoOfEpiLegs_hom_app, comm]

/-- The cone comparison has the prescribed map on vertices. -/
@[simp]
theorem postcomposeIsoOfEpiLegs_hom_hom :
    (postcomposeIsoOfEpiLegs c d e component hepi comm).hom.hom = e.hom :=
  rfl

/-- Transport the limit property through the isomorphism detected by epic cone legs. -/
def isLimitEquivOfEpiLegs : IsLimit c ≃ IsLimit d :=
  IsLimit.equivOfNatIsoOfIso (diagramIsoOfEpiLegs c d e component hepi comm) c d
    (postcomposeIsoOfEpiLegs c d e component hepi comm)

end CategoryTheory.Limits.Cone
