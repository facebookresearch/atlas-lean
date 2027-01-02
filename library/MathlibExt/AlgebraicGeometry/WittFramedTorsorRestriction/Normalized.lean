/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Comparison

/-!
# Normalized comparisons on actions

The forward and inverse maps of the action comparison induce the corresponding native composites
on sheaves. The regular action comparison is the identity on represented sections.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open WittDiscTorsorModels MathlibExt.CategoryTheory.SheafTorsorGroupoids

variable {B : Type} [CommRing B] {X A Y C : Over (Spec (.of B))}
  (a : A ⟶ X) (b : C ⟶ Y) (i : Y ⟶ X) (t : C ⟶ A) (G : Over (Spec (.of B))) [GrpObj G]
  (h : yoneda.map b ≫ yoneda.map i = yoneda.map t ≫ yoneda.map a)

variable (w : b ≫ i = t ≫ a) (P : Action (topology B X) (groupSheaf B G X))

/-- The inverse underlying map of the action square. -/
theorem squareIso_inv
    (e : actionPullback G i ⋙ actionPullback G b ≅ actionPullback G a ⋙ actionPullback G t)
    (he : e = squareIso a b i t G h) : (e.inv.app P).val =
    (((baseTopology B).overMapPullbackComp (Type 1) t a).hom.app P.sheaf ≫
      ((baseTopology B).overMapPullbackCongr (Type 1) w).inv.app P.sheaf) ≫
    ((baseTopology B).overMapPullbackComp (Type 1) b i).inv.app P.sheaf :=
  (square_hom i t a b w.symm G h.symm e.symm (congrArg Iso.symm he) P).trans
    (Category.assoc _ _ _).symm

/-- The restricted regular action agrees with the regular action on the new site. -/
theorem regularEq : (actionPullback G t).obj (regularAction B G A) = regularAction B G C := rfl

/-- The pullback of the regular action is the same regular action, section by section. -/
def regularIso : (actionPullback G t).obj (regularAction B G A) ≅ regularAction B G C :=
  Iso.refl _

/-- On the regular action the comparison morphism is just transport along reflexivity. -/
theorem regularIso_hom : (regularIso t G).hom =
    eqToHom (rfl : (actionPullback G t).obj (regularAction B G A) = regularAction B G C) := rfl

/-- Both maps of the regular isomorphism leave each represented group element unchanged. -/
theorem regularIso_sections :
    (∀ (T : (Over C)ᵒᵖ) (x : ULift.{1} (T.unop.left ⟶ G)),
      (regularIso t G).hom.val.hom.app T x = x) ∧
    ∀ (T : (Over C)ᵒᵖ) (x : ULift.{1} (T.unop.left ⟶ G)),
      (regularIso t G).inv.val.hom.app T x = x := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
