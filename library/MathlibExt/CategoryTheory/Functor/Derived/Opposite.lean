/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Opposite categories and derived-functor universal properties

Let L : C ⥤ D, F : C ⥤ H and RF : D ⥤ H, with α : F → L ⋙ RF. If RF is a left Kan extension
along L with comparison α, taking opposites gives β : L.op ⋙ RF.op → F.op, using the inverse
composition
comparison followed by α.op. The initial left-extension universal property becomes a terminal
right-extension universal property.

Thus RF.op is a right Kan extension along L.op with comparison β. When L localizes a morphism
property W and RF is
a right derived functor of F, opposite localization makes RF.op a left derived functor of F.op
along W.op. All three category object and morphism universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uD vD uH vH

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {H : Type uH} [Category.{vH} H]
  {L : C ⥤ D} {F : C ⥤ H} (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)

/-- Terminal opposite extension of an initial left Kan extension.

For α : F → L ⋙ RF exhibiting RF as a left Kan extension along L, the right extension
along L.op with functor RF.op and
map β = (Functor.opComp L RF).inv ≫ NatTrans.op α is universal. Opposites turn its original
unique extension morphisms into unique maps to this terminal right extension. -/
def isUniversalOpOfIsLeftKanExtension [RF.IsLeftKanExtension α] :
    (RightExtension.mk RF.op ((Functor.opComp L RF).inv ≫ NatTrans.op α)).IsUniversal := by
  -- For a right extension `E` of `F.op` along `L.op`, with `α : F ⟶ L ⋙ RF`, and
  -- `m : E.left ⟶ RF.op`, the triangle `whiskerLeft L.op m ≫ (opComp L RF).inv ≫ α.op = E.hom`
  -- holds if and only if its unopposite `α ≫ whiskerLeft L m.unop = E.hom.unop` holds.
  have triangle_iff (E : RightExtension L.op F.op) (m : E.left ⟶ RF.op) :
      whiskerLeft L.op m ≫ ((Functor.opComp L RF).inv ≫ NatTrans.op α) = E.hom ↔
        α ≫ whiskerLeft L (NatTrans.unop m) = NatTrans.unop E.hom := by
    rw [← (Functor.opUnopEquiv C H).inverse.map_injective.eq_iff, ← Quiver.Hom.unop_inj.eq_iff]
    change NatTrans.unop (whiskerLeft L.op m ≫ ((Functor.opComp L RF).inv ≫ NatTrans.op α)) =
      NatTrans.unop E.hom ↔ _
    simp [NatTrans.unop_whiskerLeft, Functor.opComp, Functor.unopComp]
    erw [Category.id_comp, Category.comp_id]
    rfl
  let lift (E : RightExtension L.op F.op) :
      E ⟶ RightExtension.mk RF.op ((Functor.opComp L RF).inv ≫ NatTrans.op α) :=
    let δ := RF.descOfIsLeftKanExtension α E.left.unop (NatTrans.unop E.hom)
    CostructuredArrow.homMk (NatTrans.op δ) ((triangle_iff E (NatTrans.op δ)).2
      (RF.descOfIsLeftKanExtension_fac α E.left.unop (NatTrans.unop E.hom)))
  refine IsTerminal.ofUniqueHom lift ?_
  intro E m
  apply CostructuredArrow.hom_ext
  let γ : RF ⟶ E.left.unop := NatTrans.unop m.left
  let δ := RF.descOfIsLeftKanExtension α E.left.unop (NatTrans.unop E.hom)
  have hm : α ≫ whiskerLeft L γ = NatTrans.unop E.hom :=
    (triangle_iff E m.left).1 (CostructuredArrow.w m)
  have hδ : α ≫ whiskerLeft L δ = NatTrans.unop E.hom :=
    RF.descOfIsLeftKanExtension_fac α E.left.unop (NatTrans.unop E.hom)
  have h : γ = δ := RF.hom_ext_of_isLeftKanExtension α γ δ (hm.trans hδ.symm)
  apply NatTrans.ext
  funext X
  apply Quiver.Hom.unop_inj
  exact NatTrans.congr_app h (unop X)

/-- Right Kan extension obtained by taking opposites.

If RF is a left Kan extension of F along L with comparison α : F → L ⋙ RF, then RF.op is
a right Kan extension of F.op along L.op with comparison β : L.op ⋙ RF.op → F.op,
where β is the opposite of α after the composition identification. -/
theorem isRightKanExtension_op [RF.IsLeftKanExtension α] :
    RF.op.IsRightKanExtension ((Functor.opComp L RF).inv ≫ NatTrans.op α) :=
  ⟨⟨isUniversalOpOfIsLeftKanExtension RF α⟩⟩

/-- Opposite transport from a right derived functor to a left derived functor.

Let L : C ⥤ D localize W and RF : D ⥤ H be a right derived functor with α : F → L ⋙ RF. Then
RF.op is a left derived functor along W.op, with comparison (Functor.opComp L RF).inv ≫
NatTrans.op α. The result uses opposite localization and the dual Kan-extension universal
property. -/
theorem isLeftDerivedFunctor_op_of_isRightDerived (W : MorphismProperty C)
    [L.IsLocalization W] [RF.IsRightDerivedFunctor α W] :
    RF.op.IsLeftDerivedFunctor ((Functor.opComp L RF).inv ≫ NatTrans.op α) W.op := by
  let : RF.IsLeftKanExtension α := IsRightDerivedFunctor.isLeftKanExtension RF α W
  exact ⟨isRightKanExtension_op RF α⟩

end CategoryTheory.Functor

end
