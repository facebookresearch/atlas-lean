/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Cocones on a pointwise cokernel diagram

Let `α : X ⟶ Y` be a morphism of diagrams and let `c` be a cokernel cofork in
the functor category. If each evaluation of `c` is colimiting, a cocone on `Y`
whose legs kill `α` factors uniquely through the diagram `c.pt`. These
factorizations commute with changing the target and with addition of legs.
No condition on the shape of the indexing category is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u vJ uJ

namespace CategoryTheory.Limits.CokernelDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {J : Type uJ} [Category.{vJ} J]
  {X Y : J ⥤ C} {α : X ⟶ Y}
  (c : CokernelCofork α)
  (hc : ∀ j : J, IsColimit (c.map ((evaluation J C).obj j)))

/-- Pointwise cokernel universal properties give the cokernel in the functor category. -/
def pointwiseIsColimit : IsColimit c :=
  evaluationJointlyReflectsColimits c fun j =>
    (c.isColimitMapCoconeEquiv ((evaluation J C).obj j)).symm (hc j)

/-- Compatible legs to a fixed object descend through the cokernel diagram. -/
def descLegs {W : C} (q : Y ⟶ (Functor.const J).obj W) (hq : α ≫ q = 0) :
    c.pt ⟶ (Functor.const J).obj W :=
  (pointwiseIsColimit c hc).desc (CokernelCofork.ofπ q hq)

/-- Precomposing the descended legs with the quotient projection recovers the given legs. -/
@[reassoc]
theorem π_descLegs {W : C} (q : Y ⟶ (Functor.const J).obj W) (hq : α ≫ q = 0) :
    c.π ≫ descLegs c hc q hq = q :=
  (pointwiseIsColimit c hc).fac (CokernelCofork.ofπ q hq) WalkingParallelPair.one

/-- The factorization of compatible legs is unique. -/
theorem descLegs_unique {W : C} (q : Y ⟶ (Functor.const J).obj W) (hq : α ≫ q = 0)
    (z : c.pt ⟶ (Functor.const J).obj W) (hz : c.π ≫ z = q) :
    z = descLegs c hc q hq := by
  apply Cofork.IsColimit.hom_ext (pointwiseIsColimit c hc)
  rw [π_descLegs]
  exact hz

/-- Descending compatible legs commutes with a morphism of their target objects. -/
theorem descLegs_postcompose {W W' : C}
    (q : Y ⟶ (Functor.const J).obj W) (hq : α ≫ q = 0) (a : W ⟶ W') :
    descLegs c hc q hq ≫ (Functor.const J).map a =
      descLegs c hc (q ≫ (Functor.const J).map a)
        (by rw [← Category.assoc, hq, zero_comp]) := by
  apply descLegs_unique c hc
  rw [← Category.assoc, π_descLegs]

/-- Zero legs have zero factorization. -/
@[simp]
theorem descLegs_zero (W : C) :
    descLegs c hc (0 : Y ⟶ (Functor.const J).obj W) (by simp) = 0 := by
  apply Cofork.IsColimit.hom_ext (pointwiseIsColimit c hc)
  simp only [π_descLegs, comp_zero]

/-- Addition of compatible legs is preserved by their factorization. -/
theorem descLegs_add {W : C} (q q' : Y ⟶ (Functor.const J).obj W)
    (hq : α ≫ q = 0) (hq' : α ≫ q' = 0) :
    descLegs c hc (q + q') (by rw [Preadditive.comp_add, hq, hq', add_zero]) =
      descLegs c hc q hq + descLegs c hc q' hq' := by
  apply Cofork.IsColimit.hom_ext (pointwiseIsColimit c hc)
  simp only [π_descLegs, Preadditive.comp_add]

/-- Negating compatible legs negates their factorization. -/
theorem descLegs_neg {W : C} (q : Y ⟶ (Functor.const J).obj W) (hq : α ≫ q = 0) :
    descLegs c hc (-q) (by rw [Preadditive.comp_neg, hq, neg_zero]) =
      -descLegs c hc q hq := by
  apply Cofork.IsColimit.hom_ext (pointwiseIsColimit c hc)
  simp only [π_descLegs, Preadditive.comp_neg]

/-- Maps out of the quotient diagram correspond to compatible cocone legs on `Y`. -/
def compatibleLegsEquiv (W : C) :
    (c.pt ⟶ (Functor.const J).obj W) ≃
      { q : Y ⟶ (Functor.const J).obj W // α ≫ q = 0 } where
  toFun z := ⟨c.π ≫ z, by rw [← Category.assoc, c.condition, zero_comp]⟩
  invFun q := descLegs c hc q.val q.property
  left_inv z := by
    apply Cofork.IsColimit.hom_ext (pointwiseIsColimit c hc)
    rw [π_descLegs]
  right_inv q := by
    apply Subtype.ext
    exact π_descLegs c hc q.val q.property

/-- The forward equivalence uses the quotient projection on every object. -/
@[simp]
theorem compatibleLegsEquiv_apply {W : C} (z : c.pt ⟶ (Functor.const J).obj W) :
    (compatibleLegsEquiv c hc W z).val = c.π ≫ z := rfl

/-- The inverse equivalence is the unique factorization of the compatible legs. -/
@[simp]
theorem compatibleLegsEquiv_symm_apply {W : C}
    (q : { q : Y ⟶ (Functor.const J).obj W // α ≫ q = 0 }) :
    (compatibleLegsEquiv c hc W).symm q = descLegs c hc q.val q.property := rfl

/-- A compatible cocone on `Y` induces a cocone on the quotient diagram. -/
def descCocone (s : Cocone Y) (hs : α ≫ s.ι = 0) : Cocone c.pt where
  pt := s.pt
  ι := descLegs c hc s.ι hs

/-- The descended cocone retains its target object. -/
@[simp]
theorem descCocone_pt (s : Cocone Y) (hs : α ≫ s.ι = 0) :
    (descCocone c hc s hs).pt = s.pt := rfl

/-- The quotient projection followed by the descended cocone gives the original cocone. -/
theorem π_descCocone (s : Cocone Y) (hs : α ≫ s.ι = 0) :
    c.π ≫ (descCocone c hc s hs).ι = s.ι :=
  π_descLegs c hc s.ι hs

/-- The factorization law holds on each leg of the cocone. -/
theorem π_descCocone_app (s : Cocone Y) (hs : α ≫ s.ι = 0) (j : J) :
    c.π.app j ≫ (descCocone c hc s hs).ι.app j = s.ι.app j := by
  exact congrArg (fun q => q.app j) (π_descCocone c hc s hs)

/-- Any compatible cocone with the same target has the descended legs. -/
theorem descCocone_legs_unique (s : Cocone Y) (hs : α ≫ s.ι = 0)
    (q : c.pt ⟶ (Functor.const J).obj s.pt) (hq : c.π ≫ q = s.ι) :
    q = (descCocone c hc s hs).ι :=
  descLegs_unique c hc s.ι hs q hq

/-- A morphism between compatible targets induces the corresponding descended cocone map. -/
def descCoconeMap (s : Cocone Y) (hs : α ≫ s.ι = 0)
    (t : Cocone Y) (ht : α ≫ t.ι = 0) (a : s ⟶ t) :
    descCocone c hc s hs ⟶ descCocone c hc t ht where
  hom := a.hom
  w j := by
    apply Cofork.IsColimit.hom_ext (hc j)
    change c.π.app j ≫ ((descCocone c hc s hs).ι.app j ≫ a.hom) =
      c.π.app j ≫ (descCocone c hc t ht).ι.app j
    rw [← Category.assoc, π_descCocone_app, π_descCocone_app]
    exact a.w j

/-- Descending a cocone morphism retains its map of target objects. -/
@[simp]
theorem descCoconeMap_hom (s : Cocone Y) (hs : α ≫ s.ι = 0)
    (t : Cocone Y) (ht : α ≫ t.ι = 0) (a : s ⟶ t) :
    (descCoconeMap c hc s hs t ht a).hom = a.hom := rfl

end CategoryTheory.Limits.CokernelDiagram
