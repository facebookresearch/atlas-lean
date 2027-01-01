/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import MathlibExt.CategoryTheory.GrothendieckTransport.Transport

/-!
# Testing a Grothendieck category in a single fibre

For each base arrow to a fixed object, transport into that fibre and
apply a test functor. A formal coproduct in the opposite category keeps
the indexing function together with all the component maps.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite

universe u v w t a c

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {S : Type u} [Category.{v} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{w, t}}
    {D : Type a} [Category.{c} D] {b : S} (T : F.obj ⟨b⟩ ⥤ D)

/-- The family of test objects indexed by all base arrows into `b`, contravariant
on the indices and covariant on the components. -/
@[expose] public def fibreTest : Grothendieck F ⥤ (FormalCoproduct.{v} Dᵒᵖ)ᵒᵖ where
  obj X := op ⟨X.base ⟶ b, fun g ↦ op (T.obj (X.transport g).fiber)⟩
  map {X Y} h := Quiver.Hom.op
    ⟨fun g ↦ h.base ≫ g, fun g ↦ (T.map (comparison h g)).op⟩
  map_id X := by
    apply Quiver.Hom.unop_inj
    refine FormalCoproduct.hom_ext (funext fun g ↦ Category.id_comp g) fun g ↦ ?_
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, unop_id, FormalCoproduct.category_id_φ, unop_op, eqToHom_unop,
      Quiver.Hom.unop_op, comparison_id, eqToHom_map,
      eqToHom_trans, eqToHom_refl]
    rfl
  map_comp {X Y Z} h k := by
    apply Quiver.Hom.unop_inj
    refine FormalCoproduct.hom_ext (funext fun g ↦ Category.assoc h.base k.base g) fun g ↦ ?_
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, FormalCoproduct.category_comp_φ, FormalCoproduct.category_comp_f,
      unop_op, eqToHom_unop, Quiver.Hom.unop_op, comparison_comp,
      CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

/-- If the base and all tested comparisons of `h` are invertible then so
is its family map, by `FormalCoproduct.isoOfComponents`. -/
public lemma fibreTest_isIso {X Y : Grothendieck F} (h : X ⟶ Y)
    [IsIso h.base] (hT : ∀ g : Y.base ⟶ b, IsIso (T.map (comparison h g))) :
    IsIso ((fibreTest T).map h) := by
  let e : (Y.base ⟶ b) ≃ (X.base ⟶ b) :=
    ⟨fun g ↦ h.base ≫ g, fun g ↦ inv h.base ≫ g,
      fun g ↦ IsIso.inv_hom_id_assoc _ _, fun g ↦ IsIso.hom_inv_id_assoc _ _⟩
  let i : ((fibreTest T).obj Y).unop ≅ ((fibreTest T).obj X).unop :=
    FormalCoproduct.isoOfComponents e (fun g ↦ (@asIso _ _ _ _ _ (hT g)).op)
  exact Iso.isIso_hom i.op

end CategoryTheory.Pseudofunctor.Grothendieck

namespace CategoryTheory.Limits.FormalCoproduct

variable {D : Type a} [Category.{c} D] {X Y Z : FormalCoproduct.{v} D}

/-- Suppose `l` has a section `k` and its composite with `e` agrees with `d`.
At any index `i` fixed by the round trip along `l` and `k`, invertibility
of the component of `d` implies invertibility of that of `l`. -/
public lemma isIso_component_of_retract (l : Y ⟶ Z) (k : Z ⟶ Y) (e : Z ⟶ X) (d : Y ⟶ X)
    (hl : l ≫ e = d) (hk : k ≫ l = 𝟙 Z) (i : Y.I) (hi : k.f (l.f i) = i)
    [IsIso (d.φ i)] : IsIso (l.φ i) := by
  obtain ⟨h, p⟩ := (hom_ext_iff' _ _).mp hl i
  change (l.φ i ≫ e.φ (l.f i)) ≫ _ = _ at p
  let r := e.φ (l.f i) ≫ eqToHom (congrArg X.obj h) ≫ inv (d.φ i)
  have hr : l.φ i ≫ r = 𝟙 _ := by
    dsimp [r]
    rw [← Category.assoc, ← Category.assoc, p, IsIso.hom_inv_id]
  let s := k.φ (l.f i) ≫ eqToHom (congrArg Y.obj hi)
  have hs : s ≫ l.φ i = 𝟙 _ := by
    obtain ⟨_, q⟩ := (hom_ext_iff' _ _).mp hk (l.f i)
    dsimp [s]
    rw [Category.assoc, ← eqToHom_naturality (fun j ↦ l.φ j) hi, ← Category.assoc]
    exact q
  have hrs : r = s := by rw [← Category.id_comp r, ← hs, Category.assoc, hr, Category.comp_id]
  exact ⟨r, hr, hrs.symm ▸ hs⟩

end CategoryTheory.Limits.FormalCoproduct
