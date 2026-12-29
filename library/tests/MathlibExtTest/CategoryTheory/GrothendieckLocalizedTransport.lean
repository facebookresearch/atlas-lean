/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.GrothendieckLocalizedTransport

/-!
# A test with only fibre isomorphisms inverted
-/

open CategoryTheory CategoryTheory.Pseudofunctor
open MathlibExt.CategoryTheory.GrothendieckLocalizedTransport (weak)
open scoped CategoryTheory.Bicategory

universe u

example {B D : Type u} [SmallCategory B] [SmallCategory D]
    (F : LocallyDiscrete B ⥤ᵖ Cat.{u, u}) (Q : Grothendieck F ⥤ D)
    [Q.IsLocalization (weak F (fun _ => MorphismProperty.isomorphisms _))]
    (p : D ⥤ B) (hp : Q ⋙ p = Grothendieck.forget F)
    {x z : Grothendieck F} (e : Q.obj x ⟶ Q.obj z)
    (hfac : ∀ {y : Grothendieck F} (d : x ⟶ y),
      ComposableArrows.mk₁ (p.map e) = ComposableArrows.mk₁ (p.map (Q.map d)) →
      ∃ l : Q.obj z ⟶ Q.obj y, e ≫ l = Q.map d ∧
        ComposableArrows.mk₁ (p.map l) = ComposableArrows.mk₁ (p.map (𝟙 (Q.obj z))))
    (hcancel : ∀ v : Q.obj z ⟶ Q.obj z, p.map v = 𝟙 _ → e ≫ v = e → v = 𝟙 _) :
    ∃ f : x.base ⟶ z.base, Nonempty ((F.map f.toLoc).toFunctor.obj x.fiber ≅ z.fiber) := by
  obtain ⟨f, hf⟩ := MathlibExt.CategoryTheory.GrothendieckLocalizedTransport.compare F
    (fun _ => MorphismProperty.isomorphisms _) Q p hp
    (by
      intro b x y z l f hl h
      exact IsIso.comp_isIso' hl h)
    (by
      intro b c g x y a h
      have : IsIso a := h
      exact (F.map g.toLoc).toFunctor.map_isIso a) e hfac hcancel
  exact ⟨f, hf (𝟭 _) (by intro i j a ha; exact ha)⟩
