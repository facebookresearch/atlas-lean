/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Functor.Category



/-!
# Transporting a compatibility square for pairings along a natural isomorphism

Given `γ : Γ ≅ J ⋙ I` and compatible pairings for `Γ` and `I`, a commutative square for `J` applied
to a map out of `τ F G` gives the corresponding square for `Γ` and `I`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD uE vE
open CategoryTheory MonoidalCategory

namespace CategoryTheory.Monad

set_option backward.isDefEq.respectTransparency.types false in
/-- Suppose that `μΓ` and `μI` are compatible through `γ` and `β` (`hΓ`), that `μI` is natural
with respect to `σmap` (`hI`), and that `J` applied to `m : τ F G ⟶ Q` corresponds to
`n : σ A B ⟶ R` under `β`, `a`, `b` and `q` (`hm`). Then `μΓ` followed by `Γ` applied to `m`
corresponds to `μI` followed by `I` applied to `n` under the maps built from `γ`, `a`, `b` and
`q`. -/
theorem binaryPairing_sections_transport
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E] [MonoidalCategory E]
    (J : C ⥤ D) (Γ : C ⥤ E) (I : D ⥤ E)
    (τ : C → C → C) (σ : D → D → D)
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (γ : Γ ≅ J ⋙ I)
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (μΓ : ∀ F G, Γ.obj F ⊗ Γ.obj G ⟶ Γ.obj (τ F G))
    (μI : ∀ A B, I.obj A ⊗ I.obj B ⟶ I.obj (σ A B))
    (hΓ : ∀ F G, μΓ F G ≫ γ.hom.app (τ F G) ≫ I.map (β F G).hom =
      (γ.hom.app F ⊗ₘ γ.hom.app G) ≫ μI (J.obj F) (J.obj G))
    (hI : ∀ {A B A' B' : D} (f : A ⟶ A') (g : B ⟶ B'),
      (I.map f ⊗ₘ I.map g) ≫ μI A' B' = μI A B ≫ I.map (σmap f g))
    {F G Q : C} {A B R : D}
    (a : J.obj F ≅ A) (b : J.obj G ≅ B) (q : J.obj Q ≅ R)
    (m : τ F G ⟶ Q) (n : σ A B ⟶ R)
    (hm : J.map m ≫ q.hom = (β F G).hom ≫ σmap a.hom b.hom ≫ n) :
    μΓ F G ≫ Γ.map m ≫ (γ.hom.app Q ≫ I.map q.hom) =
      ((γ.hom.app F ≫ I.map a.hom) ⊗ₘ (γ.hom.app G ≫ I.map b.hom)) ≫
        (μI A B ≫ I.map n) := by
  have hγ : Γ.map m ≫ γ.hom.app Q = γ.hom.app (τ F G) ≫ I.map (J.map m) :=
    γ.hom.naturality m
  calc
    _ = μΓ F G ≫ γ.hom.app (τ F G) ≫ I.map (J.map m) ≫ I.map q.hom := by
      rw [← Category.assoc (Γ.map m), hγ]
      simp only [Category.assoc]
    _ = μΓ F G ≫ γ.hom.app (τ F G) ≫ I.map (β F G).hom ≫
        I.map (σmap a.hom b.hom) ≫ I.map n := by
      have hi : I.map (J.map m) ≫ I.map q.hom =
          I.map (β F G).hom ≫ I.map (σmap a.hom b.hom) ≫ I.map n := by
        rw [← I.map_comp, hm, I.map_comp, I.map_comp]
      exact congrArg (fun t => μΓ F G ≫ γ.hom.app (τ F G) ≫ t) hi
    _ = (γ.hom.app F ⊗ₘ γ.hom.app G) ≫ μI (J.obj F) (J.obj G) ≫
        I.map (σmap a.hom b.hom) ≫ I.map n := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ I.map (σmap a.hom b.hom) ≫ I.map n) (hΓ F G)
    _ = (γ.hom.app F ⊗ₘ γ.hom.app G) ≫
        (I.map a.hom ⊗ₘ I.map b.hom) ≫ μI A B ≫ I.map n := by
      simpa only [Category.assoc] using congrArg
        (fun t => (γ.hom.app F ⊗ₘ γ.hom.app G) ≫ t ≫ I.map n) (hI a.hom b.hom).symm
    _ = _ := by
      rw [← Category.assoc (γ.hom.app F ⊗ₘ γ.hom.app G),
        MonoidalCategory.tensorHom_comp_tensorHom]

end CategoryTheory.Monad
