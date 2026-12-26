/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.CoresolutionSectionsTensorPairing

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD uE vE u w
open CategoryTheory MonoidalCategory

namespace CategoryTheory.Monad

/-- Compatibility of a pairing `μΓ` for `Γ` and a pairing `μI` for `I` with the isomorphisms
`γ : Γ ≅ J ⋙ I` and `β`: for all `F` and `G`, `μΓ F G` followed by `γ` and the map induced by
`β F G` equals `γ ⊗ γ` followed by `μI`. -/
def gammaTensorProperty
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E] [MonoidalCategory E]
    (J : C ⥤ D) (Γ : C ⥤ E) (I : D ⥤ E)
    (τ : C → C → C) (σ : D → D → D)
    (γ : Γ ≅ J ⋙ I)
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (μΓ : ∀ F G, Γ.obj F ⊗ Γ.obj G ⟶ Γ.obj (τ F G))
    (μI : ∀ A B, I.obj A ⊗ I.obj B ⟶ I.obj (σ A B)) : Prop :=
  ∀ F G, μΓ F G ≫ γ.hom.app (τ F G) ≫ I.map (β F G).hom =
    (γ.hom.app F ⊗ₘ γ.hom.app G) ≫ μI (J.obj F) (J.obj G)

end CategoryTheory.Monad
