/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.GrothendieckTransport.LocalizationFactor

open CategoryTheory CategoryTheory.Bicategory Pseudofunctor.Grothendieck Localization.Construction

-- The factorization applies in particular to a backward weak arrow.
example {S : Type} [Category.{0} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{1, 2}}
    {W : MorphismProperty (Pseudofunctor.Grothendieck F)}
    (hw : W.IsInvertedBy (Pseudofunctor.Grothendieck.forget F))
    (hv : ∀ ⦃X Y : Pseudofunctor.Grothendieck F⦄ (h : X ⟶ Y), W h →
      ∀ ⦃b : S⦄ (g : Y.base ⟶ b), W (vertical (comparison h g)))
    {X Y : Pseudofunctor.Grothendieck F} (h : X ⟶ Y) (hh : W h) :
    ∃ (g : Y.base ⟶ X.base) (k : W.Q.obj (Y.transport g) ⟶ W.Q.obj X),
      wInv h hh = W.Q.map (Y.transportHom g) ≫ k := by
  obtain ⟨k, _, e⟩ := localization_factor hw hv (X := Y) (Y := X) (wInv h hh)
  exact ⟨_, k, e⟩
