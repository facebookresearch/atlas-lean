/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.GrothendieckTransport.LocalizedTest

open CategoryTheory CategoryTheory.Bicategory Pseudofunctor.Grothendieck Localization.Construction

-- An epimorphism dividing a chosen transport satisfies cancellation.
example {S : Type} [Category.{0} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{1, 2}}
    {W : MorphismProperty (Pseudofunctor.Grothendieck F)}
    (hw : W.IsInvertedBy (Pseudofunctor.Grothendieck.forget F))
    (hv : ∀ ⦃X Y : Pseudofunctor.Grothendieck F⦄ (h : X ⟶ Y), W h →
      ∀ ⦃b : S⦄ (g : Y.base ⟶ b), W (vertical (comparison h g)))
    {X Y : Pseudofunctor.Grothendieck F} (h : W.Q.obj X ⟶ W.Q.obj Y) [Epi h]
    (T : F.obj ⟨Y.base⟩ ⥤ Type 2) (hT : W.IsInvertedBy (fibreTest T))
    (e : ∃ l : W.Q.obj Y ⟶ W.Q.obj (X.transport ((lift _ hw).map h)),
      (lift _ hw).map l = 𝟙 Y.base ∧ h ≫ l = W.Q.map (X.transportHom ((lift _ hw).map h))) :
    Nonempty (T.obj (X.transport ((lift _ hw).map h)).fiber ≅ T.obj Y.fiber) := by
  exact localized_test_iso hw h hv e (fun u _ hu ↦ (cancel_epi h).mp
    (hu.trans (Category.comp_id h).symm)) T hT
