/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.GrothendieckTransport.Transport

open CategoryTheory CategoryTheory.Bicategory Pseudofunctor.Grothendieck

-- A transport followed by another one uses an invertible fibre comparison.
example {S : Type} [Category.{0} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{1, 2}}
    (X : Pseudofunctor.Grothendieck F) {a b : S} (g : X.base ⟶ a) (k : a ⟶ b) :
    ∃ i : (X.transport (g ≫ k)).fiber ≅ ((X.transport g).transport k).fiber,
      X.transportHom g ≫ (X.transport g).transportHom k =
        X.transportHom (g ≫ k) ≫ vertical i.hom := by
  have hi := comparison_transportHom_isIso X g k
  exact ⟨@asIso _ _ _ _ _ hi, transport_square (X.transportHom g) k⟩
