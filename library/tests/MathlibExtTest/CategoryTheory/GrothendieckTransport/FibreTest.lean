/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.GrothendieckTransport.FibreTest

open CategoryTheory CategoryTheory.Bicategory Pseudofunctor.Grothendieck

-- The component over a second arrow is invertible even for noninvertible transports.
example {S : Type} [Category.{0} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{1, 2}}
    {a b : S} (T : F.obj ⟨b⟩ ⥤ Type 2) (X : Pseudofunctor.Grothendieck F)
    (g : X.base ⟶ a) (k : a ⟶ b) :
    IsIso ((((fibreTest T).map (X.transportHom g)).unop.φ k).unop) := by
  have hi := comparison_transportHom_isIso X g k
  exact T.map_isIso (comparison (X.transportHom g) k)
