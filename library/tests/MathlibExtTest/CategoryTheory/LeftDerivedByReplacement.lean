/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.LeftDerivedByReplacement

open CategoryTheory CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  (Q : C ⥤ D) (W : MorphismProperty C) [Q.IsLocalization W] (T : C ⥤ E)

-- The lift of the composite has the specified comparison, not just an existence instance.
example (P : C ⥤ C) (ε : P ⟶ 𝟭 C) (hε : ∀ X, W (ε.app X))
    (h : W.IsInvertedBy (P ⋙ T)) (hT : ∀ X, IsIso (T.map (ε.app (P.obj X)))) :
    (Localization.lift (P ⋙ T) h Q).IsLeftDerivedFunctor
      ((Localization.fac (P ⋙ T) h Q).hom ≫ whiskerRight ε T) W :=
  isLeftDerivedFunctor_of_replacement W ε _ hε hT

-- The identity replacement suffices when the original functor already inverts `W`.
include Q in
example [W.ContainsIdentities] (h : W.IsInvertedBy T) : T.HasLeftDerivedFunctor W := by
  have := isLeftDerivedFunctor_of_replacement (T := T) W (𝟙 (𝟭 C))
    (Localization.fac T h Q) (fun X => W.id_mem X) (fun X => T.map_isIso (𝟙 X))
  exact HasLeftDerivedFunctor.mk' (Localization.lift T h Q)
    ((Localization.fac T h Q).hom ≫ whiskerRight (𝟙 (𝟭 C)) T)
