/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Stages

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

variable {C : Type*} [Category.{0} C]

example (X : Ind C) (A : C) (f : Ind.yoneda.obj A ⟶ X) :
    ∃ (i : X.presentation.I) (g : A ⟶ X.presentation.F.obj i),
      Ind.yoneda.map g ≫ colimit.ι (X.presentation.F ⋙ Ind.yoneda) i ≫
        X.colimitPresentationCompYoneda.hom = f := by
  have := presentable A
  let e := X.colimitPresentationCompYoneda
  obtain ⟨i, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit (X.presentation.F ⋙ Ind.yoneda)) (f ≫ e.inv)
  change g ≫ colimit.ι (X.presentation.F ⋙ Ind.yoneda) i = f ≫ e.inv at hg
  refine ⟨i, Ind.yoneda.preimage g, ?_⟩
  rw [Functor.map_preimage, ← Category.assoc, hg]
  exact (Category.assoc f e.inv e.hom).trans (by simp)

example [Abelian C] [Abelian (Ind C)] {A : C} {V : Ind C} (p : V ⟶ Ind.yoneda.obj A) [Epi p] :
    ∃ (B : C) (s : Ind.yoneda.obj B ⟶ V), Epi (s ≫ p) := by
  obtain ⟨B, e, _, s, he⟩ := refine_epi p
  exact ⟨B, s, he.symm ▸ inferInstanceAs (Epi (Ind.yoneda.map e))⟩
