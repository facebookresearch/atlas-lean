/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.AdjunctionBaseChange
import MathlibExt.CategoryTheory.Monad.KleisliEilenbergMoore

/-!
The identity square of an arbitrary adjunction has an invertible mate without any
idempotence or full-faithfulness hypothesis. Exact four-adjunction squares provide
the other consumer of the mate-induced monad comparison.
-/

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

noncomputable section

namespace CategoryTheory.Adjunction

section IdentitySquare

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {L : C ⥤ D} {R : D ⥤ C}

private def identityLeftSquare (L : C ⥤ D) : 𝟭 C ⋙ L ≅ L ⋙ 𝟭 D :=
  Functor.leftUnitor L ≪≫ (Functor.rightUnitor L).symm

private lemma identityLeftSquare_mate (adj : L ⊣ R) :
    mateEquiv adj adj (identityLeftSquare L).hom =
      (Functor.rightUnitor R).hom ≫ (Functor.leftUnitor R).inv := by
  ext X
  simp [identityLeftSquare, mateEquiv]

private def identityMateBaseChange (adj : L ⊣ R) :
    Monad.StrongEMBaseChange adj.toMonad adj.toMonad (𝟭 C) := by
  letI : IsIso (mateEquiv adj adj (identityLeftSquare L).hom) := by
    rw [identityLeftSquare_mate]
    infer_instance
  exact strongEMBaseChange adj adj (identityLeftSquare L)

-- The construction recovers the identity monad comparison from a genuine mate calculation.
example (adj : L ⊣ R) (X : C) :
    (identityMateBaseChange adj).comparison.app X = 𝟙 (adj.toMonad.obj X) := by
  let _ : IsIso (mateEquiv adj adj (identityLeftSquare L).hom) := by
    rw [identityLeftSquare_mate]
    infer_instance
  change (monadBaseChangeComparisonIso adj adj (identityLeftSquare L)).hom.app X = _
  rw [monadBaseChangeComparisonIso_hom_app]
  change R.map ((identityLeftSquare L).hom.app X) ≫
    (asIso (mateEquiv adj adj (identityLeftSquare L).hom)).inv.app (L.obj X) =
      𝟙 (R.obj (L.obj X))
  simp only [identityLeftSquare_mate]
  simp [identityLeftSquare]

-- The resulting strong comparison supplies free-algebra and Kleisli transport together.
example (adj : L ⊣ R) :
    (identityMateBaseChange adj).kleisliFunctor ⋙ Monad.kleisliToFreeAlgebra adj.toMonad ≅
      Monad.kleisliToFreeAlgebra adj.toMonad ⋙ (identityMateBaseChange adj).lift :=
  (identityMateBaseChange adj).kleisliToFreeAlgebraIso

end IdentitySquare

section ExactSquare

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
variable {K : C ⥤ A} {G : A ⥤ C} {M : D ⥤ B} {H : B ⥤ D}

-- Four independent carrier universes are retained through the exact-square producer.
example (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    Monad.StrongEMBaseChange adj₁.toMonad adj₂.toMonad G :=
  S.strongEMBaseChange adj₁ adj₂

-- The inverse horizontal mate is the uniqueness comparison of the composite right adjoints.
example (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) (X : A) :
    (S.strongEMBaseChange adj₁ adj₂).comparison.app X =
      R₂.map (S.right.hom.app X) ≫
        ((adjG.comp adj₁).rightAdjointUniq
          ((adj₂.comp adjH).ofNatIsoLeft S.left)).inv.app (L₁.obj X) := by
  let _ : IsIso (mateEquiv adj₁ adj₂ S.right.hom) := S.isIso_horizontalMate adj₁ adj₂
  change (monadBaseChangeComparisonIso adj₁ adj₂ S.right).hom.app X = _
  rw [monadBaseChangeComparisonIso_hom_app]
  change R₂.map (S.right.hom.app X) ≫ (S.horizontalMateIso adj₁ adj₂).inv.app (L₁.obj X) = _
  rw [S.horizontalMateIso_inv_eq_rightAdjointUniq_inv]

end ExactSquare

end CategoryTheory.Adjunction
