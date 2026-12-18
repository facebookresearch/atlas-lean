/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import MathlibExt.CategoryTheory.Adjunction.MateUniqueness
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Monad base change from an adjunction square

An invertible square of left adjoints with invertible right mate induces strong base
change between the adjunction monads. The unit and multiplication equations follow
from the mate identities. For an exact square with four adjunctions, the invertibility
of the horizontal mate follows from uniqueness of composite right adjoints.

The construction uses Mathlib's mate correspondence and the exact-square API directly.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {L₁ : Functor A B} {R₁ : Functor B A}
  {L₂ : Functor C D} {R₂ : Functor D C}
variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
variable {G : Functor A C} {H : Functor B D}

/-- The invertible monad comparison induced by a square of left adjoints with invertible right
mate.  Its component is `R₂(α)`, followed by the inverse mate at the free object. -/
def monadBaseChangeComparisonIso (alpha : G ⋙ L₂ ≅ L₁ ⋙ H)
    [IsIso (mateEquiv adj₁ adj₂ alpha.hom)] :
    G ⋙ adj₂.toMonad.toFunctor ≅ adj₁.toMonad.toFunctor ⋙ G :=
  (Functor.associator G L₂ R₂).symm ≪≫
    Functor.isoWhiskerRight alpha R₂ ≪≫
      Functor.associator L₁ H R₂ ≪≫
        Functor.isoWhiskerLeft L₁
          (asIso (mateEquiv adj₁ adj₂ alpha.hom)).symm ≪≫
            (Functor.associator L₁ R₁ G).symm

/-- The component of the adjunction-square comparison is
`R₂.map (alpha.hom.app X) ≫ β.inv.app (L₁.obj X)`, where `β` is its invertible right mate. -/
@[simp]
theorem monadBaseChangeComparisonIso_hom_app (alpha : G ⋙ L₂ ≅ L₁ ⋙ H)
    [IsIso (mateEquiv adj₁ adj₂ alpha.hom)] (X : A) :
    (monadBaseChangeComparisonIso adj₁ adj₂ alpha).hom.app X =
      R₂.map (alpha.hom.app X) ≫
        (asIso (mateEquiv adj₁ adj₂ alpha.hom)).inv.app (L₁.obj X) := by
  change
    (((Functor.associator G L₂ R₂).symm ≪≫
      Functor.isoWhiskerRight alpha R₂ ≪≫ Functor.associator L₁ H R₂ ≪≫
      Functor.isoWhiskerLeft L₁ (asIso (mateEquiv adj₁ adj₂ alpha.hom)).symm ≪≫
      (Functor.associator L₁ R₁ G).symm).hom.app X) = _
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.comp_id]

/-- The mate-induced comparison respects the units of the adjunction monads. -/
theorem monadBaseChangeComparisonIso_unit_app (alpha : G ⋙ L₂ ≅ L₁ ⋙ H)
    [IsIso (mateEquiv adj₁ adj₂ alpha.hom)] (X : A) :
    adj₂.toMonad.η.app (G.obj X) ≫
        (monadBaseChangeComparisonIso adj₁ adj₂ alpha).hom.app X =
      G.map (adj₁.toMonad.η.app X) := by
  rw [monadBaseChangeComparisonIso_hom_app]
  change adj₂.unit.app (G.obj X) ≫
      R₂.map (alpha.hom.app X) ≫
        (asIso (mateEquiv adj₁ adj₂ alpha.hom)).inv.app (L₁.obj X) =
    G.map (adj₁.unit.app X)
  have hunit :
      G.map (adj₁.unit.app X) ≫ (mateEquiv adj₁ adj₂ alpha.hom).app (L₁.obj X) =
        adj₂.unit.app (G.obj X) ≫ R₂.map (alpha.hom.app X) := by
    simpa only [Functor.id_obj, Functor.comp_obj] using unit_mateEquiv adj₁ adj₂ alpha.hom X
  rw [← Category.assoc, ← hunit]
  simp

/-- The mate-induced comparison respects the multiplications of the adjunction monads. -/
theorem monadBaseChangeComparisonIso_multiplication_app
    (alpha : G ⋙ L₂ ≅ L₁ ⋙ H)
    [IsIso (mateEquiv adj₁ adj₂ alpha.hom)] (X : A) :
    adj₂.toMonad.μ.app (G.obj X) ≫
        (monadBaseChangeComparisonIso adj₁ adj₂ alpha).hom.app X =
      adj₂.toMonad.map ((monadBaseChangeComparisonIso adj₁ adj₂ alpha).hom.app X) ≫
        (monadBaseChangeComparisonIso adj₁ adj₂ alpha).hom.app (adj₁.toMonad.obj X) ≫
          G.map (adj₁.toMonad.μ.app X) := by
  simp only [monadBaseChangeComparisonIso_hom_app]
  change
    R₂.map (adj₂.counit.app (L₂.obj (G.obj X))) ≫
        (R₂.map (alpha.hom.app X) ≫
          (asIso (mateEquiv adj₁ adj₂ alpha.hom)).inv.app (L₁.obj X)) =
      R₂.map (L₂.map (R₂.map (alpha.hom.app X) ≫
          (asIso (mateEquiv adj₁ adj₂ alpha.hom)).inv.app (L₁.obj X))) ≫
        (R₂.map (alpha.hom.app (R₁.obj (L₁.obj X))) ≫
          (asIso (mateEquiv adj₁ adj₂ alpha.hom)).inv.app
            (L₁.obj (R₁.obj (L₁.obj X)))) ≫
          G.map (R₁.map (adj₁.counit.app (L₁.obj X)))
  let beta := mateEquiv adj₁ adj₂ alpha.hom
  let e := asIso beta
  have hCounit :
      R₂.map (L₂.map (beta.app (L₁.obj X))) ≫
          R₂.map (adj₂.counit.app (H.obj (L₁.obj X))) =
        R₂.map (alpha.hom.app (R₁.obj (L₁.obj X))) ≫
          R₂.map (H.map (adj₁.counit.app (L₁.obj X))) := by
    have h := congrArg R₂.map
      (mateEquiv_counit adj₁ adj₂ alpha.hom (L₁.obj X))
    simpa only [beta, ← R₂.map_comp] using h
  have hInvNatural :
      R₂.map (H.map (adj₁.counit.app (L₁.obj X))) ≫ e.inv.app (L₁.obj X) =
        e.inv.app (L₁.obj (R₁.obj (L₁.obj X))) ≫
          G.map (R₁.map (adj₁.counit.app (L₁.obj X))) := by
    simpa only [beta, e, Functor.comp_obj, Functor.comp_map,
      Functor.id_obj] using
      e.inv.naturality (adj₁.counit.app (L₁.obj X))
  have hCore :
      R₂.map (adj₂.counit.app (H.obj (L₁.obj X))) ≫ e.inv.app (L₁.obj X) =
        R₂.map (L₂.map (e.inv.app (L₁.obj X))) ≫
          R₂.map (alpha.hom.app (R₁.obj (L₁.obj X))) ≫
            e.inv.app (L₁.obj (R₁.obj (L₁.obj X))) ≫
              G.map (R₁.map (adj₁.counit.app (L₁.obj X))) := by
    calc
      _ = R₂.map (L₂.map (e.inv.app (L₁.obj X))) ≫
          (R₂.map (L₂.map (beta.app (L₁.obj X))) ≫
            R₂.map (adj₂.counit.app (H.obj (L₁.obj X)))) ≫
              e.inv.app (L₁.obj X) := by
        simp [beta, e]
      _ = R₂.map (L₂.map (e.inv.app (L₁.obj X))) ≫
          (R₂.map (alpha.hom.app (R₁.obj (L₁.obj X))) ≫
            R₂.map (H.map (adj₁.counit.app (L₁.obj X)))) ≫
              e.inv.app (L₁.obj X) := by
        rw [hCounit]
      _ = R₂.map (L₂.map (e.inv.app (L₁.obj X))) ≫
          (R₂.map (alpha.hom.app (R₁.obj (L₁.obj X))) ≫
            (R₂.map (H.map (adj₁.counit.app (L₁.obj X))) ≫
              e.inv.app (L₁.obj X))) := by simp only [Category.assoc]
      _ = R₂.map (L₂.map (e.inv.app (L₁.obj X))) ≫
          (R₂.map (alpha.hom.app (R₁.obj (L₁.obj X))) ≫
            (e.inv.app (L₁.obj (R₁.obj (L₁.obj X))) ≫
              G.map (R₁.map (adj₁.counit.app (L₁.obj X))))) :=
        congrArg
          (fun q ↦ R₂.map (L₂.map (e.inv.app (L₁.obj X))) ≫
            (R₂.map (alpha.hom.app (R₁.obj (L₁.obj X))) ≫ q))
          hInvNatural
      _ = _ := by rfl
  have hCounitNatural :
      R₂.map (adj₂.counit.app (L₂.obj (G.obj X))) ≫
          R₂.map (alpha.hom.app X) =
        R₂.map (L₂.map (R₂.map (alpha.hom.app X))) ≫
          R₂.map (adj₂.counit.app (H.obj (L₁.obj X))) := by
    simpa only [Functor.map_comp, Functor.comp_obj, Functor.comp_map,
      Functor.id_obj, Functor.id_map] using congrArg R₂.map
      (adj₂.counit.naturality (alpha.hom.app X)).symm
  dsimp only [beta, e] at hCore
  rw [← Category.assoc, hCounitNatural]
  calc
    _ = R₂.map (L₂.map (R₂.map (alpha.hom.app X))) ≫
        (R₂.map (adj₂.counit.app (H.obj (L₁.obj X))) ≫
          (asIso (mateEquiv adj₁ adj₂ alpha.hom)).inv.app (L₁.obj X)) := by
      exact Category.assoc _ _ _
    _ = R₂.map (L₂.map (R₂.map (alpha.hom.app X))) ≫
        (R₂.map (L₂.map
            ((asIso (mateEquiv adj₁ adj₂ alpha.hom)).inv.app (L₁.obj X))) ≫
          R₂.map (alpha.hom.app (R₁.obj (L₁.obj X))) ≫
            (asIso (mateEquiv adj₁ adj₂ alpha.hom)).inv.app
              (L₁.obj (R₁.obj (L₁.obj X))) ≫
                G.map (R₁.map (adj₁.counit.app (L₁.obj X)))) :=
      congrArg (fun q ↦ R₂.map (L₂.map (R₂.map (alpha.hom.app X))) ≫ q) hCore
    _ = _ := by
      rw [L₂.map_comp, R₂.map_comp]
      simp only [Category.assoc]

/-- An invertible square of left adjoints with invertible right mate induces a strong monad
comparison. At `X` it is `R₂.map (alpha.hom.app X)` followed by the inverse mate at `L₁.obj X`. -/
def strongEMBaseChange (alpha : G ⋙ L₂ ≅ L₁ ⋙ H)
    [IsIso (mateEquiv adj₁ adj₂ alpha.hom)] :
    Monad.StrongEMBaseChange adj₁.toMonad adj₂.toMonad G where
  comparison := (monadBaseChangeComparisonIso adj₁ adj₂ alpha).hom
  unit_app := monadBaseChangeComparisonIso_unit_app adj₁ adj₂ alpha
  multiplication_app := monadBaseChangeComparisonIso_multiplication_app adj₁ adj₂ alpha
  comparison_isIso := (monadBaseChangeComparisonIso adj₁ adj₂ alpha).isIso_hom


/-- An exact square of four adjunctions induces strong monad base change. The required
invertibility is a consequence of the iterated-mate theorem. -/
def ExactMateSquare.strongEMBaseChange
    {K : Functor C A} {M : Functor D B}
    (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : ExactMateSquare adjG adjH L₁ L₂) :
    Monad.StrongEMBaseChange adj₁.toMonad adj₂.toMonad G := by
  letI : IsIso (mateEquiv adj₁ adj₂ S.right.hom) :=
    S.isIso_horizontalMate adj₁ adj₂
  exact CategoryTheory.Adjunction.strongEMBaseChange adj₁ adj₂ S.right

end CategoryTheory.Adjunction
