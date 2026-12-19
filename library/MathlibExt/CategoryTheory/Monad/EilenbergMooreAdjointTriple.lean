/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Adjoint triples lifted to Eilenberg--Moore categories

For monads `T` on `C` and `S` on `D`, an adjoint triple `L ⊣ M ⊣ R` lifts to their
algebra categories when all three functors have monad comparisons and the two
units and counits are compatible with those comparisons. The algebra adjunctions are
constructed from these equations. The two carrier categories have independent universes.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Monad

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- Monad comparisons and unit/counit compatibility for a carrier adjoint triple. -/
structure EMAdjointTriple (T : Monad C) (S : Monad D)
    (L : C ⥤ D) (M : D ⥤ C) (R : C ⥤ D) where
  /-- The carrier adjoint triple `L ⊣ M ⊣ R`. -/
  adjunctions : Adjunction.Triple L M R
  /-- Monad comparison for the left functor. -/
  leftComparison : EMBaseChange T S L
  /-- Monad comparison for the middle functor. -/
  middleComparison : EMBaseChange S T M
  /-- Monad comparison for the right functor. -/
  rightComparison : EMBaseChange T S R
  /-- Compatibility of the left unit. -/
  leftUnitCompatibility : ∀ X,
    T.map (adjunctions.adj₁.unit.app X) ≫
        (leftComparison.comp
          middleComparison).comparison.app X =
      (EMBaseChange.id T).comparison.app X ≫ adjunctions.adj₁.unit.app (T.obj X)
  /-- Compatibility of the left counit. -/
  leftCounitCompatibility : ∀ X,
    S.map (adjunctions.adj₁.counit.app X) ≫ (EMBaseChange.id S).comparison.app X =
      (middleComparison.comp
        leftComparison).comparison.app X ≫
          adjunctions.adj₁.counit.app (S.obj X)
  /-- Compatibility of the right unit. -/
  rightUnitCompatibility : ∀ X,
    S.map (adjunctions.adj₂.unit.app X) ≫
        (middleComparison.comp
          rightComparison).comparison.app X =
      (EMBaseChange.id S).comparison.app X ≫ adjunctions.adj₂.unit.app (S.obj X)
  /-- Compatibility of the right counit. -/
  rightCounitCompatibility : ∀ X,
    T.map (adjunctions.adj₂.counit.app X) ≫ (EMBaseChange.id T).comparison.app X =
      (rightComparison.comp
        middleComparison).comparison.app X ≫
          adjunctions.adj₂.counit.app (T.obj X)

namespace EMAdjointTriple

variable {T : Monad C} {S : Monad D} {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D}

/-- The adjoint triple on algebra categories obtained by lifting both carrier adjunctions. -/
def lift (A : EMAdjointTriple T S L M R) : Adjunction.Triple
    A.leftComparison.lift A.middleComparison.lift A.rightComparison.lift where
  adj₁ := EMBaseChange.liftAdjunction
    A.leftComparison A.middleComparison
    A.adjunctions.adj₁ A.leftUnitCompatibility A.leftCounitCompatibility
  adj₂ := EMBaseChange.liftAdjunction
    A.middleComparison A.rightComparison
    A.adjunctions.adj₂ A.rightUnitCompatibility A.rightCounitCompatibility

end EMAdjointTriple

end CategoryTheory.Monad
