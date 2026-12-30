/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstructibleComplexesProperPushforward

/-!
# Tests for proper direct image of bounded constructible complexes

Check iterated direct images, the cohomology sheaves of a direct image, and the direct image to
the point `Spec ℂ` of a complex on a proper complex variety.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ConstructibleComplexesProperPushforward

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k] (X Y Z : ComplexScheme) [IsComplexVariety X] [IsComplexVariety Y]
  [IsComplexVariety Z] (f : X ⟶ Y) [IsProper f.left]
  (K : DerivedCategory.Plus (CoefficientSheaf k (space X)))
  (hK : ConstructibleComplexes.boundedConstructible k X (DerivedCategory.Plus.ι.obj K))

include hK

/-- The direct image under two proper morphisms in turn is bounded constructible. -/
example (g : Y ⟶ Z) [IsProper g.left] :
    ConstructibleComplexes.boundedConstructible k Z ((derivedPushforwardPlus k g).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) (spaceMap f)).rightDerivedFunctorPlus.obj K)) :=
  constructible_proper_pushforward k Y Z g _ (constructible_proper_pushforward k X Y f K hK)

/-- The cohomology sheaves `Rʲf_* K` vanish outside a bounded range of degrees. -/
example : ∃ a b : ℤ, ∀ j : ℤ, j < a ∨ b < j →
    IsZero ((DerivedCategory.homologyFunctor _ j).obj ((derivedPushforwardPlus k f).obj K)) :=
  (constructible_proper_pushforward k X Y f K hK).1

/-- The cohomology sheaves `Rʲf_* K` restrict to finite-rank local systems on the strata of a
common stratification of the target. -/
example : ∃ S : AlgebraicStratification Y, ∀ a j,
    ConstructibleComplexes.IsFiniteRankLocalSystem k (space (S.stratum a))
      ((ConstructibleComplexes.pullback k (spaceMap (S.inclusion a))).obj
        ((DerivedCategory.homologyFunctor _ j).obj ((derivedPushforwardPlus k f).obj K))) :=
  (constructible_proper_pushforward k X Y f K hK).2

/-- The point `Spec ℂ`, as a scheme over itself. -/
abbrev point : ComplexScheme := Over.mk (𝟙 (Spec (.of ℂ)))

instance instIsComplexVarietyPoint : IsComplexVariety point :=
  have : IsReduced point.left := inferInstanceAs (IsReduced (Spec (.of ℂ)))
  have : IsSeparated point.hom := inferInstanceAs (IsSeparated (𝟙 (Spec (.of ℂ))))
  have : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  have : QuasiCompact point.hom := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  IsComplexVariety.of_isReduced point

/-- The structure morphism of a scheme over `ℂ`, as a morphism to the point. -/
abbrev toPoint (X : ComplexScheme) : X ⟶ point := Over.homMk X.hom (Category.comp_id _)

/-- The direct image to the point of a bounded constructible complex on a proper complex variety
is bounded constructible. -/
example [IsProper X.hom] : ConstructibleComplexes.boundedConstructible k point
    ((derivedPushforwardPlus k (toPoint X)).obj K) :=
  have : IsProper (toPoint X).left := inferInstanceAs (IsProper X.hom)
  constructible_proper_pushforward k X point _ K hK

end MathlibExtTest.AlgebraicGeometry.ConstructibleComplexesProperPushforward
