/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NearbyCyclesBoundedConstructibleCycles
import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution

/-!
# Tests for bounded constructibility of nearby and vanishing cycles

`WantedExt.AlgebraicGeometry.NearbyCycles.boundedConstructibleCycles` is applied with the
functorial K-injective resolution chosen in
`CochainComplex.functorialKInjectiveResolution`, to the shifted constant sheaf, whose bounded
constructibility is
`WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted.constructible_constantSheaf`, and to the
vanishing cycles of a bounded constructible complex, whose nearby cycles along a second
function are then bounded constructible. Both conjuncts (nearby and vanishing cycles) and both
halves of bounded constructibility (bounded cohomology and local systems on a common partition)
are exercised.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.NearbyCyclesBoundedConstructibleCycles

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open WantedExt.AlgebraicGeometry.NearbyCycles

attribute [local instance] HasDerivedCategory.standard

/-- The functorial K-injective resolution chosen in a Grothendieck abelian category, on the
sheaves of `ℚ`-vector spaces on a space. -/
def chosenResolution (Z : TopCat.{0}) : FunctorialResolution Z where
  functor := CochainComplex.kInjectiveResolutionFunctor (QSheaf Z)
  inclusion := CochainComplex.kInjectiveResolutionInclusion (QSheaf Z)
  quasiIso _ := inferInstance
  isKInjective _ := inferInstance

/-- The constant sheaf `ℚ_X` placed in degree `n`. -/
abbrev constantComplex (X : ComplexScheme) (n : ℤ) : QDerived (space X) :=
  DerivedCategory.Plus.ι.obj
    ((DerivedCategory.Plus.singleFunctor (QSheaf (space X)) n).obj
      ((constantSheaf (Opens.grothendieckTopology (space X)) (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ ℚ)))

/-- Nearby and vanishing cycles of the shifted constant sheaf, computed with the chosen
resolution, are bounded constructible. -/
theorem constant_cycles (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤))
    (A : ZeroFiber X s) (n : ℤ) :
    boundedConstructible A.Z
        ((nearbyFunctor A (chosenResolution _)).obj (constantComplex X n)) ∧
      boundedConstructible A.Z
        ((vanishingFunctor A (chosenResolution _)).obj (constantComplex X n)) :=
  boundedConstructibleCycles X s A _ _
    (WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted.constructible_constantSheaf ℚ X n)

/-- The cohomology of the nearby cycles of the shifted constant sheaf vanishes outside a
bounded range of degrees. -/
example (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤)) (A : ZeroFiber X s)
    (n : ℤ) : ∃ a b : ℤ, ∀ j : ℤ, j < a ∨ b < j →
      IsZero ((DerivedCategory.homologyFunctor _ j).obj
        ((nearbyFunctor A (chosenResolution _)).obj (constantComplex X n))) :=
  (constant_cycles X s A n).1.1

/-- The vanishing cycles of the shifted constant sheaf have a finite partition into smooth
locally closed subvarieties of the zero fibre on which every cohomology sheaf is a finite-rank
local system. -/
example (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤)) (A : ZeroFiber X s)
    (n : ℤ) : ∃ S : AlgebraicStratification A.Z, ∀ a j,
      IsFiniteRankLocalSystem (space (S.stratum a))
        ((TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) (spaceMap (S.inclusion a))).obj
          ((DerivedCategory.homologyFunctor _ j).obj
            ((vanishingFunctor A (chosenResolution _)).obj (constantComplex X n)))) :=
  (constant_cycles X s A n).2.2

/-- Iterating: the nearby cycles, along a function `t` on the zero fibre of `s`, of the
vanishing cycles of a bounded constructible complex are bounded constructible on the zero
fibre of `t`. -/
theorem nearby_vanishing (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤))
    (A : ZeroFiber X s) (R : FunctorialResolution (exponentialCover X s))
    (t : Γ(A.Z.left, ⊤)) (B : ZeroFiber A.Z t)
    (R' : FunctorialResolution (exponentialCover A.Z t))
    (K : QDerived (space X)) (hK : boundedConstructible X K) :
    boundedConstructible B.Z ((nearbyFunctor B R').obj ((vanishingFunctor A R).obj K)) :=
  (boundedConstructibleCycles A.Z t B R' _ (boundedConstructibleCycles X s A R K hK).2).1

end MathlibExtTest.AlgebraicGeometry.NearbyCyclesBoundedConstructibleCycles
