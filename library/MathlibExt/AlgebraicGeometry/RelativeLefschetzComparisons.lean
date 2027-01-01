/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BettiFunctoriality
public import MathlibExt.AlgebraicGeometry.RelativeLefschetz

/-!
# Comparison isomorphisms for the hyperplane operator

The two inputs on projective space use the shift isomorphisms of the single functors.
Inverse image uses the constant-sheaf comparison from the global sections adjunctions
in each degree. For direct image we use the single functors on the bounded-below
category postcomposed with the derived pushforward, including its shift compatibility.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeLefschetzWanted

open CategoryTheory
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves RelativeLefschetz

attribute [local instance] HasDerivedCategory.standard

/-- The comparison isomorphisms of the hyperplane pipeline exist. -/
public def hyperplaneComparisons {X Y : ComplexScheme} {f : X ⟶ Y} {n : ℕ}
    (E : RelativeProjectiveEmbedding f n) (d k : ℕ) : HyperplaneComparisons E d k :=
  let P := ProjectiveSpace.projectiveSpace ℂ n
  let g := spaceMap E.classifyingMap
  let projective (m : ℕ) : DerivedCategory.Plus.ι.obj (constantInput P m) ≅
      (unitComplex P)⟦(m : ℤ)⟧ :=
    ((DerivedCategory.singleFunctors (RationalSheaf (space P))).shiftIso
      (m : ℤ) (-(m : ℤ)) 0 (add_neg_cancel _)).symm.app (rationalConstantSheaf (space P))
  let inverseImage (m : ℕ) : (ConstructibleComplexes.derivedPullback ℚ g).obj
      (DerivedCategory.Plus.ι.obj (constantInput P m)) ≅
      DerivedCategory.Plus.ι.obj (constantInput X m) :=
    ((ConstructibleComplexes.pullback ℚ g).mapDerivedCategorySingleFunctor (-(m : ℤ))).app
        (rationalConstantSheaf (space P)) ≪≫
      (DerivedCategory.singleFunctor (RationalSheaf (space X)) (-(m : ℤ))).mapIso
        ((BettiFunctoriality.constantPullbackIso g).app (ModuleCat.of ℚ ℚ))
  letI pushforwardCommShift : (ConstructibleComplexes.derivedPushforwardPlus ℚ f).CommShift ℤ := by
    unfold ConstructibleComplexes.derivedPushforwardPlus
    infer_instance
  let images := (DerivedCategory.Plus.singleFunctors (RationalSheaf (space X))).postcomp
    (ConstructibleComplexes.derivedPushforwardPlus ℚ f)
  { projectiveSource := projective d
    projectiveTarget := projective (d + 2 * k)
    pullbackSource := inverseImage d
    pullbackTarget := inverseImage (d + 2 * k)
    directImageTarget := (images.shiftIso (2 * (k : ℤ)) (-((d + 2 * k : ℕ) : ℤ))
      (-(d : ℤ)) (by omega)).symm.app (rationalConstantSheaf (space X)) }

end WantedExt.AlgebraicGeometry.RelativeLefschetzWanted
