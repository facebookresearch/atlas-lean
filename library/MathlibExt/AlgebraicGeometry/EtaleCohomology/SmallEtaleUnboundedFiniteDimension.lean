/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedFiniteDimensionAmplitude
public import MathlibExt.AlgebraicGeometry.SmallEtaleBoundedTotalDerivedSections
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Conditional finite dimension on an unbounded small-étale coefficient complex

For the category of abelian sheaves on the small étale site, an
explicit ordinary cohomological-dimension bound `d` gives upper amplitude
`b+d` for total derived global sections on every input bounded above by `b`.
The input may have an unbounded lower tail. In particular, the upper truncation
`τ≤−1(K[2])` has zero degree-three cohomology if `d≤3`, and zero degree-four
cohomology if `d≤4`. A geometric dimension bound is still separate input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry

universe u v wS wA

variable (X : Scheme.{u})
  [HasDerivedCategory.{wS} (SmallEtaleAbSheaves.{u, v} X)]
  [HasDerivedCategory.{wA} AddCommGrpCat.{max (u+1) v}]

private instance smallEtaleGlobalSections_preservesFiniteLimits :
    PreservesFiniteLimits (smallEtaleGlobalSections.{u, v} X) := by infer_instance

/-- The total derived-sections functor has finite upper amplitude on
all upper-bounded inputs, with no lower-bound condition on the complex. -/
theorem smallEtaleTotalDerived_unbounded_isLE_of_coefficient_bound (d : ℕ)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    (K : DerivedCategory (SmallEtaleAbSheaves.{u, v} X)) (b : ℤ) [K.IsLE b] :
    ((smallEtaleTotalDerivedSections.{u, v, wS, wA} X).obj K).IsLE (b+(d : ℤ)) :=
  (smallEtaleGlobalSections.{u, v} X).totalRightDerived_isLE_of_unbounded_coefficient_bound
    d hΓ K b

/-- The negative upper truncation of a shifted arbitrary coefficient complex
has total-derived cohomology zero in degree three under `d≤3`. -/
theorem smallEtale_unbounded_negativeTruncation_degreeThree_isZero
    (d : ℕ) (hd : d ≤ 3)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    (K : DerivedCategory (SmallEtaleAbSheaves.{u, v} X)) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{max (u+1) v} 3).obj
      ((smallEtaleTotalDerivedSections.{u, v, wS, wA} X).obj
        ((DerivedCategory.TStructure.t.truncLE (-1)).obj (K⟦(2 : ℤ)⟧)))) :=
  _root_.CategoryTheory.Functor.isZero_totalRightDerived_homology_of_unbounded_coefficient_bound
    (smallEtaleGlobalSections.{u, v} X)
    d hΓ _ (-1) 3 (by omega)

/-- The same unbounded coefficient input has zero degree-four derived
cohomology under an explicit dimension bound `d≤4`. -/
theorem smallEtale_unbounded_negativeTruncation_degreeFour_isZero
    (d : ℕ) (hd : d ≤ 4)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    (K : DerivedCategory (SmallEtaleAbSheaves.{u, v} X)) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{max (u+1) v} 4).obj
      ((smallEtaleTotalDerivedSections.{u, v, wS, wA} X).obj
        ((DerivedCategory.TStructure.t.truncLE (-1)).obj (K⟦(2 : ℤ)⟧)))) :=
  _root_.CategoryTheory.Functor.isZero_totalRightDerived_homology_of_unbounded_coefficient_bound
    (smallEtaleGlobalSections.{u, v} X)
    d hΓ _ (-1) 4 (by omega)

end MathlibExt.AlgebraicGeometry
