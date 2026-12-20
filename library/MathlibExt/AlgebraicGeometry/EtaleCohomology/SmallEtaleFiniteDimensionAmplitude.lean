/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleBoundedTotalDerivedSections
public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedFiniteAmplitude
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Conditional finite amplitude on the small étale site

The coefficient category consists of abelian sheaves on the small
étale site of `X`. Under an explicit ordinary cohomological-dimension bound
`d`, bounded-below derived sections of an input with upper bound `b` have upper
bound `b+d`. For the bounded-below input `τ≤−1(K[2])`, dimension at most `3`
forces degree-three vanishing, and dimension at most `4` forces degree-four
vanishing. The coefficient dimension bound is explicit, and `K` belongs to the
bounded-below derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry

universe u v wS wA

variable (X : Scheme.{u})
  [HasDerivedCategory.{wS} (SmallEtaleAbSheaves.{u, v} X)]
  [HasDerivedCategory.{wA} AddCommGrpCat.{max (u + 1) v}]

/-- An explicit dimension bound on all abelian coefficient sheaves
gives the upper amplitude of total derived global sections. -/
theorem smallEtaleTotalDerived_isLE_of_coefficient_bound (d : ℕ)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X))
    (b : ℤ) [K.IsLE b] :
    ((smallEtaleTotalDerivedSections.{u, v, wS, wA} X).obj
      (DerivedCategory.Plus.ι.obj K)).IsLE (b + (d : ℤ)) :=
  (smallEtaleGlobalSections.{u, v} X).totalRightDerived_isLE_of_ordinary_bound_on_plus
    d hΓ K b

/-- The resulting total hypercohomology vanishes above `b+d`. -/
theorem smallEtaleHypercohomologyTotal_isZero_of_coefficient_bound (d : ℕ)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X))
    (b i : ℤ) [K.IsLE b] (hi : b + (d : ℤ) < i) :
    IsZero ((smallEtaleHypercohomologyTotal.{u, v, wS, wA} X i).obj K) := by
  letI := smallEtaleTotalDerived_isLE_of_coefficient_bound X d hΓ K b
  exact DerivedCategory.isZero_of_isLE _ (b + (d : ℤ)) i hi

/-- The upper-truncated shifted bounded-below coefficient input has upper
bound `d−1` after total derived global sections. -/
theorem smallEtaleTotalDerived_negativeTruncation_shiftTwo_isLE (d : ℕ)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)) :
    ((smallEtaleTotalDerivedSections.{u, v, wS, wA} X).obj
      (DerivedCategory.Plus.ι.obj
        ((DerivedCategory.Plus.TStructure.t.truncLE (-1)).obj (K⟦(2 : ℤ)⟧)))).IsLE
          (-1 + (d : ℤ)) :=
  smallEtaleTotalDerived_isLE_of_coefficient_bound X d hΓ _ (-1)

/-- Degree three of the negative truncation vanishes under an explicit
coefficient dimension bound at most three. -/
theorem smallEtale_negativeTruncation_shiftTwo_degreeThree_isZero (d : ℕ) (hd : d ≤ 3)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)) :
    IsZero ((smallEtaleHypercohomologyTotal.{u, v, wS, wA} X 3).obj
      ((DerivedCategory.Plus.TStructure.t.truncLE (-1)).obj (K⟦(2 : ℤ)⟧))) :=
  smallEtaleHypercohomologyTotal_isZero_of_coefficient_bound X d hΓ _ (-1) 3 (by omega)

/-- Degree four of the same input vanishes under an explicit
coefficient dimension bound at most four. -/
theorem smallEtale_negativeTruncation_shiftTwo_degreeFour_isZero (d : ℕ) (hd : d ≤ 4)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)) :
    IsZero ((smallEtaleHypercohomologyTotal.{u, v, wS, wA} X 4).obj
      ((DerivedCategory.Plus.TStructure.t.truncLE (-1)).obj (K⟦(2 : ℤ)⟧))) :=
  smallEtaleHypercohomologyTotal_isZero_of_coefficient_bound X d hΓ _ (-1) 4 (by omega)

/-- Under the degree-three condition, every hypercohomology map between
these truncated shifted bounded-below inputs is zero. -/
theorem smallEtale_negativeTruncation_shiftTwo_degreeThree_map_zero
    (d : ℕ) (hd : d ≤ 3)
    (hΓ : ∀ (p : ℕ), d < p → ∀ A : SmallEtaleAbSheaves.{u, v} X,
      IsZero (((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj A))
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) :
    (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X 3).map
      ((DerivedCategory.Plus.TStructure.t.truncLE (-1)).map (f⟦(2 : ℤ)⟧')) = 0 :=
  (smallEtale_negativeTruncation_shiftTwo_degreeThree_isZero X d hd hΓ K).eq_of_src _ _

end MathlibExt.AlgebraicGeometry
