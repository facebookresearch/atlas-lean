/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingAffineCoordinates
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingSourceDefectComposition

/-!
# Actual coefficient squares for original splitting changes

Native coefficient natural transformations give the actual source
map between two coefficient images of the original row. Its original
section defect vanishes by naturality. Original affine changes retain
the coefficient endpoint square, and actual source defects transform
through the original endpoint components, with no coefficient
isomorphism or kernel-preservation hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {H K : C ⥤ D} [H.Additive] [K.Additive] {S : ShortComplex C}

/-- The actual original coefficient section square commutes for every supplied splitting. -/
theorem originalCoefficient_section_square (s : S.Splitting) (a : H ⟶ K) :
    H.map s.s ≫ a.app S.X₂ = a.app S.X₃ ≫ K.map s.s :=
  a.naturality s.s

/-- The native coefficient map has zero original section defect for the mapped
supplied splitting. -/
theorem originalCoefficient_sourceDefect_zero (s : S.Splitting) (a : H ⟶ K) :
    originalSourceDefect (s.map H) (s.map K) (S.mapNatTrans a) = 0 := by
  apply (originalSourceDefect_eq_zero_iff _ _ _).mpr
  exact a.naturality s.s

/-- Actual coefficient naturality retains the original endpoint difference square. -/
theorem originalDifference_coefficient_square (s t : S.Splitting) (a : H ⟶ K) :
    originalDifference (s.map H) (t.map H) ≫ a.app S.X₁ =
      a.app S.X₃ ≫ originalDifference (s.map K) (t.map K) := by
  rw [← map_originalDifference, ← map_originalDifference]
  exact a.naturality (originalDifference s t)

/-- Actual coefficient naturality retains the original modified section square. -/
theorem originalModify_coefficient_section_square
    (s : S.Splitting) (u : S.X₃ ⟶ S.X₁) (a : H ⟶ K) :
    H.map (originalModify s u).s ≫ a.app S.X₂ =
      a.app S.X₃ ≫ K.map (originalModify s u).s :=
  a.naturality (originalModify s u).s

/-- Actual coefficient naturality retains the original modified retraction square. -/
theorem originalModify_coefficient_retraction_square
    (s : S.Splitting) (u : S.X₃ ⟶ S.X₁) (a : H ⟶ K) :
    H.map (originalModify s u).r ≫ a.app S.X₁ =
      a.app S.X₂ ≫ K.map (originalModify s u).r :=
  a.naturality (originalModify s u).r

/-- The actual native coefficient source defect vanishes for every original modified splitting. -/
theorem originalModify_coefficient_sourceDefect_zero
    (s : S.Splitting) (u : S.X₃ ⟶ S.X₁) (a : H ⟶ K) :
    originalSourceDefect ((originalModify s u).map H)
      ((originalModify s u).map K) (S.mapNatTrans a) = 0 :=
  originalCoefficient_sourceDefect_zero (originalModify s u) a

/-- Actual coefficient composition retains the original difference endpoint square. -/
theorem originalDifference_coefficient_composition_square
    {L : C ⥤ D} [L.Additive] (s t : S.Splitting) (a : H ⟶ K) (b : K ⟶ L) :
    originalDifference (s.map H) (t.map H) ≫ a.app S.X₁ ≫ b.app S.X₁ =
      a.app S.X₃ ≫ b.app S.X₃ ≫ originalDifference (s.map L) (t.map L) := by
  rw [← Category.assoc, originalDifference_coefficient_square, Category.assoc,
    originalDifference_coefficient_square, ← Category.assoc]

end CategoryTheory.ShortComplex.Splitting
