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
# Naturality of splitting coordinates

A natural transformation between additive functors commutes with
splitting differences. The map between the two images of a short
complex has zero defect for the mapped sections. These equations
compose with natural transformations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {H K : C ⥤ D} [H.Additive] [K.Additive] {S : ShortComplex C}

/-- The natural-transformation map between two functor images has zero defect for the mapped
sections. -/
theorem natTrans_sourceDefect_zero (s : S.Splitting) (a : H ⟶ K) :
    sourceDefect (s.map H) (s.map K) (S.mapNatTrans a) = 0 := by
  apply (sourceDefect_eq_zero_iff _ _ _).mpr
  exact a.naturality s.s

/-- A natural transformation between additive functors commutes with splitting differences. -/
theorem difference_natTrans_square (s t : S.Splitting) (a : H ⟶ K) :
    difference (s.map H) (t.map H) ≫ a.app S.X₁ =
      a.app S.X₃ ≫ difference (s.map K) (t.map K) := by
  rw [← map_difference, ← map_difference]
  exact a.naturality (difference s t)

/-- The natural-transformation map has zero defect for every mapped modification of a splitting. -/
theorem modify_natTrans_sourceDefect_zero
    (s : S.Splitting) (u : S.X₃ ⟶ S.X₁) (a : H ⟶ K) :
    sourceDefect ((modify s u).map H)
      ((modify s u).map K) (S.mapNatTrans a) = 0 :=
  natTrans_sourceDefect_zero (modify s u) a

/-- Two natural transformations commute in order with the same splitting-difference coordinate. -/
theorem difference_natTrans_comp
    {L : C ⥤ D} [L.Additive] (s t : S.Splitting) (a : H ⟶ K) (b : K ⟶ L) :
    difference (s.map H) (t.map H) ≫ a.app S.X₁ ≫ b.app S.X₁ =
      a.app S.X₃ ≫ b.app S.X₃ ≫ difference (s.map L) (t.map L) := by
  rw [← Category.assoc, difference_natTrans_square, Category.assoc,
    difference_natTrans_square, ← Category.assoc]

end CategoryTheory.ShortComplex.Splitting
