/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.BoundedTotalDerivedSections
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactLeftTotalDerivedLimits
public import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Limits preserved by total derived sections

The constant-sheaf functor is exact and left adjoint to the global-sections
functor. Its derived adjunction makes total derived sections a right adjoint, so
total derived sections preserve limits and products on the full derived category.
Each mapped cone retains its universal property.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SmallSiteDerivedSections

open Limits

universe uC vC uA vA wS wA uI vI

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [EssentiallySmall.{vA} C] [IsGrothendieckAbelian.{vA} A]
  [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
  [HasDerivedCategory.{wS} (Sheaf J A)] [HasDerivedCategory.{wA} A]

/-- Total derived sections preserve limits of the specified diagram size.

Exactness of the constant-sheaf functor and its original adjunction supply the
derived adjunction. Thus the preservation dictionary is earned from the site data.
-/
theorem totalDerivedSections_preservesLimitsOfSize :
    PreservesLimitsOfSize.{vI, uI} (totalDerivedSections J A) := by
  letI : PreservesFiniteLimits (constantSheaf J A) := by
    dsimp only [constantSheaf]
    infer_instance
  letI : PreservesFiniteColimits (constantSheaf J A) := by
    dsimp only [constantSheaf]
    infer_instance
  simpa only [totalDerivedSections, globalSections] using
    (constantSheafΓAdj J A).totalRightDerived_preservesLimitsOfSize

/-- Mapping an actual limit cone through total derived sections preserves its universal property. -/
theorem totalDerivedSections_map_isLimit
    {I : Type uI} [Category.{vI} I] {K : I ⥤ DerivedCategory (Sheaf J A)}
    (c : Cone K) (hc : IsLimit c) :
    IsLimit ((totalDerivedSections J A).mapCone c) := by
  letI : PreservesLimitsOfSize.{vI, uI} (totalDerivedSections J A) :=
    totalDerivedSections_preservesLimitsOfSize J A
  exact isLimitOfPreserves (totalDerivedSections J A) hc

/-- In particular, total derived sections map a product fan to a product fan. -/
theorem totalDerivedSections_map_productFan_isLimit
    {I : Type uI} {K : I → DerivedCategory (Sheaf J A)} (p : Fan K) (hp : IsLimit p) :
    IsLimit ((totalDerivedSections J A).mapCone p) := by
  exact totalDerivedSections_map_isLimit J A p hp

end CategoryTheory.SmallSiteDerivedSections
