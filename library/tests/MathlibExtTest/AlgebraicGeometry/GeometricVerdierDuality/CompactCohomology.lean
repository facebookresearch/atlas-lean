/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.CompactCohomology

/-!
# Tests for cohomology with compact supports as a δ-functor
-/

@[expose] public noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
open MathlibExt.AlgebraicGeometry.PerverseSheaves

namespace MathlibExtTest.AlgebraicGeometry.GeometricVerdierDuality.CompactCohomology

/-- For the constant sheaf `ℚ`, the δ-functor gives the compactly supported cohomology of the
space. -/
example (Y : TopCat.{0}) (n : ℕ) : (Hc Y n).obj (rationalConstantSheaf Y) ≅ Cohomology Y n :=
  hcIsoRightDerived Y n (rationalConstantSheaf Y)

/-- On a compact space, the classes of degree zero of a sheaf are its global sections. -/
example (Y : TopCat.{0}) [CompactSpace Y] (F : RationalSheaf Y) (s : GlobalSections F) :
    ∃ α : (Hc Y 0).obj F, (hcZeroSection α).1 = s := by
  obtain ⟨α, hα⟩ := hcZeroSection_surjective (F := F)
    ⟨s, (mem_compactSections_iff F s).2 (isClosed_germSupport F s).isCompact⟩
  exact ⟨α, congrArg Subtype.val hα⟩

end MathlibExtTest.AlgebraicGeometry.GeometricVerdierDuality.CompactCohomology
