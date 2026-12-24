/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal

/-!
# Restricting tensor factors to the real axis

Assume compact-sheaf and ind-space contexts over `ℂ` on both the complex plane and the real
axis. Restrict the two coordinate inclusions of the constant complex line into the constant
rank-two sheaf to the real axis. Transporting the flip across the tensor comparison exchanges
the two restricted inclusions.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.OrdinaryInverseMonoidal

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory TopologicalSpace
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.NativeIndDifferentialContexts
open WantedExt.AlgebraicGeometry.ProjectiveProductSourceRequests

/-- The inclusion of the real axis in the complex plane. -/
private def realAxis : TopCat.of ℝ ⟶ TopCat.of ℂ := TopCat.ofHom ⟨_, Complex.continuous_ofReal⟩

variable (compactPlane : CompactSheafSource ℂ (TopCat.of ℂ))
  (compactLine : CompactSheafSource ℂ (TopCat.of ℝ))
variable (plane : IndSpaceSource (TopCat.of ℂ)) (line : IndSpaceSource (TopCat.of ℝ))

/-- Inverse image along the real inclusion. -/
private abbrev restrictToAxis := TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) realAxis

/-- Constant sheaves of complex vector spaces on the plane. -/
private abbrev constants := constantSheaf (Opens.grothendieckTopology ℂ) (ModuleCat.{0} ℂ)

/-- The constant rank-two sheaf. -/
private abbrev planeSheaf := constants.obj (ModuleCat.of ℂ (ℂ × ℂ))

/-- The sheaf map induced by the first coordinate inclusion. -/
private abbrev firstAxis := constants.map (ModuleCat.ofHom (LinearMap.inl ℂ ℂ ℂ))

/-- The sheaf map induced by the second coordinate inclusion. -/
private abbrev secondAxis := constants.map (ModuleCat.ofHom (LinearMap.inr ℂ ℂ ℂ))

example : letI _pullBraided : restrictToAxis.Braided :=
      (actual_ordinary_inverse_monoidal realAxis).braided
    (restrictToAxis.map firstAxis ⊗ₘ restrictToAxis.map secondAxis) ≫
        (Monoidal.μIso restrictToAxis planeSheaf planeSheaf).hom ≫
        restrictToAxis.map (β_ planeSheaf planeSheaf).hom ≫
        (Monoidal.μIso restrictToAxis planeSheaf planeSheaf).inv =
      (β_ _ _).hom ≫ (restrictToAxis.map secondAxis ⊗ₘ restrictToAxis.map firstAxis) := by
  let pullBraided : restrictToAxis.Braided := (actual_ordinary_inverse_monoidal realAxis).braided
  simp only [Monoidal.μIso_hom, Monoidal.μIso_inv]
  rw [LaxBraided.braided_assoc (F := restrictToAxis) planeSheaf planeSheaf,
    Monoidal.μ_δ, Category.comp_id]
  exact BraidedCategory.braiding_naturality _ _

end MathlibExtTest.AlgebraicGeometry.OrdinaryInverseMonoidal
