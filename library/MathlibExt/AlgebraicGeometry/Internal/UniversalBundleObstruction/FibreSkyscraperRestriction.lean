/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveTwist

@[expose] public noncomputable section

/-!
# Restrictions of fibre skyscrapers
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

variable {X : Scheme.{u}} {y : X} (M : X.Modules)

-- Restriction of sections of the fibre skyscraper between open sets containing the point is
-- bijective.
theorem bijective_res_fibreSkyscraper {W W' : X.Opens} (hle : W' ≤ W) (hy : y ∈ W') :
    Function.Bijective ((fibreSkyscraper y M).presheaf.map (homOfLE hle).op) := by
  have h1 := Scheme.fromSpecResidueField_preimage_eq_top y hy
  have h2 := Scheme.fromSpecResidueField_preimage_eq_top y (hle hy)
  let g : X.fromSpecResidueField y ⁻¹ᵁ W' ⟶ X.fromSpecResidueField y ⁻¹ᵁ W :=
    (Opens.map (X.fromSpecResidueField y).base).map (homOfLE hle)
  have : IsIso g := ⟨⟨homOfLE (by rw [h1, h2]), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullback (X.fromSpecResidueField y)).obj M).presheaf.map g.op)

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
