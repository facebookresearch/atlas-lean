/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnalyticTorsorDetection

/-!
# Tests for functions on analytic spaces and the tests that trivialize a torsor
-/

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticMeromorphicCoordinates

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.AnalyticTorsorDetection

/-- Two global functions are equal if they agree on every test over which a torsor has a section. -/
example {p : ℕ} {E : Type} [Field E] {G : Over (Spec (.of E))} [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [GeometricallyConnected G.hom] {H : ∀ V : ESpace p E, GroupDescent p E G V}
    (P : PullbackPreservation p E G H) (hG : ∃ X : Over (Spec (.of E)), Nontrivial (X ⟶ G))
    {W : ESpace p E} (N : Bundles p E G H W) (x y : SectionRing p E W)
    (h : ∀ T : Site p E W, Nonempty (((forgetBundles p E G H W).obj N).obj.obj (op T)) →
      sectionMap p E T.hom x = sectionMap p E T.hom y) : x = y :=
  sub_eq_zero.1 (AnalyticTorsorDetection.section_eq_zero_of_torsor_tests P hG N _ fun T hT ↦ by
    rw [map_sub, h T hT, sub_self])

end MathlibExtTest.AlgebraicGeometry.AnalyticTorsorDetection
