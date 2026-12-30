/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeFFCurveModelsTorsorRestriction

/-!
# Tests for the restriction of torsors

Restriction along a composite of two morphisms preserves torsors, the bundle pullback needs no
further input, and its sections are the original sections over the composite.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.RelativeFFCurveModelsTorsorRestriction

open _root_.CategoryTheory Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticTorsorPullbacks AnalyticBundlePrestackModels
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open WantedExt.AlgebraicGeometry.AnalyticBundlePrestack

variable (p : ℕ) [Fact p.Prime] (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
  (H : ∀ X : ESpace p E, GroupDescent p E G X) {X Y Z : ESpace p E}

/-- Restricting a torsor twice gives a torsor. -/
example (f : X ⟶ Y) (g : Y ⟶ Z) (P : Action (topology p E Z) (groupSheaf p E G Z (H Z)))
    (hP : IsTorsor _ _ P) :
    IsTorsor _ _ ((actionPullback p E G f (H Y) (H X)).obj
      ((actionPullback p E G g (H Z) (H Y)).obj P)) :=
  torsorRestriction p E G H f _ (torsorRestriction p E G H g P hP)

/-- The pullback of bundles is defined with no hypothesis beyond descent for the group. -/
example (f : X ⟶ Y) : Bundles p E G H Y ⥤ Bundles p E G H X :=
  bundlePullback p E G H (torsorRestriction p E G H) f

/-- Sections of a restricted bundle are sections of the original over the composite. -/
example (f : X ⟶ Y) (P : Bundles p E G H Y) (V : (Over X)ᵒᵖ) :
    ((forgetBundles p E G H X).obj
      ((bundlePullback p E G H (torsorRestriction p E G H) f).obj P)).obj.obj V =
      ((forgetBundles p E G H Y).obj P).obj.obj (op (Over.mk (V.unop.hom ≫ f))) :=
  rfl

end MathlibExtTest.AlgebraicGeometry.RelativeFFCurveModelsTorsorRestriction
