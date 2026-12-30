/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.BigLineCriterion

/-!
# Growth of sections and the degree of a line bundle
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurvePositivity
open WantedExt.AlgebraicGeometry.CurvePositivityWanted

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (C : Over (Spec (.of k))) [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
  (L : C.left.Modules) (hL : IsLineBundle L)

example (h : 0 < degree C.hom L hL) :
    ∃ c : ℚ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * n ≤ (Module.finrank k (cohomology C.hom (power L n) 0) : ℚ) :=
  (big_iff k C L hL).mpr h

example (h : degree C.hom L hL ≤ 0) : ¬ IsBigOnCurve C.hom L hL :=
  fun hb => h.not_gt ((big_iff k C L hL).mp hb)
