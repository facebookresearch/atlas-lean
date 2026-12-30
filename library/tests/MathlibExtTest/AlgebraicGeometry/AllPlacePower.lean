/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AllPlacePower

/-! # Tests for powers on the completed fibres of the original line -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries MetrizedFibrePowerModels RationalAdelicModelMetrics
open PlacewiseMetrizedLineModels (AdelicField placeScheme placeLine placeProjection)
open ValuedLineFibres WantedExt.AlgebraicGeometry.RationalAdelicModelOperations

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  (L : X.left.Modules) (hL : IsLineBundle L) (v : A.places)
  (p : Point (A.completion v) (placeScheme A X v))

-- The coefficient can be an arbitrary element of the completed residue field.
example (n : ℕ) (U : X.left.Opens) (s : Γ(L, U)) (hp : placeProjection A X v p.schemePoint ∈ U)
    (a : CompletedResidue (A.completion v) (placeScheme A X v) p) :
    (allPlacePower A X L hL n).map v p (a • evaluateSection _ _ _ (placeSection U s v) p hp) =
      a ^ n • evaluateSection _ _ _ (placeSection U (powerSectionAt L U s n) v) p hp := by
  rw [(allPlacePower A X L hL n).homogeneous, (allPlacePower A X L hL n).section_normalized]

-- The empty power is constant, including at the zero vector.
example (z : Fibre (A.completion v) (placeScheme A X v) (placeLine A X L v) p) :
    (allPlacePower A X L hL 0).map v p 0 = (allPlacePower A X L hL 0).map v p z := by
  simpa only [zero_smul, pow_zero, one_smul] using
    (allPlacePower A X L hL 0).homogeneous v p 0 z

-- Precisely zero maps to zero for every positive exponent.
example (n : ℕ) (hn : 0 < n)
    (z : Fibre (A.completion v) (placeScheme A X v) (placeLine A X L v) p) :
    (allPlacePower A X L hL n).map v p z = 0 ↔ z = 0 := by
  refine ⟨not_imp_not.mp ((allPlacePower A X L hL n).nonzero hn v p z), ?_⟩
  rintro rfl
  simpa only [zero_smul, zero_pow hn.ne'] using
    (allPlacePower A X L hL n).homogeneous v p 0 0
