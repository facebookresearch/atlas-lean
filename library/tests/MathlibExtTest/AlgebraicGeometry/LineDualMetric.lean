/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LineDualMetric

/-! # Tests for the metric on the dual line -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open WantedExt.AlgebraicGeometry.MetrizedLineOperations

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L : X.left.Modules}
  (D : DualLine K X L) (F : DualFibre K X L D) (N : MetrizedLine K X L)

-- The pairing has the product norm even at the zero vector.
example (p : Point K X) (f : Fibre K X D.line p) (v : Fibre K X L p) :
    ((lineDualMetric K X L D F N).metric.fibreNorm p).norm f * (N.fibreNorm p).norm v =
      ‖F.map p f v‖ := by
  by_cases hv : v = 0
  · subst v
    have h : F.map p f 0 = 0 := LinearMap.map_zero _
    rw [((N.fibreNorm p).zero _).mpr rfl, mul_zero, h]
    exact (show ‖(0 : CompletedResidue K X p)‖ = 0 from norm_zero).symm
  · rw [(lineDualMetric K X L D F N).normalized p f v hv,
      div_mul_cancel₀ _ (mt ((N.fibreNorm p).zero v).mp hv)]

-- Evaluating a local dual section uses the given sheaf pairing, not a chosen trivialization.
example (U : X.left.Opens) (s : Γ(L, U)) (t : Γ(D.line, U)) (p : Point K X)
    (hp : p.schemePoint ∈ U) (hs : evaluateSection K X L s p hp ≠ 0) :
    ((lineDualMetric K X L D F N).metric.fibreNorm p).norm (evaluateSection K X D.line t p hp) =
      ‖completionUnit K X p (X.left.evaluation U p.schemePoint hp
        (D.evaluation.app U (tensorSectionAt L D.line U s t)))‖ /
        (N.fibreNorm p).norm (evaluateSection K X L s p hp) := by
  rw [(lineDualMetric K X L D F N).normalized _ _ _ hs, F.evaluation]
