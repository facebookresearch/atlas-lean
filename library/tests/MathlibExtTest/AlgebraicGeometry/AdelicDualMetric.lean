/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicDualMetric

/-! # Tests for the dual of a fixed-gauge adelic metric -/

set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels BoundaryMetricCompletionModels RationalAdelicModelMetrics
open AdelicCompletionEvaluations AdelicCompletionOperations
open WantedExt.AlgebraicGeometry.AdelicCompletionOperations (dual)

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))} {L : X.left.Modules}
  {B : EffectiveBoundary A X} (m : FixedGaugeAdelicMetric (L := L) B)
  (D : AlgebraicDual (X := X) (L := L)) (F : AllPlaceDual (A := A) D)

-- The norm of a value of a functional is the product of the two norms, also at the zero vector.
private theorem norm_apply (v : A.places) (p : Point (A := A) (X := X) v)
    (z : Vector (L := D.line) v p) (w : Vector (L := L) v p) :
    ‖F.map v p z w‖ = fibreNorm B (dual A X L B m D F).metric.val v p z *
      fibreNorm B m.val v p w := by
  by_cases hw : w = 0
  · rw [hw, (F.map v p z).map_zero, norm_zero, (fibreNorm_zero_iff B _ v p _).mpr rfl, mul_zero]
  · rw [(dual A X L B m D F).normalized v p z w hw,
      div_mul_cancel₀ _ fun h ↦ hw ((fibreNorm_zero_iff B _ v p w).mp h)]

-- The values of a functional of norm one have the norms of the vectors as absolute values.
example (v : A.places) (p : Point (A := A) (X := X) v) (z : Vector (L := D.line) v p)
    (hz : fibreNorm B (dual A X L B m D F).metric.val v p z = 1) (w : Vector (L := L) v p) :
    ‖F.map v p z w‖ = fibreNorm B m.val v p w := by
  rw [norm_apply m, hz, one_mul]

-- If two dual metrics have the same norm at one nonzero vector, the original metrics have the same
-- norm on every vector of the fibre at the same point.
example (m' : FixedGaugeAdelicMetric (L := L) B) (v : A.places)
    (p : Point (A := A) (X := X) v) (z : Vector (L := D.line) v p) (hz : z ≠ 0)
    (h : fibreNorm B (dual A X L B m D F).metric.val v p z =
      fibreNorm B (dual A X L B m' D F).metric.val v p z) (w : Vector (L := L) v p) :
    fibreNorm B m.val v p w = fibreNorm B m'.val v p w := by
  have e := (norm_apply m D F v p z w).symm.trans (norm_apply m' D F v p z w)
  rw [h] at e
  exact mul_left_cancel₀ (fun h ↦ hz ((fibreNorm_zero_iff B _ v p z).mp h)) e
