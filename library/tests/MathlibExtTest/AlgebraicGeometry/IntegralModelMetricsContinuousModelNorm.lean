/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntegralModelMetricsContinuousModelNorm

/-!
# Tests for continuity of model norms
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.ModelLineMetrics
open WantedExt.AlgebraicGeometry.IntegralModelMetrics

variable {K : Type} [NormedField K] [CompleteSpace K]
  {hK : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖}
  {X : Over (Spec (.of K))} {L : X.left.Modules} {M : Model K X hK L}
  [IsIntegral M.scheme]
  (projective : MathlibExt.AlgebraicGeometry.RelativePolynomialProjectivity.IsProjective
    M.structureMap) (F : Frames M)

example (p : NonArchPoint K X) (a : Γ(X.left, M.genericMap ⁻¹ᵁ (F.frame p).openSet))
    (r : ℝ) :
    IsOpen {q : {q : NonArchPoint K X //
      q.val.schemePoint ∈ M.genericMap ⁻¹ᵁ (F.frame p).openSet} |
      (modelNorm M F q.val).norm
        (evaluateSection K X L (a • pullbackModelSection M (F.frame p).localSection)
          q.val.val q.property) < r} :=
  isOpen_lt (continuousModelNorm K hK X L M projective F (M.genericMap ⁻¹ᵁ (F.frame p).openSet)
    (a • pullbackModelSection M (F.frame p).localSection)) continuous_const

example {U : X.left.Opens} (s : L.val.obj (op U)) :
    IsClosed {p : {p : NonArchPoint K X // p.val.schemePoint ∈ U} |
      evaluateSection K X L s p.val.val p.property = 0} := by
  have hzero : Continuous (fun _ : {p : NonArchPoint K X // p.val.schemePoint ∈ U} ↦
      (0 : ℝ)) := continuous_const
  have h := isClosed_eq (continuousModelNorm K hK X L M projective F U s) hzero
  simpa only [FibreNorm.zero] using h
