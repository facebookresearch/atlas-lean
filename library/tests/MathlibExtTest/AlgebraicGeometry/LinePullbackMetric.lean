/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LinePullbackMetric

/-! # Tests for the pullback metric -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open WantedExt.AlgebraicGeometry.MetrizedLineOperations
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [NormedField K] {X Y : Over (Spec (.of K))} {L : X.left.Modules}
  {f : Y ⟶ X} (F : PullbackFibre K X L f) (N : MetrizedLine K X L) (p : Point K Y)

-- The norm of the actual pulled-back section is its norm at the image point.
example (U : X.left.Opens) (s : Γ(L, U)) (hp : f.left p.schemePoint ∈ U) :
    ((linePullbackMetric K X L f F N).metric.fibreNorm p).norm
      (evaluateSection K Y _ (localPullbackSection f.left L U (f.left ⁻¹ᵁ U) le_rfl s) p hp) =
      (N.fibreNorm (mapPoint K Y f p)).norm
        (evaluateSection K X L s (mapPoint K Y f p) hp) := by
  rw [← F.section_normalized U s p hp, (linePullbackMetric K X L f F N).normalized,
    norm_one, one_mul]

-- Moving a scalar across the tensor symbol gives the same norm for every completed vector.
example (a : CompletedResidue K Y p) (b : CompletedResidue K X (mapPoint K Y f p))
    (v : Fibre K X L (mapPoint K Y f p)) :
    letI := (F.embedding p).toAlgebra
    ((linePullbackMetric K X L f F N).metric.fibreNorm p).norm
      (F.comparison p (a ⊗ₜ (b • v))) = ‖F.embedding p b * a‖ * (N.fibreNorm _).norm v := by
  let := (F.embedding p).toAlgebra
  rw [(linePullbackMetric K X L f F N).normalized, (N.fibreNorm _).homogeneous,
    norm_mul, F.isometry, mul_comm ‖b‖ ‖a‖, mul_assoc]
