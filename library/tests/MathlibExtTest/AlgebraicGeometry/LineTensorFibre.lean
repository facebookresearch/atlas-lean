/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LineTensorFibre

/-! # Tests for the tensor product of completed line fibres -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor
open WantedExt.AlgebraicGeometry.MetrizedLineOperations
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L M : X.left.Modules}
  (hL : IsLineBundle L) (hM : IsLineBundle M)
  (U : X.left.Opens) (s : Γ(L,U)) (t : Γ(M,U)) (p : Point K X) (hp : p.schemePoint ∈ U)

-- Scalars in the two completed fibres multiply in the tensor fibre.
example (a b : CompletedResidue K X p) :
    (lineTensorFibre K X L M (hL := hL) (hM := hM)).map p
      ((a • evaluateSection K X L s p hp) ⊗ₜ[CompletedResidue K X p]
        (b • evaluateSection K X M t p hp)) =
      (a * b) • evaluateSection K X (moduleTensor X.left L M) (tensorSectionAt L M U s t) p hp := by
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
    (lineTensorFibre K X L M hL hM).section_normalized, mul_smul]

example :
    ((lineTensorFibre K X L M hL hM).map p).symm
      (evaluateSection K X (moduleTensor X.left L M) (tensorSectionAt L M U s t) p hp) =
    evaluateSection K X L s p hp ⊗ₜ[CompletedResidue K X p] evaluateSection K X M t p hp := by
  rw [← (lineTensorFibre K X L M hL hM).section_normalized, LinearEquiv.symm_apply_apply]
