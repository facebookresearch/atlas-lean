/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LineTensorMetric
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections

/-! # Tests for the metric on a tensor product of line bundles -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ValuedLineFibres MetrizedFibrePowerModels MetrizedLineOperationModels
open WantedExt.AlgebraicGeometry.MetrizedLineOperations
open scoped TensorProduct

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L M Q : X.left.Modules}
  (F : TensorFibre K X L M) (N : MetrizedLine K X L) (P : MetrizedLine K X M) (p : Point K X)

-- The value of a product of local sections has the product of the norms of their values.
example (U : X.left.Opens) (s : Γ(L, U)) (t : Γ(M, U)) (hp : p.schemePoint ∈ U) :
    ((lineTensorMetric K X L M F N P).metric.fibreNorm p).norm
        (evaluateSection K X _ (tensorSectionAt L M U s t) p hp) =
      (N.fibreNorm p).norm (evaluateSection K X L s p hp) *
        (P.fibreNorm p).norm (evaluateSection K X M t p hp) := by
  rw [← F.section_normalized, (lineTensorMetric K X L M F N P).normalized]

-- The constructed metric is a metric on a line bundle, so the construction applies to it again.
example (G : TensorFibre K X (CurvePositivity.moduleTensor X.left L M) Q) (R : MetrizedLine K X Q)
    (u : Fibre K X L p) (v : Fibre K X M p) (w : Fibre K X Q p) :
    ((lineTensorMetric K X _ Q G (lineTensorMetric K X L M F N P).metric R).metric.fibreNorm p).norm
        (G.map p (F.map p (u ⊗ₜ v) ⊗ₜ w)) =
      (N.fibreNorm p).norm u * (P.fibreNorm p).norm v * (R.fibreNorm p).norm w := by
  rw [(lineTensorMetric K X _ Q G _ R).normalized, (lineTensorMetric K X L M F N P).normalized]

-- A tensor metric is determined on every vector, not only on those written as pure tensors.
example (T : TensorMetric K X L M F N P)
    (z : Fibre K X (CurvePositivity.moduleTensor X.left L M) p) :
    ((lineTensorMetric K X L M F N P).metric.fibreNorm p).norm z =
      (T.metric.fibreNorm p).norm z := by
  obtain ⟨U, hU, ⟨e⟩⟩ := N.line p.schemePoint
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e
  have hv (v : Fibre K X L p) :
      ∃ a : CompletedResidue K X p, v = a • evaluateSection K X L s p hU := by
    induction v using TensorProduct.inductionOn with
    | tmul a m =>
      obtain ⟨r, rfl, -⟩ := L.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq s
        (fun _ h ↦ hs.existsUnique h h) hU m
      exact ⟨r • a, (TensorProduct.smul_tmul r a _).symm.trans
        (congrArg (· ⊗ₜ _) (mul_one (r • a)).symm)⟩
    | add v v' hv hv' =>
      obtain ⟨a, rfl⟩ := hv
      obtain ⟨b, rfl⟩ := hv'
      exact ⟨a + b, (add_smul a b _).symm⟩
  have hy (y : Fibre K X L p ⊗[CompletedResidue K X p] Fibre K X M p) :
      ∃ w, y = evaluateSection K X L s p hU ⊗ₜ w := by
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
      obtain ⟨a, rfl⟩ := hv v
      exact ⟨a • w, TensorProduct.smul_tmul a _ w⟩
    | add y y' hy hy' =>
      obtain ⟨w, rfl⟩ := hy
      obtain ⟨w', rfl⟩ := hy'
      exact ⟨w + w', (TensorProduct.tmul_add _ w w').symm⟩
  obtain ⟨y, rfl⟩ := (F.map p).surjective z
  obtain ⟨w, rfl⟩ := hy y
  rw [T.normalized, (lineTensorMetric K X L M F N P).normalized]
