/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.Prod

/-!
# Tests for Riemannian product metrics

These examples evaluate the product metric on tangent vectors, check that the factors are
orthogonal and carry their own metrics, form a triple product, and use the smoothness of inner
products along the projections.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.Riemannian.Prod

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
  (g₂ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x))

-- The product metric is the sum of the metrics of the factors.
example (x : M₁ × M₂) (v w : TangentSpace (I₁.prod I₂) x) :
    (g₁.prod g₂).inner x v w = g₁.inner x.1 v.1 w.1 + g₂.inner x.2 v.2 w.2 := by
  simp

-- Tangent vectors to the two factors are orthogonal, and each factor carries its own metric.
example (x : M₁ × M₂) (v : E₁) (w : E₂) :
    (g₁.prod g₂).inner x (show TangentSpace (I₁.prod I₂) x from (v, 0))
        (show TangentSpace (I₁.prod I₂) x from (0, w)) = 0 ∧
      (g₁.prod g₂).inner x (show TangentSpace (I₁.prod I₂) x from (v, 0))
        (show TangentSpace (I₁.prod I₂) x from (v, 0)) = g₁.inner x.1 v v ∧
      (g₁.prod g₂).inner x (show TangentSpace (I₁.prod I₂) x from (0, w))
        (show TangentSpace (I₁.prod I₂) x from (0, w)) = g₂.inner x.2 w w :=
  ⟨ContMDiffRiemannianMetric.prod_inner_inl_inr g₁ g₂ x v w,
    ContMDiffRiemannianMetric.prod_inner_inl g₁ g₂ x v v,
    ContMDiffRiemannianMetric.prod_inner_inr g₁ g₂ x w w⟩

-- Products can be iterated.
noncomputable example : ContMDiffRiemannianMetric ((I₁.prod I₂).prod I₁) ∞ ((E₁ × E₂) × E₁)
    (fun x : (M₁ × M₂) × M₁ ↦ TangentSpace ((I₁.prod I₂).prod I₁) x) :=
  (g₁.prod g₂).prod g₁

-- The inner products under `g₁` of the first components of two smooth vector fields on
-- `M₁ × M₂` form a smooth function.
example {X Y : (x : M₁ × M₂) → TangentSpace (I₁.prod I₂) x} (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) : CMDiff ∞ fun x : M₁ × M₂ ↦ g₁.inner x.1 (X x).1 (Y x).1 := by
  have h := g₁.contMDiff_inner_comp_tangentMap (f := Prod.fst) contMDiff_fst hX hY
  simp only [mfderiv_fst] at h
  exact h

end MathlibExtTest.Geometry.Manifold.Riemannian.Prod
