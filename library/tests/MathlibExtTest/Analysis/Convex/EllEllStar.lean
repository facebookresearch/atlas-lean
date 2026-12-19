/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.EllEllStar

open MathlibExt.ConvexGeometry MathlibExt.GeometryOfNumbers Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- The `ℓ ℓ*` theorem: some determinant-one `A` has
-- `ℓ_K(A) ℓ_{K°}((A⁻¹)ᵀ) ≤ n (log₂ n + 2) / π`.
example (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K)
    (h0 : (0 : E) ∈ interior K) (hn : 1 ≤ finrank ℝ E) :
    ∃ A : E ≃L[ℝ] E, LinearMap.det (A : E →ₗ[ℝ] E) = 1 ∧
      ellNorm K A * ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) ≤
        finrank ℝ E * (Real.logb 2 (finrank ℝ E) + 2) / Real.pi :=
  exists_ellNorm_mul_ellNorm_innerPolar_le K hconv hcomp hsymm h0 hn

-- In dimension one a norm is a multiple of the Euclidean norm.
example (D : DualGauges E) (h1 : finrank ℝ E = 1) :
    ∃ S : E ≃L[ℝ] E, (∀ x, D.N x ≤ ‖S x‖) ∧ ∀ x, ‖S x‖ ≤ D.N x :=
  D.exists_euclidean_of_finrank_eq_one h1

-- The fields of a pair of dual gauges force `N` to be nondegenerate and bounded below.
example (D : DualGauges E) {x : E} (hx : D.N x = 0) : x = 0 :=
  D.eq_zero_of_N_eq_zero hx

example (D : DualGauges E) : ∃ c > 0, ∀ x, c * ‖x‖ ≤ D.N x :=
  D.exists_pos_mul_norm_le_N

-- The Gaussian projection of a dominated measurable map is the vector integral.
example {F : E → E} (hF : MeasureTheory.AEStronglyMeasurable F (ProbabilityTheory.stdGaussian E))
    (hFint : MeasureTheory.Integrable (fun y ↦ ‖y‖ * ‖F y‖) (ProbabilityTheory.stdGaussian E))
    (x : E) :
    gaussProj F x = ∫ y, inner ℝ y x • F y ∂(ProbabilityTheory.stdGaussian E) :=
  gaussProj_eq_integral hF hFint x

-- The polar of a symmetric convex body is a symmetric convex body.
example {K : Set E} (hK : IsSymmBody K) : IsSymmBody (innerPolar K) :=
  hK.isSymmBody_innerPolar
