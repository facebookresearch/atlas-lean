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
example (D : DualGauges E) (h1 : finrank ℝ E = 1) (hpos : ∀ x, D.N x = 0 → x = 0) :
    ∃ S : E ≃L[ℝ] E, (∀ x, D.N x ≤ ‖S x‖) ∧ ∀ x, ‖S x‖ ≤ D.N x :=
  D.exists_euclidean_of_finrank_eq_one h1 hpos

-- The polar of a symmetric convex body is a symmetric convex body.
example {K : Set E} (hK : IsSymmBody K) : IsSymmBody (innerPolar K) :=
  hK.isSymmBody_innerPolar
