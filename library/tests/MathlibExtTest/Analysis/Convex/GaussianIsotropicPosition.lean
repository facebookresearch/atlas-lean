/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.GaussianIsotropicPosition

open MathlibExt.GeometryOfNumbers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- Bobkov: a symmetric convex body in isotropic Gaussian position has the largest Gaussian
-- measure among its images under determinant-one maps.
example (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hint : (interior K).Nonempty) {s : ℝ} (hs : 0 < s) (hiso : IsGaussIsotropic s K)
    (A : E ≃L[ℝ] E) (hA : LinearMap.det (A : E →ₗ[ℝ] E) = 1) :
    gaussMass s (A '' K) ≤ gaussMass s K :=
  gaussMass_image_le_of_isGaussIsotropic K hconv hcomp hsymm hint hs hiso A hA
