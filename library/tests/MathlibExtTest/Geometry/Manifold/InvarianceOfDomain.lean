/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.InvarianceOfDomain

open MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted
open scoped Manifold

-- The charted-space theorem applies directly to the Euclidean plane.
example (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hf : Continuous f) (hinj : Function.Injective f) : IsOpenMap f := by
  exact invarianceOfDomain_chartedSpace
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin f hf hinj

-- The theorem specializes to continuous injections of the Euclidean plane.
example (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hf : Continuous f) (hinj : Function.Injective f) : IsOpenMap f := by
  exact invarianceOfDomain_manifold
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin f hf hinj
