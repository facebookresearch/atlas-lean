/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.CrossSection

noncomputable section

open scoped ContDiff Manifold
open Set Metric Manifold

-- The cross-section `{x₀} × S³` of `S¹ × S³`, through the identity diffeomorphism and the
-- constant homotopy, satisfies the per-sphere conditions of the Budney–Gabai wanted statement.
example (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsSmoothEmbedding (𝓡 3) ((𝓡 1).prod (𝓡 3)) ∞
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (x₀, p)) ∧
      IsConnected (range fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (x₀, p))ᶜ ∧
      ∃ K : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Continuous K ∧ (∀ p, K (0, p) = (x₀, p)) ∧ ∀ p, K (1, p) = (x₀, p) :=
  sphere_diffeomorph_comp_prodMk (Diffeomorph.refl _ _ ∞) (fun q ↦ q.2) (by fun_prop)
    (fun _ ↦ rfl) (fun _ ↦ rfl) x₀

-- A cross-section of a product with a Euclidean factor.
example (y : EuclideanSpace ℝ (Fin 2)) :
    IsSmoothEmbedding (𝓡 3) ((𝓡 2).prod (𝓡 3)) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (y, p)) :=
  isSmoothEmbedding_prodMk_left y

-- The circle with one point removed is connected.
example (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsConnected ({x₀}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  isConnected_sphere_compl_singleton x₀

-- Composing with a diffeomorphism keeps a smooth embedding.
example (Φ : Diffeomorph ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsSmoothEmbedding (𝓡 3) ((𝓡 1).prod (𝓡 3)) ∞ (Φ ∘ fun p ↦ (x₀, p)) :=
  (isSmoothEmbedding_prodMk_left x₀).diffeomorph_comp Φ
