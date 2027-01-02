/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.PredictiveCoding

/-!
# Tests for the fixed points of predictive coding

For a network with differentiable layers and depth $1$, the fixed-prediction learning update is the
negative gradient with no fixed-point condition; strict predictive coding has a fixed point whose
learning update is not zero; the strict learning update of the last layer is the negative gradient
of the free energy; and with one hidden layer the belief equals the forward pass exactly when its
error vanishes.
-/

namespace DomainsTest.Biology.Neuroscience.PredictiveCoding

open Cslib.MachineLearning.Backpropagation Domains.Biology.Neuroscience.PredictiveCoding
open scoped Gradient

variable {d p : ℕ → ℕ} (P : DifferentiablePNet d p) (θ : (k : ℕ) → EuclideanSpace ℝ (Fin (p k)))

/- With a single layer there are no hidden layers, so the fixed-prediction learning update is the
negative gradient of the loss outright. -/
example (x : EuclideanSpace ℝ (Fin (d 0))) (ℒ : EuclideanSpace ℝ (Fin (d 1)) → ℝ)
    (v : (ℓ : ℕ) → EuclideanSpace ℝ (Fin (d ℓ)))
    (hℒ : DifferentiableAt ℝ ℒ ((P.net θ).forward 1 x)) :
    fpaParamUpdate P θ x 1 (∇ ℒ ((P.net θ).forward 1 x)) (fun _ => ContinuousLinearMap.id ℝ _)
        v 0 =
      -∇ (fun t => ℒ ((P.net (Function.update θ 0 t)).forward 1 x)) (θ 0) :=
  (fpa_fixedPoint_eq_backprop P θ x 0 0 ℒ v (fun _ h1 h2 => absurd h2 (by omega)) hℒ).2.2

/- Strict predictive coding has a fixed point at which a learning update does not vanish. -/
example : ∃ (Q : DifferentiablePNet (fun _ => 1) (fun _ => 1)) (φ : ℕ → EuclideanSpace ℝ (Fin 1))
    (v : ℕ → EuclideanSpace ℝ (Fin 1)),
    strictInference Q φ v 1 = 0 ∧ strictParamUpdate Q φ v 1 ≠ 0 := by
  obtain ⟨Q, -, -, h2, -, h4, -, -⟩ := strict_fixedPoint_counterexample
  exact ⟨Q, _, _, h2, by rw [h4]; simp⟩

/- For a network of depth `2` the learning update of the last layer descends the free energy. -/
example (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k))) :
    strictParamUpdate P θ v 1 = -∇ (fun t => freeEnergy P (Function.update θ 1 t) 2 v) (θ 1) :=
  (strict_updates_eq_neg_gradient P θ 2 v).2 1 (by omega)

/- With one hidden layer, the belief equals the forward pass exactly when its error vanishes. -/
example (x : EuclideanSpace ℝ (Fin (d 0))) (y : EuclideanSpace ℝ (Fin (d 2)))
    (v : (k : ℕ) → EuclideanSpace ℝ (Fin (d k))) (hx : v 0 = x) (hy : v 2 = y)
    (hfix : strictInference P θ v 1 = 0) :
    (∀ ℓ, ℓ ≤ 1 → v ℓ = (P.net θ).forward ℓ x) ↔ strictError P θ v 1 = 0 := by
  have h := (strict_fixedPoint P θ 1 x y v hx hy fun ℓ h1 h2 => by
    obtain rfl : ℓ = 1 := by omega
    exact hfix).2.2
  rw [h]
  constructor
  · exact fun he => he 1 le_rfl le_rfl
  · intro he ℓ h1 h2
    obtain rfl : ℓ = 1 := by omega
    exact he

end DomainsTest.Biology.Neuroscience.PredictiveCoding
