/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Configuration.CollaredSimplex

noncomputable section

open Metric
open scoped unitInterval
open unitInterval OrderedSimplex

-- Budney–Gabai, Definition 12.11: `E³ = C₃⟨I⟩ ∪ (∂C₃⟨I⟩ × [0, 1])` is a closed 3-ball whose
-- boundary sphere is the outer face of the collar.
example : ∃ e : collared 3 ≃ₜ closedBall (0 : Fin 3 → ℝ) 2,
    ∀ q, ‖(e q : Fin 3 → ℝ)‖ = 2 ↔ q.1.2 = 1 :=
  exists_homeomorph_collared

-- `E⁵ = E³ × I²` is a closed 5-ball.
example : ∃ e : collared 3 × I × I ≃ₜ closedBall (0 : (Fin 3 → ℝ) × ℝ × ℝ) 1,
    ∀ q, ‖(e q : (Fin 3 → ℝ) × ℝ × ℝ)‖ = 1 ↔
      q.1.1.2 = 1 ∨ q.2.1 = 0 ∨ q.2.1 = 1 ∨ q.2.2 = 0 ∨ q.2.2 = 1 :=
  exists_homeomorph_collared_prod

-- The collar is attached along the four faces `x = 0`, `x = y`, `y = z` and `z = 1`.
example (p : OrderedSimplex 3) (t : I) :
    (p, t) ∈ collared 3 ↔
      t = 0 ∨ p.1 0 = 0 ∨ p.1 0 = p.1 1 ∨ p.1 1 = p.1 2 ∨ p.1 2 = 1 := by
  rw [collared, Set.mem_ofPred_eq, mem_boundary_three_iff]

-- The ordered simplex in dimension one is the unit interval, a closed ball.
example : ∃ e : OrderedSimplex 1 ≃ₜ closedBall (0 : Fin 1 → ℝ) 1,
    ∀ p, ‖(e p : Fin 1 → ℝ)‖ = 1 ↔ p ∈ boundary 1 :=
  exists_homeomorph_closedBall
