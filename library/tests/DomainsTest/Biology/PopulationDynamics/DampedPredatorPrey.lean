/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.DampedPredatorPrey
import Mathlib.Tactic.NormNum

/-!
# Tests for the damped predator–prey model

* Non-vacuity above the threshold: for `α = β = γ = σ = 1` and `δ = 2` (so `γ δ > α σ`,
  `a = 1` and `p_* = (1, 1)`), the constant pair `(1, 1)` solves the system and starts in the open
  quadrant, so `threshold_dynamics` applies to it; its conclusion gives positivity and the
  convergence to `(1, 1)`.
* For the same parameters the constant pair `(2, 0)`, the predator-free equilibrium, starts on the
  boundary of the quadrant, where the nonnegativity clause applies.
* The equilibrium characterization: every equilibrium of that model with a positive predator
  density is `(1, 1)`, and `(1, 2)` is not an equilibrium.
* The threshold: `a = 1 > 0` above it; for unit parameters (`γ δ = α σ`) the two equilibria
  coincide at `(1, 0)`; for `α = 2` and the other parameters `1` (`γ δ < α σ`), `a / β = -1 < 0`.
-/

open Filter Topology

namespace DomainsTest.Biology.PopulationDynamics.DampedPredatorPrey

open Domains.Biology.PopulationDynamics.DampedPredatorPrey

/-- The constant solution `(1, 1)` of the model `α = β = γ = σ = 1`, `δ = 2` stays positive and
converges to the coexistence equilibrium `(1, 1)`. -/
example : (∀ t : ℝ, 0 ≤ t → (0 : ℝ) < 1 ∧ (0 : ℝ) < 1) ∧
    Tendsto (fun _ : ℝ => ((1 : ℝ), (1 : ℝ))) atTop (𝓝 (1, 1)) := by
  obtain ⟨-, -, -, -, h⟩ := threshold_dynamics (α := 1) (β := 1) (γ := 1) (δ := 2) (σ := 1)
    one_pos one_pos one_pos two_pos one_pos (a := 1) (by norm_num)
  obtain ⟨-, h⟩ := h (fun _ => 1) (fun _ => 1)
    (fun t _ => by convert hasDerivAt_const t (1 : ℝ) using 1; norm_num)
    (fun t _ => by convert hasDerivAt_const t (1 : ℝ) using 1; norm_num)
  obtain ⟨hpos, hconv, -⟩ := h one_pos one_pos
  refine ⟨hpos, ?_⟩
  convert hconv (by norm_num) using 3 <;> norm_num

/-- For `α = β = γ = σ = 1` and `δ = 2`, the prey density of every solution starting in the open
quadrant tends to `σ / γ = 1`, and the predator density to `a / β = 1`. -/
example (x y : ℝ → ℝ) (hx : ∀ t, 0 ≤ t → HasDerivAt x (2 - 1 * x t - 1 * x t * y t) t)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (1 * x t * y t - 1 * y t) t) (hx0 : 0 < x 0) (hy0 : 0 < y 0) :
    Tendsto x atTop (𝓝 1) ∧ Tendsto y atTop (𝓝 1) := by
  obtain ⟨-, -, -, -, h⟩ := threshold_dynamics (α := 1) (β := 1) (γ := 1) (δ := 2) (σ := 1)
    one_pos one_pos one_pos two_pos one_pos (a := 1) (by norm_num)
  have hconv := ((h x y hx hy).2 hx0 hy0).2.1 (by norm_num)
  norm_num at hconv
  exact ⟨hconv.fst_nhds, hconv.snd_nhds⟩

/-- The constant solution `(2, 0)` at the predator-free equilibrium of the same model starts on the
boundary of the quadrant, and the nonnegativity clause applies to it. -/
example : ∀ t : ℝ, 0 ≤ t → (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 0 := by
  obtain ⟨-, -, -, -, h⟩ := threshold_dynamics (α := 1) (β := 1) (γ := 1) (δ := 2) (σ := 1)
    one_pos one_pos one_pos two_pos one_pos (a := 1) (by norm_num)
  exact (h (fun _ => 2) (fun _ => 0)
    (fun t _ => by convert hasDerivAt_const t (2 : ℝ) using 1; norm_num)
    (fun t _ => by convert hasDerivAt_const t (0 : ℝ) using 1; norm_num)).1
    (by norm_num) le_rfl

/-- For `α = β = γ = σ = 1` and `δ = 2`, an equilibrium with a positive predator density is
`(1, 1)`. -/
example (p : ℝ × ℝ) (hp : 2 - 1 * p.1 - 1 * p.1 * p.2 = 0 ∧ 1 * p.1 * p.2 - 1 * p.2 = 0)
    (hp2 : 0 < p.2) : p = (1, 1) := by
  obtain ⟨h, -⟩ := threshold_dynamics (α := 1) (β := 1) (γ := 1) (δ := 2) (σ := 1)
    one_pos one_pos one_pos two_pos one_pos (a := 1) (by norm_num)
  rcases (h p).1 hp with rfl | rfl
  · simp at hp2
  · norm_num

/-- The point `(1, 2)` is not an equilibrium of that model: the prey rate there is `2 - 1 - 2`. -/
example : ¬ ((2 : ℝ) - 1 * 1 - 1 * 1 * 2 = 0 ∧ (1 : ℝ) * 1 * 2 - 1 * 2 = 0) := by
  norm_num

/-- Above the threshold, for `α = β = γ = σ = 1` and `δ = 2`, `a = 1 > 0`. -/
example : (0 : ℝ) < 1 * 2 / 1 - 1 :=
  (threshold_dynamics (α := 1) (β := 1) (γ := 1) (δ := 2) (σ := 1)
    one_pos one_pos one_pos two_pos one_pos rfl).2.1 (by norm_num)

/-- At the threshold, for unit parameters, the coexistence equilibrium is the predator-free
equilibrium `(1, 0)`. -/
example : ((1 : ℝ) / 1, ((1 : ℝ) * 1 / 1 - 1) / 1) = (1 / 1, 0) :=
  (threshold_dynamics (α := 1) (β := 1) (γ := 1) (δ := 1) (σ := 1)
    one_pos one_pos one_pos one_pos one_pos rfl).2.2.1 rfl

/-- Below the threshold, for `α = 2` and the other parameters `1`, `a / β = -1 < 0`: the
coexistence equilibrium has left the quadrant. -/
example : ((1 : ℝ) * 1 / 1 - 2) / 1 < 0 :=
  (threshold_dynamics (α := 2) (β := 1) (γ := 1) (δ := 1) (σ := 1)
    two_pos one_pos one_pos one_pos one_pos rfl).2.2.2.1 (by norm_num)

example : ((1 : ℝ) * 1 / 1 - 2) / 1 = -1 := by norm_num

end DomainsTest.Biology.PopulationDynamics.DampedPredatorPrey
