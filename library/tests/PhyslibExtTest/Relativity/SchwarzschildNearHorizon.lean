/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.SchwarzschildNearHorizon
import Mathlib.Tactic.NormNum

/-! # Diagnostics for near-horizon Schwarzschild geometry and Euclidean cone angle -/

open Filter SchwarzschildNearHorizon Topology

-- Unit-mass Schwarzschild exterior at r = 4, t = 0: U < 0 < V and U V = -exp 2.
example : kruskalU 1 0 4 * kruskalV 1 0 4 = -Real.exp 2 := by
  have h := (kruskal_exterior_identities (M := 1) (t := 0) (r := 4) one_pos (by norm_num)).2.2.1
  convert h using 1
  norm_num

-- Section B: proper distance is a bijection (2, ∞) → (0, ∞) and has derivative (1 - 2/r)⁻¹/².
example : Set.BijOn (properDistance 1) (Set.Ioi 2) (Set.Ioi 0) := by
  simpa using (bijOn_properDistance (M := 1) one_pos).2

example : HasDerivAt (properDistance 1) (Real.sqrt (lapse 1 4))⁻¹ 4 :=
  hasDerivAt_properDistance (M := 1) (r := 4) one_pos (by norm_num)

example :
    Tendsto (fun r : ℝ => staticProperAcceleration 1 r * Real.sqrt (lapse 1 r))
      (𝓝[>] 2) (𝓝 (1 / 4)) := by
  simpa using (nearHorizon_rindler_limit_and_surfaceGravity (M := 1) one_pos).2.2.2

-- Section C: zero conical deficit on the Euclidean Schwarzschild section at M = 1 iff β = 8 π.
example {β : ℝ} (hβ : 0 < β)
    (hlim : Tendsto (fun r : ℝ => euclideanCircumference 1 β r / properDistance 1 r)
      (𝓝[>] 2) (𝓝 (2 * Real.pi))) : β = 8 * Real.pi := by
  have h := (euclidean_conical_period_iff (M := 1) (β := β) one_pos hβ).2.1.mp
    (by simpa using hlim)
  simpa using h

-- Section D: photon-only blackbody evaporation lifetime for M₀ = 1 is 5120 π, half-mass time is
-- 7 t_ev / 8, and any continuous solution on [0, t_ev] vanishes at t_ev.
example : evaporationLifetime (Real.pi ^ 2 / 60) 1 = 5120 * Real.pi := by
  have h := (evaporation_ode_unique_and_lifetime (σ := Real.pi ^ 2 / 60) (M₀ := 1)
    (by positivity) one_pos).2.2.2.2.2.2.2.2.2
  simpa using h

example {σ M₀ : ℝ} (hσ : 0 < σ) (hM₀ : 0 < M₀) :
    evaporationMass σ M₀ ((7 / 8) * evaporationLifetime σ M₀) = M₀ / 2 :=
  (evaporation_ode_unique_and_lifetime hσ hM₀).2.2.2.2.2.2.2.2.1

example {σ M₀ : ℝ} (hσ : 0 < σ) (hM₀ : 0 < M₀) (N : ℝ → ℝ)
    (hcont : ContinuousOn N (Set.Icc 0 (evaporationLifetime σ M₀)))
    (h0 : N 0 = M₀)
    (hode : ∀ t ∈ Set.Ioo 0 (evaporationLifetime σ M₀), 0 < N t ∧
      HasDerivAt N (-(σ * (16 * Real.pi * N t ^ 2) * (1 / (8 * Real.pi * N t)) ^ 4)) t) :
    N (evaporationLifetime σ M₀) = 0 :=
  (evaporation_ode_unique_and_lifetime hσ hM₀).2.2.2.2.2.2.2.1 N hcont h0 hode
