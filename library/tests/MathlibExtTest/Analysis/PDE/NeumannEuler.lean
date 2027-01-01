/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannEuler

/-!
# A forced Neumann step on the unit ball

Specialize the fixed-test bound to one step with unit forcing bound.
-/

open Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

local notation "Ω" => ball (0 : E 3) 1

example : ∃ K : ℝ, 0 < K ∧ ∀ v : ScalarL2 Ω, ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
    ∀ f : ScalarL2 Ω, ‖f‖ ≤ 1 → ∃ (u : ScalarL2 Ω) (g : Grad Ω),
      IsStep s 0 f u g ∧ |⟪u, v⟫| ≤ K * mass v := by
  obtain ⟨K, hK, h⟩ := exists_pairing_bound
    (show IsSmoothBoundedDomain Ω from isSmoothBoundedDomain_ball) one_pos
  refine ⟨K, hK, fun v => ?_⟩
  obtain ⟨r, hr, h⟩ := h v
  refine ⟨min r 1, lt_min hr one_pos, fun s hs hsr f hf => ?_⟩
  obtain ⟨u, g, hu⟩ := exists_step hs 0 f
  refine ⟨u, g, hu, ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hsr
  let y : ℕ → ScalarL2 Ω := fun k => if k = 0 then 0 else u
  simpa [y] using h s ⟨hs, h₁⟩ 1 (by simpa using h₂) 1 zero_le_one y (fun _ => f) rfl
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact ⟨hf, g, hu⟩)
