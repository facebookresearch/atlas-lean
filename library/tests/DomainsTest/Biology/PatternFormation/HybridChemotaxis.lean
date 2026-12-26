/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.HybridChemotaxis

/-!
# Checks for the hybrid particle system
-/

open Domains.Biology.PatternFormation.HybridChemotaxis

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable (p : Parameters)

example (a : Plane) (v : Fin 2 → Plane) :
    alignment p (fun _ => a) v 0 = (p.β / 2) • (v 1 - v 0) := by
  rw [alignment_coincident, Fin.sum_univ_two]
  simp

example (x v : Fin 2 → Plane) : alignment p x v 0 = -alignment p x v 1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa [Fin.sum_univ_two] using sum_alignment p x v

example (q : Profile p) (x : ℝ → Fin 2 → Plane) (y : Plane) : signal p q x 0 y = 0 := by
  simp [signal]

example : kernel p 0 = 0 := by simp [kernel]

example : 0 < kernel p 1 := by
  have := p.R_pos
  have := p.D_pos
  have := p.γ_pos
  have := p.ξ_pos
  unfold kernel
  dsimp
  positivity

-- Even a single cell interacts with its past positions.
example (x : ℝ → Fin 1 → Plane) (t : ℝ) :
    memoryForce p x t 0 = -(∫ τ in (0 : ℝ)..t, kernel p (t - τ) • (x t 0 - x τ 0)) := by
  simp [memoryForce]

-- A stationary pair at any common position solves the entire linearized system.
example (a : Plane) : IsLinearizedSolution (N := 2) p (fun _ _ => a) 0 := by
  intro t _ i
  simp only [Pi.zero_apply, sub_self, Finset.sum_const_zero, smul_zero, memoryForce,
    alignment_coincident, intervalIntegral.integral_zero, neg_zero, add_zero]
  exact ⟨intervalIntegrable_const, (hasDerivAt_const t a).hasDerivWithinAt,
    (hasDerivAt_const t (0 : Plane)).hasDerivWithinAt⟩
