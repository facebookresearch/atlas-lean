/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Numerical.GodunovOrderBarrier
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Godunov's order barrier

The three moment equations on offsets `-1, 0, 1` give the Lax–Wendroff weights below.
At Courant number `1/2` they turn a nondecreasing step into a sequence with an undershoot.
The two integer cases check the sign of the exact shift.
-/

open MathlibExt.Analysis.Numerical.GodunovOrderBarrier

private def stencil : Finset ℤ := {-1, 0, 1}

private noncomputable def weights (ν : ℝ) (m : ℤ) : ℝ :=
  if m = -1 then ν * (ν + 1) / 2 else if m = 0 then 1 - ν ^ 2
  else if m = 1 then ν * (ν - 1) / 2 else 0

private lemma exact_quadratics (ν : ℝ) : ReproducesQuadratics stencil (weights ν) ν := by
  rw [reproducesQuadratics_iff_moments]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [stencil, weights] <;> ring

-- The three coefficients are 3/8, 3/4 and -1/8 at Courant number 1/2.
example : ReproducesQuadratics stencil (weights (1 / 2)) (1 / 2) ∧
    ¬ PreservesMonotonicity stencil (weights (1 / 2)) := by
  have hq := exact_quadratics (1 / 2)
  refine ⟨hq, not_preservesMonotonicity_of_noninteger ?_ hq⟩
  intro k hk
  have he : (k : ℝ) * 2 = 1 := (eq_div_iff (by norm_num)).mp hk
  have hi : k * 2 = 1 := by exact_mod_cast he
  omega

-- Compute the failure on adjacent nodes directly, independently of the order barrier.
example :
    let u : ℤ → ℝ := fun j => if 0 ≤ j then 1 else 0
    let v := update stencil (weights (1 / 2)) u
    Monotone u ∧ v (-2) = 0 ∧ v (-1) = -1 / 8 ∧ ¬ Monotone v := by
  intro u v
  have hl : v (-2) = 0 := by norm_num [v, update, weights, stencil, u]
  have hr : v (-1) = -1 / 8 := by norm_num [v, update, weights, stencil, u]
  refine ⟨?_, hl, hr, ?_⟩
  · intro i j hij
    by_cases hi : 0 ≤ i
    · simp [u, hi, hi.trans hij]
    by_cases hj : 0 ≤ j <;> norm_num [u, hi, hj]
  · intro hv
    have h := hv (by decide : (-2 : ℤ) ≤ -1)
    norm_num [hl, hr] at h

-- A positive unit Courant number samples the left neighbor.
example : IsShift stencil (weights 1) 1 ∧
    ∀ u j, update stencil (weights 1) u j = u (j - 1) := by
  have hp : PreservesMonotonicity stencil (weights 1) := by
    rw [preservesMonotonicity_iff]
    intro m hm
    simp [stencil] at hm
    rcases hm with rfl | rfl | rfl <;> norm_num [weights]
  obtain ⟨k, hk, hs, hu⟩ := order_barrier hp (exact_quadratics 1)
  have he : k = 1 := by exact_mod_cast hk
  subst k
  exact ⟨hs, hu⟩

-- A negative unit Courant number samples the right neighbor. On this one-point stencil
-- the coefficient function has negative values outside the stencil, which are irrelevant.
example :
    let c : ℤ → ℝ := fun m => m
    PreservesMonotonicity {1} c ∧ ReproducesQuadratics {1} c (-1) ∧
      ∀ u j, update {1} c u j = u (j + 1) := by
  intro c
  have hs : IsShift {1} c (-1) := by norm_num [IsShift, c]
  refine ⟨hs.preservesMonotonicity, ?_, ?_⟩
  · simpa using hs.reproducesQuadratics
  · intro u j
    simpa using hs.update_eq u j
