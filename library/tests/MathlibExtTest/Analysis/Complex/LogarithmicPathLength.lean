/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.LogarithmicPathLength
import Mathlib.MeasureTheory.Integral.CircleIntegral

open Complex MeasureTheory Set LogarithmicPathLength
open scoped Real

-- Jiří Lebl, Basic Analysis II, v6.3, §9.2, Exercise 9.2.7(b,c), p. 81, https://www.jirka.org/ra/.
-- In complex coordinates circleMap 0 1 θ is (cos θ, sin θ). Integrate the *ordinary* speed.
example : (∫ θ in (0 : ℝ)..(2 * π), ‖deriv (circleMap 0 1) θ‖) = 2 * π := by
  simp [deriv_circleMap, norm_circleMap_zero]

example : (∫ t in (0 : ℝ)..1, ‖deriv (fun s : ℝ => circleMap 0 1 (2 * π * s)) t‖) = 2 * π := by
  have hd (t : ℝ) := (hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t
    ((hasDerivAt_id' t).const_mul (2 * π))
  have hv (t : ℝ) : ‖deriv (fun s : ℝ => circleMap 0 1 (2 * π * s)) t‖ = 2 * π := by
    change ‖deriv (circleMap 0 1 ∘ (fun s : ℝ => 2 * π * s)) t‖ = 2 * π
    rw [(hd t).deriv]; simp [norm_circleMap_zero, abs_of_pos Real.pi_pos]
  simp [hv]

-- Antipodal endpoints force logarithmic length at least π. No continuous choice of
-- principal logarithm along every competitor is assumed.
example {z v : ℝ → ℂ} (h0 : z 0 = 1) (h1 : z 1 = -1) (hv : ContinuousOn v (Icc 0 1))
    (hd : ∀ t ∈ Icc 0 1, HasDerivWithinAt z (v t) (Icc 0 1) t)
    (hn : ∀ t ∈ Icc 0 1, z t ≠ 0) : π ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ / ‖z t‖ := by
  have h := (shortest 1 (-1) one_ne_zero (by norm_num)).2 ⟨z, v, h0, h1, hv, hd, hn, rfl⟩
  simpa [log_neg_one, abs_of_pos Real.pi_pos] using h

-- A full positive turn has the same starting and ending point but nonzero increment.
example : ∃ z : ℝ → ℂ, z 0 = 1 ∧ z 1 = 1 ∧
    (∫ t in (0 : ℝ)..1, deriv z t / z t) = 2 * π * I ∧
    (∫ t in (0 : ℝ)..1, ‖deriv z t‖ / ‖z t‖) = 2 * π := by
  obtain ⟨h0, -, -, -, hw, hl⟩ := spiral 1 (2 * π * I) one_ne_zero
  exact ⟨_, h0, by simp [exp_two_pi_mul_I], hw,
    by simpa [abs_of_pos Real.pi_pos] using hl⟩
