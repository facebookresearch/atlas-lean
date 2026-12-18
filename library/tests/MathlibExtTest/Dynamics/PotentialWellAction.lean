/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.PotentialWellAction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the action variable of a periodic oscillation

* For the harmonic oscillator `H(p, q) = p²/2 + q²/2`, the orbit of energy `E > 0` is
  `t ↦ (√(2E) sin t, √(2E) cos t)`, of least positive period `2π`, and its action is `E`.
* A constant curve has every positive period, so its action is `0`.
-/

namespace MathlibExtTest.Dynamics.PotentialWellAction

open Real MathlibExt.Dynamics.PotentialWellAction

/-- The orbits of the harmonic oscillator `H(p, q) = p²/2 + q²/2`, indexed by the energy. -/
private noncomputable def harmonicOrbit (E t : ℝ) : ℝ × ℝ :=
  (√(2 * E) * sin t, √(2 * E) * cos t)

/-- The orbit of energy `E > 0` has least positive period `2π`. -/
private theorem isLeast_period_harmonicOrbit {E : ℝ} (hE : 0 < E) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (harmonicOrbit E) T} (2 * π) := by
  refine ⟨⟨by positivity, fun t => ?_⟩, fun T ⟨hT, hper⟩ => ?_⟩
  · simp [harmonicOrbit, sin_add_two_pi, cos_add_two_pi]
  · have h0 := congrArg Prod.snd (hper 0)
    simp only [harmonicOrbit, zero_add, cos_zero, mul_one] at h0
    have hs : √(2 * E) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hc : cos T = 1 := by
      have := mul_left_cancel₀ hs (h0.trans (mul_one _).symm)
      exact this
    obtain ⟨n, hn⟩ := (cos_eq_one_iff T).mp hc
    have hn1 : (1 : ℝ) ≤ n := by
      have hpos : (0 : ℝ) < n := by
        by_contra h
        rw [not_lt] at h
        nlinarith [pi_pos]
      have hpos' : (0 : ℤ) < n := by exact_mod_cast hpos
      have h1 : (1 : ℤ) ≤ n := by omega
      exact_mod_cast h1
    nlinarith [pi_pos]

/-- The action of the harmonic oscillator's orbit of energy `E > 0` is `E`. -/
example {E : ℝ} (hE : 0 < E) : actionVariable harmonicOrbit E = E := by
  rw [actionVariable_eq_of_isLeast (isLeast_period_harmonicOrbit hE)]
  have hderiv : ∀ t, deriv (fun s => (harmonicOrbit E s).1) t = √(2 * E) * cos t := by
    intro t
    simp only [harmonicOrbit]
    rw [deriv_const_mul _ Real.differentiable_sin.differentiableAt, Real.deriv_sin]
  have hint : (fun t => (harmonicOrbit E t).2 * deriv (fun s => (harmonicOrbit E s).1) t) =
      fun t => (2 * E) * cos t ^ 2 := by
    funext t
    rw [hderiv]
    simp only [harmonicOrbit]
    have : √(2 * E) * √(2 * E) = 2 * E := Real.mul_self_sqrt (by linarith)
    calc √(2 * E) * cos t * (√(2 * E) * cos t) = (√(2 * E) * √(2 * E)) * cos t ^ 2 := by ring
      _ = 2 * E * cos t ^ 2 := by rw [this]
  rw [hint, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [cos_two_pi, sin_two_pi, cos_zero, sin_zero]
  field_simp
  ring

/-- A constant curve has every positive period, so the infimum of its periods is `0` and its
action is `0`. -/
example (E : ℝ) : actionVariable (fun _ _ => ((1 : ℝ), (1 : ℝ))) E = 0 := by
  have h : sInf {T : ℝ | 0 < T ∧ Function.Periodic (fun _ : ℝ => ((1 : ℝ), (1 : ℝ))) T} = 0 := by
    have hset : {T : ℝ | 0 < T ∧ Function.Periodic (fun _ : ℝ => ((1 : ℝ), (1 : ℝ))) T} =
        Set.Ioi 0 := by
      ext T
      simp [Function.Periodic]
    rw [hset, csInf_Ioi]
  rw [actionVariable, h, intervalIntegral.integral_same, mul_zero]

end MathlibExtTest.Dynamics.PotentialWellAction
