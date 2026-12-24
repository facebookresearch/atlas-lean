/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.ReciprocalStepClock
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set Real Filter Function
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §5.4, Exercise 5.4.7, p. 212.
-- Logarithmic growth is negligible compared with linear growth at positive infinity.
example : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

-- An Abel function here is not an injective change of variable: reciprocal starting points
-- have the same next iterate and thus the same clock reading. Its values also admit explicit
-- bounds: using the step from 1 to 2 improves the upper bound at 1.
example : ∃ A : ℝ → ℝ, ContinuousOn A (Ioi 0) ∧ (∀ x > 0, A x⁻¹ = A x) ∧
    A 1 ∈ Icc (2 - log 2) (9/4 - log 2) := by
  obtain ⟨A, hc, hs, hb, -⟩ := exists_reciprocal_step_abel
  refine ⟨A, hc, fun x hx => ?_, ?_⟩
  · have h₁ := hs x hx; have h₂ := hs x⁻¹ (inv_pos.mpr hx)
    rw [inv_inv, add_comm] at h₂; linarith
  · have h₁ := hs 1 zero_lt_one; norm_num at h₁
    have h₂ := hb 2 (by norm_num); norm_num at h₂
    constructor <;> linarith

-- Scaling the increment to 4/y changes the logarithmic coefficient to 2. Subtracting log n
-- instead cannot give a finite limit, while subtracting 2 log n does give one.
example : let v (n : ℕ) := (fun y : ℝ => y + 4/y)^[n] 2
    (∃ L : ℝ, Tendsto (fun n : ℕ => (v n)^2 - 8*n - 2*log n) atTop (𝓝 L)) ∧
      ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => (v n)^2 - 8*n - log n) atTop (𝓝 L) := by
  intro v
  let u (n : ℕ) := (fun y : ℝ => y + y⁻¹)^[n] 1
  have ev (n : ℕ) : v n = 2 * u n := by
    induction n with
    | zero => norm_num [v, u]
    | succ n ih =>
      have ev' : v (n+1) = v n + 4 / v n := iterate_succ_apply' ..
      have eu' : u (n+1) = u n + (u n)⁻¹ := iterate_succ_apply' ..
      rw [ev', eu', ih]; ring_nf
  obtain ⟨C, -, H⟩ := reciprocal_step_log_correction (x := 1) zero_lt_one
  constructor
  · refine ⟨4*C, ?_⟩
    have h := ((H (1/2) C).mpr ⟨rfl, rfl⟩).const_mul 4
    apply h.congr' (Eventually.of_forall fun n => ?_)
    rw [ev]; change 4 * ((u n)^2 - 2*n - 1/2*log n) = _; ring
  · rintro ⟨L,h⟩
    have h' : Tendsto (fun n : ℕ => (u n)^2 - 2*n - (1/4)*log n) atTop (𝓝 (L/4)) := by
      apply (h.div_const 4).congr' (Eventually.of_forall fun n => ?_)
      rw [ev]; ring
    have bad := ((H (1/4) (L/4)).mp h').1; norm_num at bad
