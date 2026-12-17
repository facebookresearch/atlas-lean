/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.DissipativeSystem
import Mathlib.Tactic.NormNum

/-! Regression tests for dissipativity on a closed time half-line. -/

namespace MathlibExt.Analysis.Numerical

open scoped InnerProductSpace

private abbrev State := EuclideanSpace ℝ (Fin 1)

private noncomputable def e : State := EuclideanSpace.single 0 1

-- This field expands only at time 1 and contracts at every other time.
private noncomputable def pulse (x : ℝ) (u : State) : State :=
  if x = 1 then u else -u

private noncomputable def translation (x : ℝ) (_u : State) : State := x • e

private theorem inner_e_e : ⟪e, e⟫_ℝ = 1 := by
  rw [e, EuclideanSpace.inner_single_left]
  simp

-- At time 1, the difference between the images of e and 0 is e.
private theorem inner_pulse_at_one : ⟪pulse 1 e - pulse 1 0, e - 0⟫_ℝ = 1 := by
  simpa only [pulse, eq_self, ite_true, sub_zero] using inner_e_e

-- After time 1, the image difference is the negative of the state difference.
private theorem inner_pulse_after_one {x : ℝ} (hx : 1 < x) (u v : State) :
    ⟪pulse x u - pulse x v, u - v⟫_ℝ = -‖u - v‖ ^ 2 := by
  simp only [pulse, ite_eq_right hx.ne']
  rw [neg_sub_neg, ← neg_sub u v, inner_neg_left, real_inner_self_eq_norm_sq]

private theorem inner_translation (x : ℝ) (u v : State) :
    ⟪translation x u - translation x v, u - v⟫_ℝ = 0 := by
  simp [translation]

-- A state-independent field attains zero, so the inequality cannot be strict.
example (x₀ : ℝ) : IsDissipativeSystem x₀ translation := by
  by_contra h
  obtain ⟨x, _, u, v, hpos⟩ := not_isDissipativeSystem_iff.mp h
  rw [inner_translation] at hpos
  exact (lt_irrefl 0) hpos

private theorem pulse_not_dissipative {x₀ : ℝ} (hx₀ : x₀ ≤ 1) :
    ¬ IsDissipativeSystem x₀ pulse :=
  not_isDissipativeSystem_iff.mpr ⟨1, hx₀, e, 0, by rw [inner_pulse_at_one]; norm_num⟩

-- The same witness is detected both at the endpoint and strictly after it.
example : ¬ IsDissipativeSystem 1 pulse := pulse_not_dissipative le_rfl

example : ¬ IsDissipativeSystem 0 pulse := pulse_not_dissipative (by norm_num)

-- Once the cutoff is past the expansion, that time is irrelevant.
example : IsDissipativeSystem 2 pulse := by
  by_contra h
  obtain ⟨x, hx, u, v, hpos⟩ := not_isDissipativeSystem_iff.mp h
  have h₁ : (1 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  rw [inner_pulse_after_one h₁] at hpos
  exact (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _))) hpos

end MathlibExt.Analysis.Numerical
