/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.BlackScholesLogVariable

/-!
# Tests for the Black–Scholes equation in a logarithmic space variable

The asset price itself, `V t S = S`, solves the Black–Scholes equation with terminal values
`K S = S`. In the logarithmic variable it becomes `v t x = exp x`, which solves
`v_t + D v_xx + (r - D) v_x - r v = 0`: the terms `D exp x` and `- D exp x` cancel, which is the
`- D v_x` contributed by the second-order term. The multiplied function
`exp (α x + β t) * exp x` then solves the reverse-time heat equation `w_t + D w_xx = 0`.
-/

open Real Set
open MathlibExt.Analysis.PDE.BlackScholesLogVariable

namespace BlackScholesLogVariableTests

/-- The asset price `V t S = S` solves the Black–Scholes terminal problem with `K S = S`. -/
lemma asset_solves (σ r T : ℝ) :
    (∀ t < T, ∀ S > 0, deriv (fun _ : ℝ => S) t + σ ^ 2 / 2 * S ^ 2 * deriv (deriv fun S => S) S +
        r * S * deriv (fun S => S) S - r * S = 0) ∧ ∀ S > (0 : ℝ), S = S := by
  refine ⟨fun t _ S _ => ?_, fun S _ => rfl⟩
  simp [deriv_id'']

/-- In the logarithmic variable, `v t x = exp x` solves the constant-coefficient equation. -/
example (σ r T : ℝ) (hσ : 0 < σ) :
    ∀ t < T, ∀ x : ℝ, deriv (fun _ : ℝ => exp x) t +
        σ ^ 2 / 2 * deriv (deriv fun y => exp y) x +
        (r - σ ^ 2 / 2) * deriv (fun y => exp y) x - r * exp x = 0 := by
  obtain ⟨h1, -, -⟩ := logarithmic_space_variable (r := r) (T := T) (V := fun _ S => S)
    (K := fun S => S) hσ (fun _ _ _ _ => differentiableAt_const _)
    (fun _ _ => contDiff_id.contDiffOn)
  exact (h1.1 (asset_solves σ r T)).1

/-- The multiplier: `w t x = exp (α x + β t) * exp x`, with the theorem's `α` and `β`, solves the
reverse-time heat equation `w_t + D w_xx = 0`. -/
example (σ r T : ℝ) (hσ : 0 < σ) (t : ℝ) (ht : t < T) (x : ℝ) :
    deriv (fun τ => exp ((r - σ ^ 2 / 2) / (2 * (σ ^ 2 / 2)) * x +
          (-r - (σ ^ 2 / 2 - r) ^ 2 / (4 * (σ ^ 2 / 2))) * τ) * exp x) t +
        σ ^ 2 / 2 * deriv (deriv fun y => exp ((r - σ ^ 2 / 2) / (2 * (σ ^ 2 / 2)) * y +
          (-r - (σ ^ 2 / 2 - r) ^ 2 / (4 * (σ ^ 2 / 2))) * t) * exp y) x = 0 := by
  obtain ⟨h1, h2, -⟩ := logarithmic_space_variable (r := r) (T := T) (V := fun _ S => S)
    (K := fun S => S) hσ (fun _ _ _ _ => differentiableAt_const _)
    (fun _ _ => contDiff_id.contDiffOn)
  exact (h2 t ht x).1 ((h1.1 (asset_solves σ r T)).1 t ht x)

end BlackScholesLogVariableTests
