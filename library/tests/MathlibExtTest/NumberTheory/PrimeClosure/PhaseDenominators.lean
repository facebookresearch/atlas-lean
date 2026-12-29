/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.PhaseDenominators

open Finset MathlibExt.NumberTheory.PrimeClosure
open scoped FourierTransform

example {θ : ℝ} {r : ℚ} (h : |θ - r| * (r.den : ℝ) ^ 2 ≤ 1)
    {d N : ℕ} (hd : 0 < d) (hu : 2 * d ≤ r.den) :
    ‖∑ n ∈ Ico 1 (N + 1), (𝐞 (θ * d * n) : ℂ)‖ ≤ (r.den : ℝ) := by
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs := (div_le_iff₀ (by positivity)).mp (phase_separation h hd hu)
  have he := geometric_bound (θ * d) (show 1 ≤ N + 1 by omega)
  calc
    _ ≤ ‖∑ n ∈ Ico 1 (N + 1), (𝐞 (θ * d * n) : ℂ)‖ *
        (‖((θ * d : ℝ) : UnitAddCircle)‖ * (2 * (r.den : ℝ))) :=
      le_mul_of_one_le_right (norm_nonneg _) hs
    _ ≤ r.den := by nlinarith [mul_le_mul_of_nonneg_right he hp.le]
