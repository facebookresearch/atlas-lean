/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.DampedSineSeries

open Real
open scoped ContDiff

-- Negative damping ratios are allowed in the general closed form.
example (x : ℝ) : Summable (fun n : ℕ => (-1 / 2 : ℝ) ^ n * sin (n * x)) :=
  (hasSum_geometric_sine (r := -1 / 2) (by norm_num) x).summable

-- At zero damping the zeroth term still contributes nothing.
example (x : ℝ) : HasSum (fun n : ℕ => (0 : ℝ) ^ n * sin (n * x)) 0 := by
  simpa only [Complex.ofReal_zero, zero_mul, sub_zero, inv_one, Complex.one_im] using
    hasSum_geometric_sine (r := 0) (by norm_num) x

-- The smooth witness equals the ordered sum at every argument; in particular it vanishes at zero.
example : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ ∀ x : ℝ,
    (∑' n : ℕ, exp (-(n + 1 : ℝ)) * sin ((n + 1 : ℝ) * x)) = f x := by
  obtain ⟨f, hf, hs⟩ := exists_smooth_exp_damped_sine_sum
  exact ⟨f, hf, by simpa using (hs 0).tsum_eq.symm, fun x => (hs x).tsum_eq⟩
