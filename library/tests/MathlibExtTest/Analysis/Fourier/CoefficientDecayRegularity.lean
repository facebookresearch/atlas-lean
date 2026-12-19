/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.CoefficientDecayRegularity

/-! # Checks for Fourier series with polynomial coefficient decay -/

open Complex FourierSeries Filter
open scoped Topology

-- The exceptional zero mode need not obey the bound: the constant may be nonzero even with C = 0.
example : Continuous (fun x : ℝ ↦
    ∑' n : ℤ, (Pi.single 0 7 : ℤ → ℂ) n * exp (I * n * x)) := by
  apply (uniform_fourier_of_power_decay (C := 0) (α := 2) (by norm_num) _).2.2
  intro n hn; simp [Pi.single_eq_of_ne hn]

-- The sign of the frequency matters: the derivative of the lone negative mode at zero is -i.
example : HasDerivAt (fun x : ℝ ↦ ∑' n : ℤ, (Pi.single (-1) 1 : ℤ → ℂ) n * exp (I * n * x))
    (-I) 0 := by
  let c : ℤ → ℂ := Pi.single (-1) 1
  have h1 : Summable (fun n ↦ ‖c n‖) := summable_of_ne_finset_zero (s := {-1}) (by
    intro n hn; simp only [Finset.mem_singleton] at hn; simp [c, Pi.single_eq_of_ne hn])
  have h2 : Summable (fun n ↦ ‖I * n * c n‖) := summable_of_ne_finset_zero (s := {-1}) (by
    intro n hn; simp only [Finset.mem_singleton] at hn; simp [c, Pi.single_eq_of_ne hn])
  convert! hasDerivAt_fourier_of_summable_moment h1 h2 0 using 1
  rw [tsum_eq_single (-1)]
  · simp [c]
  · intro n hn; simp [c, Pi.single_eq_of_ne hn]

-- Order two uses the strict decay threshold alpha > 3; no estimate at index zero is required.
example {c : ℤ → ℂ} (hc : ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ 1 / |(n : ℝ)| ^ (4 : ℝ)) :
    ContDiff ℝ 2 (fun x : ℝ ↦ ∑' n : ℤ, c n * exp (I * n * x)) := by
  exact contDiff_fourier_of_power_decay 2 (by norm_num : (2 : ℕ) + (1 : ℝ) < 4) hc
