/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.GeneralizedGronwall

/-! # Checks for the generalized Gronwall inequality -/

@[expose] public section

open MeasureTheory WantedExt.Analysis.GeneralizedGronwallWanted

private lemma integral_one (a b : ℝ) : (∫ _ in a..b, (1 : ℝ)) = b - a := by
  simp [intervalIntegral.integral_const]

-- The weighted estimate applies to strictly decreasing forcing.
example (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    1 ≤ 1 - t + ∫ s in (0 : ℝ)..t, (1 - s) * Real.exp (t - s) := by
  have h := generalized_gronwall 1 zero_le_one (fun _ => 1) (fun s => 1 - s) (fun _ => 1)
    (fun _ _ => zero_le_one) intervalIntegrable_const (by simp [intervalIntegrable_const])
    (fun x _ => by
      have hc : Continuous (fun s : ℝ => (1 - s) * Real.exp (x - s)) := by fun_prop
      simpa only [mul_one, integral_one] using hc.intervalIntegrable 0 x)
    (fun x _ => by simp only [one_mul, integral_one, sub_zero]; linarith)
  simpa only [mul_one, integral_one] using h.1 t ht

-- With constant forcing, comparison with the exponential bounds an affine function.
example (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 1 + t ≤ Real.exp t := by
  have hcont : Continuous (fun s : ℝ => 1 + s) := continuous_const.add continuous_id
  have h := generalized_gronwall 1 zero_le_one (fun s => 1 + s) (fun _ => 1) (fun _ => 1)
    (fun _ _ => zero_le_one) intervalIntegrable_const
    (by simpa only [one_mul] using hcont.intervalIntegrable 0 1)
    (fun x _ => by
      have hc : Continuous (fun s : ℝ => Real.exp (x - s)) := by fun_prop
      simpa only [one_mul, integral_one] using hc.intervalIntegrable 0 x)
    (fun x hx => by
      have hle : (∫ _ in (0 : ℝ)..x, (1 : ℝ)) ≤ ∫ s in (0 : ℝ)..x, 1 + s :=
        intervalIntegral.integral_mono_on hx.1 intervalIntegrable_const
          (hcont.intervalIntegrable 0 x) (fun s hs => le_add_of_nonneg_right hs.1)
      simp only [one_mul]
      rw [integral_one, sub_zero] at hle
      exact add_le_add_right hle 1)
  simpa only [one_mul, integral_one, sub_zero] using h.2 (fun _ _ _ _ _ => le_rfl) t ht
