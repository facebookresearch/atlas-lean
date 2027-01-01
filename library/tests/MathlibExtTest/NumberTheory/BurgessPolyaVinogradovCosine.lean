/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine

open Real MetaMathlibExt.AbsoluteCosine

-- The first harmonic is negative even at the lower endpoint of the shift interval.
example : (2 / π * ∫ t in (0 : ℝ)..π, |cos t - 0.32| * cos t) ≤ -0.39 := by
  have h := (coefficient_bounds (k := 0.32) le_rfl (by norm_num)).1.1
  simp only [Nat.cast_one, one_mul] at h
  linarith

-- The pointwise expansion also holds at the corner of the absolute value.
example {k x : ℝ} (h : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - k| = 1 - k)
    (hx : cos x = k) :
    ∃ c : ℕ → ℝ, HasSum c 0 ∧ HasSum (fun j => c j * cos (↑(j + 1) * x)) (k - 1) := by
  obtain ⟨c, hc, hz, _⟩ := expansion h
  exact ⟨c, hz, by simpa [hx, neg_sub] using hc x⟩

-- The first truncation point is admissible for the weighted tail.
example {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (deriv riemannZeta) s‖ ≤ 2 / ‖s - 1‖ ^ 3 + (2 + ‖s‖ * 2) := by
  simpa using MetaMathlibExt.ZetaTruncation.second hs (N := 1) le_rfl

open MetaMathlibExt.ZetaTruncation

-- The two estimates meet at the chosen frequency cutoff.
example {s : ℂ} (hr : 1 < s.re) (hr' : s.re ≤ 1.01) (ht : |s.im| = 0.9) :
    1 / 12 ≤ ‖riemannZeta s‖ * ‖s - 1‖ ∧ ‖riemannZeta s‖ ≤ log (|s.im| + 3) + 4 :=
  ⟨(near hr hr' ht.le).1, away hr (by linarith) ht.ge⟩

example {b : ℝ} (hb : 0 < b) : HasSum (weight b) (log ‖riemannZeta (↑(1 + b : ℝ))‖) := by
  simpa using log_series hb 0

example {t : ℝ} (ht : 0.9 ≤ |t|) :
    1 / (50 * (log (|t| + 3) + 2) ^ 3) ≤ ‖riemannZeta (↑(1 + 0.01 : ℝ) + t * Complex.I)‖ :=
  lower (by norm_num) le_rfl ht

-- At frequency zero, the offset cancels even when the shift in the exponent is tiny.
example {b k : ℝ} (hb : 0 < b) (hb' : b ≤ 0.01)
    (hk : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - k| = 1 - k) :
    ∃ M, HasSum (fun n => weight b n * |1 - k|) M ∧
      M ≤ (1 - k) * log ‖riemannZeta (↑(1 + b : ℝ))‖ + 2.36 * log (log 3) + 6.085 := by
  simpa using smoothed hk hb hb' 0

example {K : ℝ} (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K) :
    ∑ p ∈ (Finset.Iic ⌊exp 1⌋₊).filter Nat.Prime, |1 - K| / p ≤
      (2 + 2 * K) * log (log 3) + 7.28 := by
  simpa using MetaMathlibExt.sum_abs_cos_sub_div_primes_le hK zero_lt_one le_rfl 0
