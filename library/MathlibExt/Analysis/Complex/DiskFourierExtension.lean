/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Extending an absolutely summable one-sided Fourier series into the disk

Use the same coefficients for a power series. Its polynomial partial sums converge uniformly up
to the boundary by the summable majorant, and the sum is holomorphic in the interior.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Complex

/-- **Uniform polynomial approximation up to the boundary of a disk.**
Let $R\ge0$ and suppose $\sum_{n\ge0}|c_n|R^n$ is finite. The partial sums of
$\sum_{n\ge0}c_n z^n$ converge uniformly on the closed disk of radius $R$ about zero. The sum
is continuous there and analytic on the open disk.

Source: Extension to the unit disk of absolutely summable one-sided Fourier data is posed as an
exercise in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.8,
Exercise 11.8.9, p. 206. The weighted arbitrary-radius statement and uniform polynomial
approximation on the closed disk are derived here. -/
theorem uniform_power_series_on_closed_disk {c : ℕ → ℂ} {R : ℝ≥0}
    (hc : Summable (fun n => ‖c n‖ * (R : ℝ) ^ n)) :
    let f := fun z : ℂ => ∑' n : ℕ, c n * z ^ n
    TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, c n * z ^ n) f atTop (closedBall 0 R) ∧
      ContinuousOn f (closedBall 0 R) ∧ AnalyticOnNhd ℂ f (ball 0 R) := by
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ closedBall 0 R) : ‖c n * z ^ n‖ ≤ ‖c n‖ * (R : ℝ) ^ n := by
    rw [norm_mul, norm_pow]
    have hz' := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) n
    exact mul_le_mul_of_nonneg_left hz' (norm_nonneg _)
  exact ⟨tendstoUniformlyOn_tsum_nat hc hbound, continuousOn_tsum (fun _ => by fun_prop) hc hbound,
    (differentiableOn_tsum_of_summable_norm hc (fun _ => by fun_prop) isOpen_ball
      (fun n z hz => hbound n z (ball_subset_closedBall hz))).analyticOnNhd isOpen_ball⟩

/-- **Extending one-sided Fourier data holomorphically to the unit disk.**
Suppose $c_n=0$ for negative integer $n$ and $\sum_{n\ge0}|c_n|<\infty$. There is a function
continuous on the closed unit disk and analytic in its interior whose value at $e^{i\theta}$ is
$\sum_{n\ge0}c_n e^{in\theta}$ for every real $\theta$. Including the zero negative-frequency
terms gives the same sum over all integer frequencies.

Source: The extension with the indicated nonnegative-frequency boundary series is posed as an
exercise in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.8,
Exercise 11.8.9, p. 206. The equivalent bilateral sum is derived here. -/
theorem exists_disk_extension_of_one_sided_fourier {c : ℤ → ℂ} (hneg : ∀ k < 0, c k = 0)
    (hc : Summable (fun n : ℕ => ‖c n‖)) :
    ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ AnalyticOnNhd ℂ f (ball 0 1) ∧
      ∀ θ : ℝ, HasSum (fun n : ℕ => c n * exp (n * (θ * I))) (f (exp (θ * I))) ∧
        HasSum (fun k : ℤ => c k * exp (k * (θ * I))) (f (exp (θ * I))) := by
  let a (n : ℕ) := c n
  let f (z : ℂ) := ∑' n : ℕ, a n * z ^ n
  obtain ⟨_, hcont, han⟩ := uniform_power_series_on_closed_disk (c := a) (R := 1) (by simpa [a])
  refine ⟨f, hcont, han, fun θ => ?_⟩
  have hbase : Summable (fun n : ℕ => a n * exp (θ * I) ^ n) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_pow, norm_exp_ofReal_mul_I, one_pow, mul_one, a] using hc
  have hnat : HasSum (fun n : ℕ => c n * exp (n * (θ * I))) (f (exp (θ * I))) := by
    simpa only [exp_nat_mul, a, f] using hbase.hasSum
  refine ⟨hnat, (Nat.cast_injective (R := ℤ)).hasSum_iff (f := fun k => c k * exp (k * (θ * I)))
    (fun k hk => ?_) |>.mp (by simpa only [Function.comp_def, Int.cast_natCast] using hnat)⟩
  have hk' : k < 0 := lt_of_not_ge (fun h => hk ⟨k.toNat, Int.toNat_of_nonneg h⟩)
  simp [hneg k hk']

end Complex
