/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Pointwise sharpness of the geometric majorant on the unit disk

Rotate the geometric series so all its terms have the same argument at the prescribed point.
This gives equality in the norm bound there. The rotation may depend on the point.
-/

public section

open Metric

namespace Complex

/-- **The geometric majorant is attained at every prescribed disk point.**
For each $z$ with $|z|<1$, there is a function analytic on the open unit disk with a power
series about zero, all of whose coefficients have modulus one, for which
$|f(z)|=1/(1-|z|)$. The function may depend on the chosen point.

Source: The upper bound is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3, Exercise 11.3.11,
p. 162. Attainment at each point by a rotated geometric series is derived here. -/
theorem exists_power_series_attaining_geometric_bound {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ (f : ℂ → ℂ) (c : ℕ → ℂ), AnalyticOnNhd ℂ f (ball 0 1) ∧ (∀ n, ‖c n‖ = 1) ∧
      (∀ t ∈ ball (0 : ℂ) 1, HasSum (fun n => c n * t ^ n) (f t)) ∧
      ‖f z‖ = 1 / (1 - ‖z‖) := by
  obtain ⟨u, hu, huz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℝ) := by
    by_cases h : z = 0
    · exact ⟨1, norm_one, by simp [h]⟩
    · exact ⟨(‖z‖ : ℂ) / z, by simp [norm_ne_zero_iff.mpr h], div_mul_cancel₀ _ h⟩
  let f (t : ℂ) := (1 - u * t)⁻¹
  have hnorm (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : ‖u * t‖ < 1 := by
    simpa [norm_mul, hu] using mem_ball_zero_iff.mp ht
  have hden (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : 1 - u * t ≠ 0 := by
    intro he
    have h := hnorm t ht
    rw [← sub_eq_zero.mp he, norm_one] at h
    exact h.false
  refine ⟨f, fun n => u ^ n, ?_, fun n => by simp [norm_pow, hu], ?_, ?_⟩
  · intro t ht
    exact ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (hden t ht))
  · intro t ht
    simpa [f, mul_pow] using hasSum_geometric_of_norm_lt_one (hnorm t ht)
  · change ‖(1 - u * z)⁻¹‖ = _
    rw [huz, norm_inv, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le), one_div]

end Complex
