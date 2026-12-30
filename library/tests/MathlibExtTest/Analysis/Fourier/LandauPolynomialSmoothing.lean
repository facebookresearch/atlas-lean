/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.LandauPolynomialSmoothing

namespace LandauPolynomialSmoothingTest

open Filter Set Polynomial MathlibExt.Analysis.Fourier

/-- For example, $I_1=\int_{-1}^1(1-t^2)\,dt=4/3$, as the closed form
$2^3(1!)^2/3!$ gives. -/
example : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ 1 = 4 / 3 := by
  have h := (landau_polynomial_smoothing (fun _ => 0) continuousOn_const rfl rfl).1 1
  rw [h]
  norm_num [Nat.factorial]

/-- For $n=0$, which the page excludes, the closed form gives $I_0=2$. -/
example : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ 0 = 2 := by
  have h := (landau_polynomial_smoothing (fun _ => 0) continuousOn_const rfl rfl).1 0
  rw [h]
  norm_num

/-- For example, for $f(y)=1/4-y^2$, which vanishes at $\pm1/2$, the smoothed functions $P_n$ are
polynomials and converge to $f$ uniformly on $[-1/2,1/2]$. -/
example : (∀ n : ℕ, 1 ≤ n → ∃ p : ℂ[X], ∀ x : ℝ,
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
          ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • (((1 / 4 - y ^ 2 : ℝ)) : ℂ) =
        p.eval (x : ℂ)) ∧
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) => (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • (((1 / 4 - y ^ 2 : ℝ)) : ℂ))
      (fun y : ℝ => (((1 / 4 - y ^ 2 : ℝ)) : ℂ)) atTop (Icc (-1 / 2) (1 / 2)) := by
  have h := landau_polynomial_smoothing_of_one_le (fun y : ℝ => (((1 / 4 - y ^ 2 : ℝ)) : ℂ))
    (by fun_prop) (by norm_num) (by norm_num)
  exact ⟨h.2.1, h.2.2⟩

/-- The values of $f$ off $[-1/2,1/2]$ do not matter: two functions that agree on the
interval give the same smoothed functions $P_n$. -/
example (f g : ℝ → ℂ) (hfg : EqOn f g (Icc (-1 / 2) (1 / 2))) (n : ℕ) (x : ℝ) :
    (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • f y =
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n)⁻¹ •
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 - (x - y) ^ 2) ^ n • g y := by
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by norm_num)] at hy
  simp only [hfg hy]

end LandauPolynomialSmoothingTest
