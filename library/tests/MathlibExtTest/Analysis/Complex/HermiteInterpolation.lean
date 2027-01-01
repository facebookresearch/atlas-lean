/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HermiteInterpolation

open Complex Finset Polynomial
open scoped Real Nat

-- Hermite's formula with `ε` specialised to `1/12` and `f` entire; `S` and `T` are not
-- restricted.
example {S T : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ}
    (hz : ‖z‖ < S) (hzj : ∀ j ∈ Ioo (-(S : ℤ)) S, 1 / 2 - 1 / 12 < ‖z - j‖) :
    f z / aeval z (∏ j ∈ Ioo (-(S : ℤ)) S, (X - C j)) ^ T =
      (2 * π * I)⁻¹ *
          (∮ ζ in C(0, S), f ζ / aeval ζ (∏ j ∈ Ioo (-(S : ℤ)) S, (X - C j)) ^ T / (ζ - z)) -
        (2 * π * I)⁻¹ * ∑ j ∈ Ioo (-(S : ℤ)) S, ∑ l ∈ range T, iteratedDeriv l f j / l ! *
          ∮ ζ in C(j, 1 / 2 - 1 / 12),
            (ζ - j) ^ l / aeval ζ (∏ j ∈ Ioo (-(S : ℤ)) S, (X - C j)) ^ T / (ζ - z) :=
  hermite_interpolation_formula_circles (by norm_num) (by norm_num) rfl
    (fun ζ _ => hf.analyticAt ζ) hz hzj

-- A single pole of order one (`S = 1`, `T = 1`), at `z = 1/2`.
example {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    f (1 / 2) / aeval (1 / 2 : ℂ) (∏ j ∈ Ioo (-((1 : ℕ) : ℤ)) (1 : ℕ), (X - C j)) ^ 1 =
      (2 * π * I)⁻¹ * (∮ ζ in C(0, ((1 : ℕ) : ℝ)),
          f ζ / aeval ζ (∏ j ∈ Ioo (-((1 : ℕ) : ℤ)) (1 : ℕ), (X - C j)) ^ 1 / (ζ - 1 / 2)) -
        (2 * π * I)⁻¹ * ∑ j ∈ Ioo (-((1 : ℕ) : ℤ)) (1 : ℕ), ∑ l ∈ range 1,
          iteratedDeriv l f j / l ! * ∮ ζ in C(j, 1 / 2 - 1 / 4),
            (ζ - j) ^ l / aeval ζ (∏ j ∈ Ioo (-((1 : ℕ) : ℤ)) (1 : ℕ), (X - C j)) ^ 1 /
              (ζ - 1 / 2) := by
  refine hermite_interpolation_formula_circles (by norm_num) (by norm_num) rfl
    (fun ζ _ => hf.analyticAt ζ) (by norm_num) fun j hj => ?_
  have hj0 : j = 0 := by simp only [mem_Ioo] at hj; omega
  subst hj0
  norm_num
