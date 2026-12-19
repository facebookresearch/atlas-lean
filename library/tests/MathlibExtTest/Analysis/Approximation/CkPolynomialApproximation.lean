/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.CkPolynomialApproximation

open Set Filter Topology Polynomial

-- At order two both the value and first derivative match at the left endpoint, while
-- the second-derivative estimate still holds at the opposite endpoint.
example {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∃ p : ℂ[X], p.eval 0 = f 0 ∧ p.derivative.eval 0 = derivWithin f (Icc 0 1) 0 ∧
      ‖p.derivative.derivative.eval 1 - iteratedDerivWithin 2 f (Icc 0 1) 1‖ ≤ 1/100 := by
  obtain ⟨p, he, ha⟩ := exists_polynomial_approx_derivatives_anchored 2 zero_lt_one hf
    (ε := 1/100) (by norm_num)
  refine ⟨p, ?_, ?_, ?_⟩
  · simpa using ha 0 (by decide)
  · simpa [iteratedDerivWithin_one] using ha 1 (by decide)
  · simpa using he 2 le_rfl 1 (by simp)

-- The zero-order boundary requires only continuity; in particular, a corner is allowed.
example : ∃ p : ℕ → ℂ[X], Tendsto (fun n => ⨆ x : Icc (-1 : ℝ) 1,
    ‖(p n).eval (x.1 : ℂ) - Complex.ofReal |x.1|‖) atTop (𝓝 0) := by
  have hc : ContDiffOn ℝ 0 (fun x : ℝ => Complex.ofReal |x|) (Icc (-1) 1) :=
    contDiffOn_zero.mpr (by fun_prop)
  obtain ⟨p, hp⟩ := exists_polynomial_tendsto_Ck_norm 0 (by norm_num : (-1 : ℝ) < 1) hc
  exact ⟨p, by simpa using hp⟩

-- A genuinely complex target: the two sup norms refer to one sequence of polynomials.
example : ∃ p : ℕ → ℂ[X], Tendsto (fun n =>
    (⨆ x : Icc (0 : ℝ) 1, ‖(p n).eval (x.1 : ℂ) - Complex.I‖) +
    ⨆ x : Icc (0 : ℝ) 1, ‖(p n).derivative.eval (x.1 : ℂ)‖) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := exists_polynomial_tendsto_C1_norm zero_lt_one
    (f := fun _ => Complex.I) contDiffOn_const
  exact ⟨p, by simpa using hp⟩
