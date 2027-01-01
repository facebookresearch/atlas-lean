/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.C1CauchyCompleteness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter Set Topology

-- A sequence that is constant is trivially Cauchy; its limit is the common function.
example : ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc 0 1) ∧
    TendstoUniformlyOn (fun (_ : ℕ) (x : ℝ) ↦ x ^ 2) F atTop (Icc 0 1) := by
  obtain ⟨F, hF, hu, -⟩ := Real.exists_contDiffOn_tendstoUniformlyOn_of_cauchy
    (f := fun _ x ↦ x ^ 2) (fun _ ↦ (contDiff_id.pow 2).contDiffOn)
    (fun ε hε ↦ ⟨0, fun n _ k _ ↦ by simp [hε]⟩)
  exact ⟨F, hF, hu⟩

-- Shrinking multiples `x ^ 2 / (n + 1)` of a parabola: values and slopes are uniformly Cauchy,
-- so the limit is a continuously differentiable function (here the zero function).
example : ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc 0 1) ∧
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ x ^ 2 / ((n : ℝ) + 1)) F atTop (Icc 0 1) := by
  have hderiv : ∀ (n : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun x : ℝ ↦ x ^ 2 / ((n : ℝ) + 1)) (Icc 0 1) x = 2 * x / ((n : ℝ) + 1) := by
    intro n x hx
    have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 / ((n : ℝ) + 1)) (2 * x / ((n : ℝ) + 1)) x := by
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact h2.div_const ((n : ℝ) + 1)
    exact h.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx)
  have hc : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ k ≥ M, ∀ x ∈ Icc (0 : ℝ) 1,
      |x ^ 2 / ((n : ℝ) + 1) - x ^ 2 / ((k : ℝ) + 1)| < ε ∧
      |derivWithin (fun x : ℝ ↦ x ^ 2 / ((n : ℝ) + 1)) (Icc 0 1) x -
        derivWithin (fun x : ℝ ↦ x ^ 2 / ((k : ℝ) + 1)) (Icc 0 1) x| < ε := by
    intro ε hε
    -- both differences are bounded by `2 / (M + 1)`
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨M, fun n hn k hk x hx ↦ ?_⟩
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have hpn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hpk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rw [hderiv n x hx, hderiv k x hx]
    constructor
    · rw [div_eq_mul_one_div (x ^ 2), div_eq_mul_one_div (x ^ 2), ← mul_sub, abs_mul,
        abs_of_nonneg (sq_nonneg x)]
      have : |1 / ((n : ℝ) + 1) - 1 / ((k : ℝ) + 1)| < ε := by
        rw [abs_lt]; constructor <;> linarith
      nlinarith [abs_nonneg (1 / ((n : ℝ) + 1) - 1 / ((k : ℝ) + 1))]
    · rw [div_eq_mul_one_div (2 * x), div_eq_mul_one_div (2 * x), ← mul_sub, abs_mul,
        abs_of_nonneg (by linarith [hx.1])]
      have : |1 / ((n : ℝ) + 1) - 1 / ((k : ℝ) + 1)| < ε / 2 := by
        rw [abs_lt]; constructor <;> linarith
      nlinarith [abs_nonneg (1 / ((n : ℝ) + 1) - 1 / ((k : ℝ) + 1)), hx.2]
  obtain ⟨F, hF, hu, -⟩ := Real.exists_contDiffOn_tendstoUniformlyOn_of_cauchy
    (f := fun n x ↦ x ^ 2 / ((n : ℝ) + 1)) (fun _ ↦ (contDiff_id.pow 2).contDiffOn.div_const _)
    (fun ε hε ↦ (hc ε hε).imp fun _ hM n hn k hk ↦
      ⟨(hM n hn k hk 0 (left_mem_Icc.2 zero_le_one)).1, fun x hx ↦ (hM n hn k hk x hx).2⟩)
  exact ⟨F, hF, hu⟩
