/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.DyadicCosineLimits
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.Real.Irrational

open Real Set Filter Finset MathlibExt.DyadicCosine
open scoped Topology

-- At π/3 the second term, not the first, reaches the negative fixed point.
example : Tendsto (fun n : ℕ ↦ cos (2 ^ n * (π / 3))) atTop (𝓝 (-1 / 2)) := by
  apply (tendsto_dyadicCosine_iff _ _).mpr
  refine ⟨Or.inr rfl, 1, ?_⟩
  rw [pow_one, cos_two_mul, cos_pi_div_three]; norm_num

-- In particular there is no angle whose dyadic cosine has limit zero.
example (x : ℝ) : ¬Tendsto (fun n : ℕ ↦ cos (2 ^ n * x)) atTop (𝓝 0) := by
  intro h
  rcases ((tendsto_dyadicCosine_iff x 0).mp h).1 with h | h <;> norm_num at h

-- This angle lies in the convergence set, including the factor three in the denominator.
example : ∃ L : ℝ, Tendsto (fun n : ℕ ↦ cos (2 ^ n * (π / 768))) atTop (𝓝 L) := by
  exact (exists_tendsto_dyadicCosine_iff _).mpr ⟨9, 1, by push_cast; ring⟩

-- An irrational fraction of a full turn never produces a convergent orbit of cosines.
example {α : ℝ} (ha : Irrational α) :
    ¬∃ L : ℝ, Tendsto (fun n : ℕ ↦ cos (2 ^ n * (α * (2 * π)))) atTop (𝓝 L) := by
  intro he
  obtain ⟨m, k, hk⟩ := (exists_tendsto_dyadicCosine_iff _).mp he
  have e : (α * (3 * 2 ^ m)) * (2 * π) = (k : ℝ) * (2 * π) := by convert hk using 1; ring
  have h := mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) e
  apply (irrational_iff_ne_rational α).mp ha k (3 * 2 ^ m) (by positivity)
  push_cast
  exact (eq_div_iff (by positivity)).mpr h

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.4(b), p. 152: the sine series
-- converges uniformly to a continuous function; its partial-sum derivatives diverge on a dense set.
example : let a (k : ℕ) (x : ℝ) := sin (2 ^ (k + 1) * x) / 2 ^ (k + 1)
    ∃ F : ℝ → ℝ, Continuous F ∧
      TendstoUniformly (fun n x ↦ ∑ k ∈ range n, a k x) F atTop ∧
      ∃ D : Set ℝ, Dense D ∧ ∀ x ∈ D, ¬∃ L : ℝ,
        Tendsto (fun n : ℕ ↦ deriv (fun y ↦ ∑ k ∈ range n, a k y) x) atTop (𝓝 L) := by
  dsimp only
  let a (k : ℕ) (x : ℝ) := sin (2 ^ (k + 1) * x) / 2 ^ (k + 1)
  have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  have hb (k : ℕ) (x : ℝ) : ‖a k x‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (k + 1)), one_div_pow]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
  refine ⟨fun x ↦ ∑' k, a k x, continuous_tsum (fun k ↦ by dsimp [a]; fun_prop) hs hb,
    tendstoUniformly_tsum_nat hs hb, univ, dense_univ, fun x _ ⟨L, h⟩ ↦ ?_⟩
  exact not_tendsto_deriv_dyadicSine_partials x L h
