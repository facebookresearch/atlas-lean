/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NashIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for the discrete Nash estimate

For the scalar resolvent of the identity, use absolute value as mass and the square of
the output as energy. Take the time horizon and the largest spatial scale both equal to one.
-/

example : ∃ K : ℝ, 0 < K ∧ ∀ v : ℝ, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
    ∀ n : ℕ, n * s ≤ 1 →
      (0 < n → |(fun x : ℝ => x / (1 + s))^[n] v| ≤ K * |v| * (n * s) ^ (-(3 / 4) : ℝ)) ∧
      s * ∑ j ∈ Finset.range n, |(fun x : ℝ => x / (1 + s))^[j + 1] v| ≤ 4 * K * |v| := by
  obtain ⟨K, hK, h⟩ := NashIteration.exists_iterate_bound (abs : ℝ → ℝ) abs_nonneg
    (fun _ => abs_eq_zero.mp) 1 one_pos one_pos
  refine ⟨K, hK, fun v => ?_⟩
  obtain ⟨s₀, hs₀, hv⟩ := h v
  refine ⟨s₀, hs₀, fun s hs hs' => ?_⟩
  specialize hv s hs hs' (fun x => x / (1 + s))
  simp only [Real.norm_eq_abs, one_mul, Real.one_rpow, mul_one] at hv
  apply hv
  intro w
  have hden : 0 < 1 + s := by positivity
  have heq : |w / (1 + s)| * (1 + s) = |w| := by
    rw [abs_div, abs_of_pos hden, div_mul_cancel₀ _ hden.ne']
  have hle : |w / (1 + s)| ≤ |w| := by
    nlinarith [mul_nonneg (abs_nonneg (w / (1 + s))) hs.le]
  refine ⟨hle, |w / (1 + s)| ^ 2, sq_nonneg _, ?_, fun δ hδ hδ' => ?_⟩
  · nlinarith only [congrArg (fun x => x * |w / (1 + s)|) heq,
      mul_le_mul_of_nonneg_right hle (abs_nonneg w)]
  · exact le_add_of_nonneg_of_le (by positivity)
      (le_div_self (sq_nonneg _) (by positivity) (pow_le_one₀ hδ.le hδ'))
