/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MarginBradleyTerry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the Bradley–Terry loss with a margin

* Without a margin, the minimizing gap fits the preference: $\sigma(\Delta^*) = q$.
* With the margin $m = 3$, a preference of $60\%$ is fitted as more than $90\%$.

The first example assumes $0 < q < 1$ and a minimizing gap; the second assumes a minimizing gap.
-/

namespace CSLibExtTest.MachineLearning.MarginBradleyTerry

open Real Cslib.MachineLearning.MarginBradleyTerry

/-- Without a margin, the minimizing gap fits the preference. -/
example {q Δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hΔ : ∀ Δ', marginLoss q 0 Δ ≤ marginLoss q 0 Δ') : sigmoid Δ = q :=
  ((sigmoid_of_isMin_marginLoss hq0 hq1 le_rfl hΔ).2.2).2 (Or.inl rfl)

/-- With the margin $m = 3$, a preference of $60\%$ is fitted as more than $90\%$. -/
example {Δ : ℝ} (hΔ : ∀ Δ', marginLoss (6 / 10) 3 Δ ≤ marginLoss (6 / 10) 3 Δ') :
    9 / 10 < sigmoid Δ := by
  have h := (lt_of_isMin_marginLoss (q := 6 / 10) (by norm_num) (by norm_num)).1 3 Δ hΔ
  have hlog : (3 : ℝ) + log ((2 * (6 / 10) - 1) / (1 - 6 / 10)) = 3 - log 2 := by
    rw [show (2 * (6 / 10) - 1) / (1 - 6 / 10 : ℝ) = 2⁻¹ by norm_num, log_inv]; ring
  rw [hlog] at h
  have he : (18 : ℝ) < exp 3 := by
    have h1 : (27 / 10 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    have h3 : (27 / 10 : ℝ) ^ 3 < exp 1 ^ 3 := by gcongr
    rw [← exp_nat_mul] at h3
    norm_num at h3
    linarith
  have hmono := sigmoid_strictMono h
  refine lt_trans ?_ hmono
  rw [sigmoid_def, neg_sub, exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [lt_inv_comm₀ (by norm_num) (by positivity)]
  have : 2 / exp 3 < 1 / 9 := by
    rw [div_lt_div_iff₀ (exp_pos 3) (by norm_num)]; linarith
  norm_num
  linarith

end CSLibExtTest.MachineLearning.MarginBradleyTerry
