/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LinearBandit.LogDetEffectiveDimension
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the log-determinant bound by the effective dimension

* One direction, $\lambda_1 = 1$, and the action $x_0 = (1)$ once: $\det V_1 = 2$, and the bound
  reads $\log 2 \le 2 \log 2$, as the effective dimension is $1$.
* Two directions with $\lambda = (1, 4)$ and the actions $e_1$ then $e_2$: the bound
  $\log(\det V_2 / \det \Lambda) \le 2d \log 3$ holds with $d$ the effective dimension, which is
  $1$, since $4 > 2 / \log 3$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.LinearBandit.LogDetEffectiveDimensionTests

open Cslib.MachineLearning.LinearBandit

/-- One direction: $\log(\det V_1 / \det \Lambda) = \log 2 \le 2 \log 2$. -/
example : Real.log ((ellipticalGram (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)))
    (fun _ _ ↦ 1) 1).det / (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))).det) ≤
    2 * effectiveDimension (fun _ : Fin 1 ↦ (1 : ℝ)) 1 * Real.log (1 + 1 / 1) := by
  have h := log_det_ellipticalGram_le (lam := fun _ : Fin 1 ↦ (1 : ℝ)) one_pos
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ 1) 1 (fun t _ ↦ by simp [dotProduct])
  simpa using h

-- The actions $e_1$ in round $0$ and $e_2$ afterwards.
private noncomputable def actions (t : ℕ) : Fin 2 → ℝ := if t = 0 then ![1, 0] else ![0, 1]

/-- Two directions with $\lambda = (1, 4)$ and the actions $e_1$, $e_2$. -/
example : Real.log ((ellipticalGram (Matrix.diagonal ![(1 : ℝ), 4]) actions 2).det /
    (Matrix.diagonal ![(1 : ℝ), 4]).det) ≤
    2 * effectiveDimension ![(1 : ℝ), 4] 2 * Real.log (1 + 2 / 1) := by
  have h := log_det_ellipticalGram_le (lam := ![(1 : ℝ), 4]) (by norm_num)
    (fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp_all) actions 2 (fun t ht ↦ by
      interval_cases t <;> simp [actions, dotProduct, Fin.sum_univ_two])
  simpa using h

/-- With $\lambda = (1, 4)$ and $T = 2$ the effective dimension is $1$: $4 > 2 / \log 3$. -/
example : effectiveDimension ![(1 : ℝ), 4] 2 = 1 := by
  obtain ⟨j, hj, hineq⟩ := exists_effectiveDimension_eq (lam := ![(1 : ℝ), 4]) (by norm_num) 2
  rw [← hj]
  fin_cases j
  · rfl
  · exfalso
    have hlog : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    norm_num at hineq
    rw [le_div_iff₀ (by linarith)] at hineq
    linarith

end CSLibExtTest.MachineLearning.LinearBandit.LogDetEffectiveDimensionTests
