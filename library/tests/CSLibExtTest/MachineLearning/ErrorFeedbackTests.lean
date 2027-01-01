/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ErrorFeedback

/-!
# Tests for error feedback

* Keeping the first coordinate of $(3, 1, 1, 1)$ loses $3$ of its squared norm $12$, at most the
  share $3/4$.
* For the top-$1$ compressor on $4$ coordinates and gradients of norm at most $G$, the error is at
  most $(3 + 2\sqrt{3}) \, G$.

The second example assumes gradients of norm at most $G$.
-/

namespace CSLibExtTest.MachineLearning.ErrorFeedback

open Cslib.MachineLearning.ErrorFeedback

/-- Keeping the first coordinate of $(3, 1, 1, 1)$ loses $3$ of its squared norm $12$, at most the
share $3/4$. -/
example :
    ‖WithLp.toLp 2 ![(3 : ℝ), 1, 1, 1] - keep {0} (WithLp.toLp 2 ![(3 : ℝ), 1, 1, 1])‖ ^ 2 ≤
      (1 - 1 / 4) * ‖WithLp.toLp 2 ![(3 : ℝ), 1, 1, 1]‖ ^ 2 := by
  have h := norm_sub_keep_sq (WithLp.toLp 2 ![(3 : ℝ), 1, 1, 1]) (S := {0}) (by
    intro i hi j hj
    rw [Finset.mem_singleton] at hi
    subst hi
    fin_cases j <;> simp_all)
  simpa using h

/-- For the top-$1$ compressor on $4$ coordinates and gradients of norm at most $G$, the error is at
most $(3 + 2\sqrt{3}) \, G$. -/
example {g : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {G : ℝ}
    (hG : ∀ t x, ‖g t x‖ ≤ G) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (t : ℕ) :
    ‖(efState (topK 1) g η x₀ t).2‖ ≤ (3 + 2 * √3) * G := by
  have h := norm_error_topK_le (k := 1) le_rfl (by simp) hG η x₀ t
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] at h
  have e : √(1 - 1 / 4 : ℝ) / (1 - √(1 - 1 / 4)) = 3 + 2 * √3 := by
    have h3 : √(1 - 1 / 4 : ℝ) = √3 / 2 := by
      rw [show (1 - 1 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hs : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hlt : √3 < (2 : ℝ) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [h3, div_eq_iff (by linarith)]
    nlinarith
  rwa [e] at h

end CSLibExtTest.MachineLearning.ErrorFeedback
