/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ZLoss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the z-loss

* For a vocabulary of $V \ge 1$ tokens and logits with $\log Z = 0$, every logit is at most $0$ and
  some logit is at least $-\log V$; for $256000$ tokens, $-\log 256000 > -13$.
* For $\alpha = 10^{-4}$, three tokens, the logits $(1, 2, 3)$ and the token $3$, the shift that
  minimizes the cross-entropy plus the z-loss brings $\log Z$ to $0$ and keeps the softmax.

The first example assumes $V \ge 1$ and logits with $\log Z = 0$; the others have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.ZLoss

open Real Finset Cslib.MachineLearning.ZLoss

/-- For a vocabulary of $V \ge 1$ tokens and logits with $\log Z = 0$, every logit is at most $0$
and some logit is at least $-\log V$. -/
example {V : ℕ} (hV : 1 ≤ V) {z : Fin V → ℝ} (hz : logSumExp z = 0) :
    (∀ k, z k ≤ 0) ∧ ∃ k, -log V ≤ z k := by
  have : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
  have hsum : ∑ k, exp (z k) = 1 := by
    have h := hz
    rw [logSumExp] at h
    have hpos := sum_exp_pos z
    rw [← exp_log hpos, h, exp_zero]
  refine ⟨fun k => ?_, ?_⟩
  · -- one term of a sum of positive terms with total `1`
    have hle : exp (z k) ≤ ∑ j, exp (z j) :=
      single_le_sum (fun j _ => (exp_pos (z j)).le) (mem_univ k)
    rw [hsum] at hle
    exact exp_le_one_iff.1 hle
  · -- the largest term is at least the mean `1 / V`
    obtain ⟨k, -, hk⟩ := exists_max_image univ (fun j => z j) univ_nonempty
    refine ⟨k, ?_⟩
    have hle : ∑ j, exp (z j) ≤ ∑ _j : Fin V, exp (z k) :=
      sum_le_sum fun j _ => exp_le_exp.2 (hk j (mem_univ j))
    rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
    have h1 : log 1 ≤ log (V * exp (z k)) := log_le_log one_pos hle
    rw [log_one, log_mul hV0.ne' (exp_pos _).ne', log_exp] at h1
    linarith

/-- For $256000$ tokens, $-\log 256000 > -13$. -/
example : -13 < -log (256000 : ℝ) := by
  have h : log (256000 : ℝ) < 13 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
    have h13 : (2.7 : ℝ) ^ 13 < exp 1 ^ 13 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← exp_nat_mul] at h13
    norm_num at h13
    linarith
  linarith

/-- For $\alpha = 10^{-4}$, the logits $(1, 2, 3)$ and the token $3$, the shift that minimizes the
cross-entropy plus the z-loss brings $\log Z$ to $0$ and keeps the softmax. -/
example :
    logSumExp (fun i : Fin 3 => ![1, 2, 3] i + -logSumExp ![(1 : ℝ), 2, 3]) = 0 ∧
      softmax (fun i : Fin 3 => ![1, 2, 3] i + -logSumExp ![(1 : ℝ), 2, 3]) =
        softmax ![(1 : ℝ), 2, 3] := by
  obtain ⟨hmin, hall⟩ := zLoss_shift ![(1 : ℝ), 2, 3] 2 (α := 1 / 10000) (by norm_num)
  exact hall _ fun c' => (hmin c').1

end CSLibExtTest.MachineLearning.ZLoss
