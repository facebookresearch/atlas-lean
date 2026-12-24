/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Lp.SequenceQuasinorm

/-!
# Tests for the sequence quasinorm below exponent one

At $p = 1/2$, writing $S(x) = \sum_n |x_n|^{1/2}$ and $Q(x) = S(x)^2$:

1. the relaxed triangle inequality reads $Q(x + y) \le 2\bigl(Q(x) + Q(y)\bigr)$ on
   $\ell^{1/2}(\mathbb N)$;
2. some sequences of $\ell^{1/2}(\mathbb N)$ satisfy $Q(x) + Q(y) < Q(x + y)$;
3. the metric $d(x, y) = S(x - y)$ is symmetric on $\ell^{1/2}(\mathbb N)$.
-/

open MathlibExt

namespace MathlibExtTest.Analysis.Normed.Lp.SequenceQuasinorm

-- 1. At `p = 1/2` the relaxed triangle inequality has the constant `2`.
example (x y : ℕ → ℂ) (hx : Memℓp x (ENNReal.ofReal (1 / 2)))
    (hy : Memℓp y (ENNReal.ofReal (1 / 2))) :
    (∑' n, ‖(x + y) n‖ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
      2 * ((∑' n, ‖x n‖ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) + (∑' n, ‖y n‖ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) := by
  have h := (seq_quasinorm_and_power_metric_of_lt_one (p := 1 / 2) (by norm_num)
    (by norm_num)).2.2.2.2.1 x hx y hy
  norm_num at h ⊢
  exact h

-- 2. At `p = 1/2` the triangle inequality for `Q` fails for some sequences of `ℓ^{1/2}`.
example : ∃ x : ℕ → ℂ, Memℓp x (ENNReal.ofReal (1 / 2)) ∧ ∃ y : ℕ → ℂ,
    Memℓp y (ENNReal.ofReal (1 / 2)) ∧
      (∑' n, ‖x n‖ ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2) : ℝ) +
          (∑' n, ‖y n‖ ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2) : ℝ) <
        (∑' n, ‖(x + y) n‖ ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2) : ℝ) := by
  have h := (seq_quasinorm_and_power_metric_of_lt_one (p := 1 / 2) (by norm_num)
    (by norm_num)).2.2.2.1
  push Not at h
  exact h

-- 3. At `p = 1/2` the metric `d(x, y) = S(x - y)` is symmetric on `ℓ^{1/2}`.
example (x y : ℕ → ℂ) (hx : Memℓp x (ENNReal.ofReal (1 / 2)))
    (hy : Memℓp y (ENNReal.ofReal (1 / 2))) :
    ∑' n, ‖(x - y) n‖ ^ (1 / 2 : ℝ) = ∑' n, ‖(y - x) n‖ ^ (1 / 2 : ℝ) :=
  ((seq_quasinorm_and_power_metric_of_lt_one (p := 1 / 2) (by norm_num)
    (by norm_num)).2.2.2.2.2.2.2.2.2.1 x hx y hy).2.2

end MathlibExtTest.Analysis.Normed.Lp.SequenceQuasinorm
