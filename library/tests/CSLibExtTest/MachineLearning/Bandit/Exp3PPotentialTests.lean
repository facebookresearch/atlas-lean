/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.Exp3PPotential

/-!
# Tests for the potential argument for Exp3.P

* With two arms, horizon $8$ and $\alpha = 1$, the initial score of every arm is
  $\sqrt{16} / 3 = 4/3$.
* With two arms, horizon $8$, $\alpha = 1$ and $\gamma = 3/10$, the return on every arm sequence is
  at least $\max_j \hat U_j / 2 - 20 \ln 2 - 8 - 2/3$.

The second example assumes rewards in $[0, 1]$.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Exp3PPotential

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- The initial score with two arms, horizon $8$ and $\alpha = 1$ is $4/3$. -/
example (γ : Set.Ioc (0 : ℝ) 1) (h : Fin 0 → Fin 2 × ℝ) (j : Fin 2) :
    exp3PScore (8 : ℕ+) ⟨1, one_pos⟩ γ 0 h j = 4 / 3 := by
  rw [exp3PScore_zero_eq]
  have : Real.sqrt (((2 : ℕ) : ℝ) * ((8 : ℕ+) : ℕ)) = 4 := by
    rw [show ((2 : ℕ) : ℝ) * ((8 : ℕ+) : ℕ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]
  norm_num

/-- The return bound with two arms, horizon $8$, $\alpha = 1$ and $\gamma = 3/10$. -/
example (x : Fin ((8 : ℕ+) : ℕ) → Fin 2 → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin ((8 : ℕ+) : ℕ) → Fin 2) :
    univ.sup' univ_nonempty
          (exp3PScore (8 : ℕ+) ⟨1, one_pos⟩ ⟨3 / 10, by norm_num, by norm_num⟩ ((8 : ℕ+) : ℕ)
            (history x a)) *
        3 / 2 - 20 * Real.log 2 - 8 - 2 / 3 ≤ ∑ t, x t (a t) := by
  have hR : Real.sqrt (((2 : ℕ) : ℝ) * ((8 : ℕ+) : ℕ)) = 4 := by
    rw [show ((2 : ℕ) : ℝ) * ((8 : ℕ+) : ℕ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h := exp3P_return_ge (8 : ℕ+) ⟨1, one_pos⟩ ⟨3 / 10, by norm_num, by norm_num⟩
    (by rw [hR]; norm_num) x hx a
  rw [hR] at h
  norm_num at h ⊢
  linarith

end CSLibExtTest.MachineLearning.Bandit.Exp3PPotential
