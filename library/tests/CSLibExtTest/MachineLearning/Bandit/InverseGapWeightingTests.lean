/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.InverseGapWeighting
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for inverse gap weighting

The examples take two actions with estimates $1$ and $0$ and $\gamma = 2$: the weights are $3/4$
and $1/4$. With one action, the law is the point mass and the bound is $0$ plus a nonnegative term.
No example assumes a hypothesis.
-/

namespace Cslib.MachineLearning.Bandit.InverseGapWeighting

/-- Two actions with estimates $1$ and $0$ and $\gamma = 2$: the other action gets $1/4$. -/
example : igw 2 ![1, 0] (0 : Fin 2) 1 = 1 / 4 := by
  simp [igw]
  norm_num

/-- Two actions with estimates $1$ and $0$ and $\gamma = 2$: the action fixed as best gets $3/4$. -/
example : igw 2 ![1, 0] (0 : Fin 2) 0 = 3 / 4 := by
  simp [igw, Fin.sum_univ_two]
  norm_num

/-- With one action, the regret is at most $0$ plus the squared error term. -/
example (f g : Fin 1 → ℝ) :
    ∑ a, igw 1 f 0 a * (g 0 - g a) ≤ 2 * (1 - 1) / 1 + 1 / 4 * ∑ a, igw 1 f 0 a * (f a - g a) ^ 2 :=
  by simpa using regret_le one_pos (best := 0) (fun a => by fin_cases a; rfl) g 0

end Cslib.MachineLearning.Bandit.InverseGapWeighting
