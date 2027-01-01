/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp3NonincreasingRates

/-!
# Tests for Exp3 with non-increasing learning rates

* Constant rates: Exp3 with the rates $\eta(t) = 1/2$ is Exp3 with the rate $1/2$.
* The bound on a table of two arms over three rounds, with the rates $1/(t + 1)$:
  $R_3 \le \frac{2}{2}(1 + 1/2 + 1/3) + 3 \ln 2 = 11/6 + 3 \ln 2$.
* The rates $\sqrt{\ln k / ((t + 1) k)}$ on the same table: $R_3 \le 2 \sqrt{6 \ln 2}$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Exp3NonincreasingRatesTests

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- Constant rates give Exp3 with that rate. -/
example : exp3Rates (k := 2) (fun _ ↦ (1 / 2 : ℝ)) = exp3Hedge (1 / 2) := exp3Rates_const _

-- A table of two arms over three rounds: arm $0$ pays $1$, arm $1$ pays $0$.
private noncomputable def table : Fin 3 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0

-- The rewards of the table lie in $[0, 1]$.
private theorem table_mem (t : Fin 3) (a : Fin 2) : table t a ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [table]
  split_ifs <;> norm_num

/-- With the rates $1/(t + 1)$, the regret on the table is at most $11/6 + 3 \ln 2$. -/
example : regret (exp3Rates fun t ↦ 1 / ((t : ℝ) + 1)) table ≤ 11 / 6 + 3 * Real.log 2 := by
  have h := regret_exp3Rates_le (η := fun t ↦ 1 / ((t : ℝ) + 1)) (fun t ↦ by positivity)
    (fun a b hab ↦ by
      have : (a : ℝ) + 1 ≤ b + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      exact one_div_le_one_div_of_le (by positivity) this) table table_mem
  refine h.trans (le_of_eq ?_)
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- With the rates $\sqrt{\ln 2 / (2(t + 1))}$, the regret on the table is at most
$2 \sqrt{6 \ln 2}$. -/
example : regret (exp3Rates fun t ↦ √(Real.log (2 : ℕ) / ((t + 1) * (2 : ℕ)))) table ≤
    2 * √(3 * 2 * Real.log 2) := by
  have h := regret_exp3Rates_sqrt_le (k := 2) le_rfl table table_mem
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.Bandit.Exp3NonincreasingRatesTests
