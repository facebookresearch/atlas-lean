/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ValuePolicyLoss

/-!
# Tests for the squared loss in a policy and a value

* One prompt, two responses, `π_ref = μ = (1/2, 1/2)`, `τ = 1`, `r = (0, log 3)`: the soft value is
  `log 2` and the optimal policy is `(1/4, 3/4)`, where the loss vanishes.
* The support condition of `valuePolicyLoss_eq_zero_iff` is needed: with `π_ref = μ = (1, 0)` and
  `r = 0`, the policy `(1/2, 1/2)` with the value `log 2` also has loss `0`.
* `π_ref = π = (1/2, 1/2)`, `μ = (1/100, 99/100)`, `τ = 1`, `V = 0`, `r = (1, 1/99)`: `π` minimizes
  the loss for this value, `D = 1/50`, and `valuePolicyLoss_policy_error` applies.
-/

open Finset Cslib.MachineLearning.ValuePolicyLoss

namespace CSLibExtTest.MachineLearning.ValuePolicyLoss

/-- The optimal policy and the soft value for `r = (0, log 3)` make the loss vanish. -/
example : ∑ _x : Unit, (1 : ℝ) * (∑ y : Fin 2, ![1 / 2, 1 / 2] y *
    (![0, Real.log 3] y - Real.log 2 - 1 * Real.log (![1 / 4, 3 / 4] y / ![1 / 2, 1 / 2] y)) ^ 2 /
      2) = 0 := by
  have h2 : Real.log 2 = 1 * Real.log (∑ y : Fin 2, ![1 / 2, 1 / 2] y *
      Real.exp (![0, Real.log 3] y / 1)) := by
    rw [Fin.sum_univ_two]
    norm_num [Real.exp_log]
  have hπs : ∀ y : Fin 2, ![1 / 4, 3 / 4] y =
      ![1 / 2, 1 / 2] y * Real.exp ((![0, Real.log 3] y - Real.log 2) / 1) := by
    intro y
    fin_cases y
    · norm_num [Real.exp_neg, Real.exp_log]
    · norm_num [Real.exp_sub, Real.exp_log]
  have h := valuePolicyLoss_eq_zero_iff (X := Unit) (ρ := fun _ => 1) (fun _ => zero_le_one)
    one_ne_zero (πref := fun _ => ![1 / 2, 1 / 2]) (μ := fun _ => ![1 / 2, 1 / 2])
    (r := fun _ => ![0, Real.log 3]) (π := fun _ => ![1 / 4, 3 / 4])
    (fun _ y => by fin_cases y <;> norm_num) (fun _ y => by fin_cases y <;> norm_num)
    (fun _ y => Iff.rfl) (fun _ y _ => by fin_cases y <;> norm_num)
    (fun _ y h => by fin_cases y <;> norm_num at h) (fun _ => by rw [Fin.sum_univ_two]; norm_num)
    (fun _ => Real.log 2) (Vs := fun _ => Real.log 2) (fun _ => h2)
    (πs := fun _ => ![1 / 4, 3 / 4]) (fun _ => hπs)
  exact h.2.2 fun _ _ => ⟨rfl, fun _ => rfl⟩

/-- Without the support condition the minimum is not unique: the policy `(1/2, 1/2)` puts mass
outside the support of `π_ref = (1, 0)`, differs from the optimal policy `(1, 0)`, and has loss
`0` with the value `log 2`. -/
example : (1 / 2 : ℝ) * (∑ y : Fin 2, ![1, 0] y *
    (0 - Real.log 2 - 1 * Real.log (![1 / 2, 1 / 2] y / ![1, 0] y)) ^ 2) = 0 ∧
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 ≠ ![1, 0] 1 := by
  refine ⟨?_, by norm_num⟩
  have h : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [Fin.sum_univ_two]
  norm_num [h]

/-- The policy `(1/2, 1/2)` minimizes the loss for the value `0` when `μ = (1/100, 99/100)` and
`r = (1, 1/99)`. -/
theorem minimizes (q : Fin 2 → ℝ) (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) :
    ∑ y : Fin 2, ![1 / 100, 99 / 100] y * (![1, 1 / 99] y - 0 -
        1 * Real.log (![1 / 2, 1 / 2] y / ![1 / 2, 1 / 2] y)) ^ 2 / 2 ≤
      ∑ y : Fin 2, ![1 / 100, 99 / 100] y * (![1, 1 / 99] y - 0 -
        1 * Real.log (q y / ![1 / 2, 1 / 2] y)) ^ 2 / 2 := by
  rw [Fin.sum_univ_two] at hq1
  have h0 := Real.log_le_sub_one_of_pos (div_pos (hq 0) (by norm_num : (0 : ℝ) < 1 / 2))
  have h1 := Real.log_le_sub_one_of_pos (div_pos (hq 1) (by norm_num : (0 : ℝ) < 1 / 2))
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one] at h0 h1 ⊢
  nlinarith [sq_nonneg (Real.log (q 0 / (1 / 2))), sq_nonneg (Real.log (q 1 / (1 / 2)))]

/-- For that minimizer, `D = 1/50`, the first-order equation holds and the bounds apply. -/
example : (1 / 50 : ℝ) = ∑ y : Fin 2, ![1 / 100, 99 / 100] y *
      (![1, 1 / 99] y - 1 * Real.log (![1 / 2, 1 / 2] y / ![1 / 2, 1 / 2] y)) - 0 ∧
    ∀ y : Fin 2, ![1, 1 / 99] y - 0 - 1 * Real.log (![1 / 2, 1 / 2] y / ![1 / 2, 1 / 2] y) =
      ![1 / 2, 1 / 2] y / ![1 / 100, 99 / 100] y * (1 / 50) := by
  have hD : (1 / 50 : ℝ) = ∑ y : Fin 2, ![1 / 100, 99 / 100] y *
      (![1, 1 / 99] y - 1 * Real.log (![1 / 2, 1 / 2] y / ![1 / 2, 1 / 2] y)) - 0 := by
    rw [Fin.sum_univ_two]
    norm_num
  have h := valuePolicyLoss_policy_error (τ := 1) one_ne_zero (πref := ![1 / 2, 1 / 2])
    (μ := ![1 / 100, 99 / 100]) (r := ![1, 1 / 99]) (π := ![1 / 2, 1 / 2])
    (fun y => by fin_cases y <;> norm_num) (fun y => by fin_cases y <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (fun y => by fin_cases y <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (V := 0) minimizes hD rfl (πs := fun y =>
      ![1 / 2, 1 / 2] y * Real.exp ((![1, 1 / 99] y -
        1 * Real.log (∑ y, ![1 / 2, 1 / 2] y * Real.exp (![1, 1 / 99] y / 1))) / 1))
    (fun _ => rfl)
  exact ⟨hD, h.1⟩

end CSLibExtTest.MachineLearning.ValuePolicyLoss
