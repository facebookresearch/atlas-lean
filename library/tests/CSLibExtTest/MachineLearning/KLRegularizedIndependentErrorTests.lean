/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.KLRegularizedIndependentError
import Mathlib.Tactic

/-!
# Tests for KL-regularized optimization of a reward with an independent error

* With an error independent of the true reward under the reference, at penalty $1$, the mean true
  reward is the same under the optimal policies for the proxy and for the true reward.
* A constant error $2$ leaves the mean of the square of the true reward unchanged for every real
  $\beta$.
* In the dependent example, the mean true reward under the optimal policy for the proxy is $20/67$
  at the penalty $1/\log 2$ and $32/859$ at $1/\log 16$, against $1/3$ and $4/5$ under the optimal
  policy for the true reward.

The first example assumes that the error is independent of the true reward under the reference;
every other hypothesis is proved.
-/

namespace CSLibExtTest.KLRegularizedIndependentError

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.KLRegularizedReward

-- The reference law with probabilities $1/5$, $1/50$ and $39/50$ on three responses.
private noncomputable def ref3 : Unit → PMF (Fin 3) := fun _ =>
  PMF.ofFintype (fun i => ENNReal.ofReal (![1 / 5, 1 / 50, 39 / 50] i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by fin_cases i <;> norm_num]
    norm_num [Fin.sum_univ_three])

private lemma ref3_toReal (y : Fin 3) :
    (ref3 () y).toReal = ![1 / 5, 1 / 50, 39 / 50] y := by
  simp only [ref3, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal]
  fin_cases y <;> norm_num

/-- With penalty $1$ and an error independent of the true reward under the reference, the mean true
reward under the optimal policy for the proxy is its mean under the optimal policy for the true
reward. -/
example {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r e : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hind : IndepFun (fun y => r (x, y)) (fun y => e (x, y)) (πref x).toMeasure) :
    ∑ y, (optimalPolicy (r + e) πref 1 x y).toReal * r (x, y) =
      ∑ y, (optimalPolicy r πref 1 x y).toReal * r (x, y) :=
  (sum_optimalPolicy_add_of_indepFun r e πref x hind 1).2 id

/-- A constant error $2$ is independent of the true reward, and it does not change the mean of the
square of the true reward under the tilt of the reference by $\exp((r + 2)/\beta)$, for any real
$\beta$. -/
example {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) (β : ℝ) :
    ∑ y, (optimalPolicy (r + fun _ => 2) πref β x y).toReal * (r (x, y)) ^ 2 =
      ∑ y, (optimalPolicy r πref β x y).toReal * (r (x, y)) ^ 2 :=
  (sum_optimalPolicy_add_of_indepFun r (fun _ => 2) πref x
    (indepFun_const_right _ 2) β).2 fun t => t ^ 2

/-- In the dependent example, at the penalty $1/\log 2$, the mean true reward is $20/67$ under the
optimal policy for the proxy and $1/3$ under the optimal policy for the true reward. -/
example : ∑ y, (optimalPolicy ((fun z : Unit × Fin 3 => ![1, 0, 0] z.2) +
      fun z => ![0, 3, 0] z.2) ref3 (1 / Real.log 2) () y).toReal * ![1, 0, 0] y = 20 / 67 ∧
    ∑ y, (optimalPolicy (fun z : Unit × Fin 3 => ![1, 0, 0] z.2) ref3 (1 / Real.log 2) ()
      y).toReal * ![1, 0, 0] y = 1 / 3 := by
  have h := dependent_error_example ref3 ref3_toReal (fun z : Unit × Fin 3 => ![1, 0, 0] z.2)
    (fun z => ![0, 3, 0] z.2) (fun _ => rfl) (fun _ => rfl)
  rw [h.2.1, h.2.2.1, one_div_one_div, Real.exp_log (by norm_num)]
  norm_num

/-- In the dependent example, at the penalty $1/\log 16$, the mean true reward is $32/859$ under the
optimal policy for the proxy and $4/5$ under the optimal policy for the true reward. -/
example : ∑ y, (optimalPolicy ((fun z : Unit × Fin 3 => ![1, 0, 0] z.2) +
      fun z => ![0, 3, 0] z.2) ref3 (1 / Real.log 16) () y).toReal * ![1, 0, 0] y = 32 / 859 ∧
    ∑ y, (optimalPolicy (fun z : Unit × Fin 3 => ![1, 0, 0] z.2) ref3 (1 / Real.log 16) ()
      y).toReal * ![1, 0, 0] y = 4 / 5 := by
  have h := dependent_error_example ref3 ref3_toReal (fun z : Unit × Fin 3 => ![1, 0, 0] z.2)
    (fun z => ![0, 3, 0] z.2) (fun _ => rfl) (fun _ => rfl)
  rw [h.2.1, h.2.2.1, one_div_one_div, Real.exp_log (by norm_num)]
  norm_num

end CSLibExtTest.KLRegularizedIndependentError
