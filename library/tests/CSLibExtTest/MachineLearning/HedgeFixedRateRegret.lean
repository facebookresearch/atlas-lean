/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HedgeFixedRateRegret
import Mathlib.Tactic

/-! # Tests for the regrets of Hedge at a fixed rate

* With the rate $2 \log 3$: three pairs of alternating rounds give the regret $6/5$, two rounds with
  one perfect expert among three give $28/33$, and one pair of alternating rounds followed by two
  rounds $(0, 1)$ gives $1$.
* For every rate $\eta > 0$ and every number of rounds, one perfect expert among three gives a
  regret at most $\log 3/\eta + 2/3$.

The first three examples have no hypothesis; the last one holds for every positive rate and every
number of rounds. -/

namespace CSLibExtTest.MachineLearning.HedgeFixedRateRegret

open _root_.Cslib.MachineLearning.HedgeFixedRateRegret
open _root_.Cslib.MachineLearning.Hedge
open Finset

-- The exponential of the rate `2 log 3`.
private theorem exp_two_log_three : Real.exp (2 * Real.log 3) = 9 := by
  rw [show (2 : ℝ) * Real.log 3 = Real.log (3 ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by norm_num)]
  norm_num

-- The hyperbolic tangent of `log 3`.
private theorem tanh_log_three : Real.tanh (2 * Real.log 3 / 2) = 4 / 5 := by
  rw [show 2 * Real.log 3 / 2 = Real.log 3 by ring, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

-- With the rate `2 log 3`, three pairs of alternating rounds have regret `6/5`.
example : algLoss (2 * Real.log 3) (List.replicate 3 [![1, 0], ![0, 1]]).flatten (fun _ => 1) -
    expertLoss 0 (List.replicate 3 [![1, 0], ![0, 1]]).flatten = 6 / 5 := by
  rw [regret_alternating, tanh_log_three]
  norm_num

-- With the rate `2 log 3` and one perfect expert among three, two rounds have regret `28/33`.
example : algLoss (2 * Real.log 3)
    (List.replicate 2 fun i : Fin (2 + 1) => if i = 0 then (0 : ℝ) else 1) (fun _ => 1) -
      expertLoss 0 (List.replicate 2 fun i : Fin (2 + 1) => if i = 0 then (0 : ℝ) else 1) =
        28 / 33 := by
  rw [regret_perfect]
  simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, Real.exp_zero, exp_two_log_three]
  norm_num

-- With the rate `2 log 3`, one pair of alternating rounds followed by two rounds `(0, 1)` has
-- regret `1`, and the first expert is the best.
example : algLoss (2 * Real.log 3)
      ((List.replicate 1 [![1, 0], ![0, 1]]).flatten ++ List.replicate 2 ![0, 1]) (fun _ => 1) -
      expertLoss 0 ((List.replicate 1 [![1, 0], ![0, 1]]).flatten ++ List.replicate 2 ![0, 1]) =
        1 := by
  rw [(regret_alternating_append _ 1 2).1, tanh_log_three]
  simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, Real.exp_zero, exp_two_log_three]
  norm_num

-- For every rate `η > 0`, one perfect expert among three over `T` rounds gives regret at most
-- `log 3/η + 2/3`.
example {η : ℝ} (hη : 0 < η) (T : ℕ) :
    algLoss η (List.replicate T fun i : Fin (2 + 1) => if i = 0 then (0 : ℝ) else 1) (fun _ => 1) -
      expertLoss 0 (List.replicate T fun i : Fin (2 + 1) => if i = 0 then (0 : ℝ) else 1) ≤
        Real.log 3 / η + 2 / 3 := by
  rw [regret_perfect]
  have h := (regret_perfect_bounds hη 2 T).2
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.HedgeFixedRateRegret
