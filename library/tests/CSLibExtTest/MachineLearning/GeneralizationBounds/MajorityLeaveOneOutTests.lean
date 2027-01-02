/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.MajorityLeaveOneOut
import Mathlib.Tactic.NormNum

/-!
# Tests for the leave-one-out error of the majority predictor

* For $10$ labels, $5$ of them positive, the leave-one-out error is $1$.
* For $12$ labels, $7$ of them positive, the leave-one-out error is $5/12$.
* For the labels of $10$ independent fair coins, the mean of the leave-one-out error is $1/2$, and
  it equals $1$ for $252$ of the $1024$ label vectors, a probability $63/256$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.MajorityLeaveOneOut

open Finset CSLibExt.MachineLearning.GeneralizationBounds MathlibExt.Probability.IndianBuffet
open MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.MajorityLeaveOneOut

example : leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority
    (fun k : Fin 10 => decide (k.val < 5)) = 1 := by
  have h : onesCount (fun k : Fin 10 => decide (k.val < 5)) = 5 := by decide
  exact (leaveOneOutRisk_majority (n := 9) _).1 (by simp only [h])

example : leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority
    (fun k : Fin 12 => decide (k.val < 7)) = 5 / 12 := by
  have h : onesCount (fun k : Fin 12 => decide (k.val < 7)) = 7 := by decide
  have := (leaveOneOutRisk_majority (n := 11) (fun k : Fin 12 => decide (k.val < 7))).2.2.1
    (by simp only [h]; norm_num)
  rw [this]
  simp only [h]
  norm_num

example : sampleMean (fun y : Fin 10 → Bool =>
      leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority y) = 1 / 2 ∧
    #{y : Fin 10 → Bool |
      leaveOneOutRisk (fun h z : Bool => if h = z then (0 : ℝ) else 1) majority y = 1} = 252 ∧
    (252 : ℝ) / 2 ^ 10 = 63 / 256 := by
  obtain ⟨h1, h2⟩ := fair_coins 9
  refine ⟨h1, ?_, by norm_num⟩
  rw [h2]
  decide

end CSLibExtTest.MachineLearning.MajorityLeaveOneOut
