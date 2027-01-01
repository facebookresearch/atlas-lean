/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutPairs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the leave-one-out policy gradient as a sum over pairs

* With two samples, one right and one wrong, the leave-one-out direction is half the right score
  minus the wrong one.
* With two samples, one right and one wrong, log-linear policies and $\beta = 1$, the leave-one-out
  direction is minus the gradient of the DPO loss of the pair at the reference.

Both examples assume a real Hilbert space $E$, rewards in $\{0, 1\}$ and two samples with rewards
$1$ and $0$; the second also a nonempty finite set of answers with features $\phi$.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.LeaveOneOutPairs

open Finset Cslib.MachineLearning.LeaveOneOutBaseline Cslib.MachineLearning.PreferenceDisplacement
  Cslib.MachineLearning.VerifiableRewards.LeaveOneOutPairs
open scoped Gradient

/-- With two samples, one right and one wrong, the leave-one-out direction is half the right score
minus the wrong one. -/
example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (π : E → X → Y → ℝ) (r : X → Y → ℝ) (hr : ∀ x y, r x y = 0 ∨ r x y = 1) (x : X)
    (y : Fin 2 → Y) (h0 : r x (y 0) = 1) (h1 : r x (y 1) = 0) (θ : E) :
    leaveOneOutDirection π r x y θ = (1 / 2 : ℝ) •
      (∇ (fun θ => Real.log (π θ x (y 0))) θ - ∇ (fun θ => Real.log (π θ x (y 1))) θ) := by
  have hA : (univ.filter fun i : Fin 2 => r x (y i) = 1) = {0} := by
    ext i; fin_cases i <;> simp [h0, h1]
  have hB : (univ.filter fun i : Fin 2 => r x (y i) = 0) = {1} := by
    ext i; fin_cases i <;> simp [h0, h1]
  rw [leaveOneOutDirection_binary le_rfl π r hr x y θ, hA, hB]
  norm_num

/-- With two samples, one right and one wrong, log-linear policies and $\beta = 1$, the
leave-one-out direction is minus the gradient of the DPO loss of the pair at the reference. -/
example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype Y] [Nonempty Y] (φ : Y → E) (r : X → Y → ℝ) (hr : ∀ x y, r x y = 0 ∨ r x y = 1)
    (x : X) (y : Fin 2 → Y) (h0 : r x (y 0) = 1) (h1 : r x (y 1) = 0) (θ : E) :
    leaveOneOutDirection (fun θ _ => logLinear φ θ) r x y θ =
      -∇ (dpoLoss 1 φ θ (y 0) (y 1)) θ := by
  rw [leaveOneOutDirection_eq_dpo le_rfl one_ne_zero φ r hr x y θ]
  simp [Finset.sum_filter, Fin.sum_univ_two, h0, h1]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.LeaveOneOutPairs
