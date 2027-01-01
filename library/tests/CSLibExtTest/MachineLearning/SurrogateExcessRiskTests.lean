/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SurrogateExcessRisk
import Mathlib.Tactic

/-! # Tests for the excess classification error bounded by surrogate risks

One input of weight $1$ with probability $\eta = 3/4$ of the label $1$ and the score $f = -1$, on
the wrong side: the excess classification error is $1/2$, so the excess hinge risk is at least
$1/2$, the excess squared risk at least $1/4$ and the excess logistic risk at least $1/8$. With the
score $f = 0$, the worse decision, the label $0$, has the excess $1/2$ and the decision for the
label $1$ has none. An input with $\eta = 1/2$ contributes nothing.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.MachineLearning.SurrogateExcessRisk

open Cslib.MachineLearning.SurrogateExcessRisk Cslib.MachineLearning.LogisticRegression

private lemma hη : ∀ _ : Unit, (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  fun _ => ⟨by norm_num, by norm_num⟩

/-- With one input of weight $1$, $\eta = 3/4$ and $f = -1$, the excess error is $1/2$. -/
example : excessError (fun _ : Unit => (1 : ℝ)) (fun _ => 3 / 4) (fun _ => -1) = 1 / 2 := by
  norm_num [excessError, abs_of_pos]

/-- With the score $0$, the excess error counts the worse label: it is again $1/2$. -/
example : excessError (fun _ : Unit => (1 : ℝ)) (fun _ => 3 / 4) (fun _ => 0) = 1 / 2 := by
  norm_num [excessError, abs_of_pos]

/-- At $\eta = 3/4$ and the score $0$, the decision for the label $0$ has the excess $1/2$, the
largest that the theorem on decisions allows, and the decision for the label $1$ has none. -/
example : (3 / 4 : ℝ) * (1 - 0) + (1 - 3 / 4) * 0 - min (3 / 4) (1 - 3 / 4) = 1 / 2 ∧
    (3 / 4 : ℝ) * (1 - 1) + (1 - 3 / 4) * 1 - min (3 / 4) (1 - 3 / 4) = 0 ∧
    (3 / 4 : ℝ) * (1 - 0) + (1 - 3 / 4) * 0 - min (3 / 4) (1 - 3 / 4) ≤
      |2 * (3 / 4) - 1| * if (0 : ℝ) * (2 * (3 / 4) - 1) ≤ 0 then 1 else 0 := by
  refine ⟨by norm_num [min_def], by norm_num [min_def], ?_⟩
  exact excess_le_of_decision ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩
    (fun h => absurd h (lt_irrefl 0)) (fun _ => rfl)

/-- An input with $\eta = 1/2$ contributes nothing to the excess error. -/
example (f : Unit → ℝ) : excessError (fun _ : Unit => (1 : ℝ)) (fun _ => 1 / 2) f = 0 := by
  norm_num [excessError]

/-- With one input of weight $1$, $\eta = 3/4$ and $f = -1$, the excess hinge risk is at least
$1/2$, the excess squared risk at least $1/4$ and the excess logistic risk at least $1/8$. -/
example :
    1 / 2 ≤ excessRisk (fun t => max 0 (1 - t)) (fun _ : Unit => (1 : ℝ)) (fun _ => 3 / 4)
      (fun _ => -1) ∧
    1 / 4 ≤ excessRisk (fun t => (1 - t) ^ 2) (fun _ : Unit => (1 : ℝ)) (fun _ => 3 / 4)
      (fun _ => -1) ∧
    1 / 8 ≤ excessRisk (logLoss true) (fun _ : Unit => (1 : ℝ)) (fun _ => 3 / 4)
      (fun _ => -1) := by
  have he : excessError (fun _ : Unit => (1 : ℝ)) (fun _ => 3 / 4) (fun _ => -1) = 1 / 2 := by
    norm_num [excessError, abs_of_pos]
  have hP : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hP1 : ∑ _ : Unit, (1 : ℝ) ≤ 1 := by simp
  have h1 := excessError_le_hinge hP hη (fun _ => -1)
  have h2 := excessError_le_sqrt_square hP hP1 hη (fun _ => -1)
  have h3 := excessError_le_sqrt_logistic hP hP1 hη (fun _ => -1)
  rw [he] at h1 h2 h3
  have h2' := (Real.le_sqrt' (by norm_num)).1 h2
  have h3' := (Real.le_sqrt' (by norm_num)).1 h3
  refine ⟨h1, by linarith, by linarith⟩

end CSLibExtTest.MachineLearning.SurrogateExcessRisk
