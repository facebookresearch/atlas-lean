/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LipschitzThresholdWeights
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open InformationTheory Finset

-- One unbiased and one possibly biased observation, both of unit variance.
-- The optimal worst-case risk is 2/3, strictly below the equal-weight risk 3/4.
example : let d := fun b : Bool => if b then (1:ℝ) else 0
    let risk := fun w : Bool → ℝ => (∑ b, w b * d b)^2 + ∑ b, (w b)^2
    (∀ w : Bool → ℝ, (∀ b, 0 ≤ w b) → (∑ b, w b) = 1 → 2/3 ≤ risk w) ∧
      risk (fun _ => 1/2) = 3/4 := by
  intro d risk
  have h := threshold_weights_minimize_worst_case_quadratic_risk d
    (by intro i; cases i <;> norm_num [d]) 1 2
    (by norm_num) (by norm_num [d,Fintype.sum_bool]) (by norm_num [d,Fintype.sum_bool])
  refine ⟨?_,by norm_num [d,risk,Fintype.sum_bool]⟩
  intro w hw wn; have cmp := (h.2.2.2 w hw wn).2.1
  rw [h.2.2.1] at cmp
  have z : (∑ i, max (2 - d i) 0) = 3 := by norm_num [d,Fintype.sum_bool]
  rw [z] at cmp; simpa only [one_mul] using cmp
