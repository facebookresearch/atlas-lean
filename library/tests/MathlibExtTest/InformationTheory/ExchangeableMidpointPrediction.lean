/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExchangeableMidpointPrediction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Finset

-- For two independent fair ±1 steps the endpoint predicts the first step with minimum MSE 1/2.
-- Reporting zero instead has risk one, even though it is unbiased.
example : let v := fun b : Bool => if b then (1:ℝ) else -1
    let risk := fun T : ℝ → ℝ => ∑ i, ∑ j, (1/4:ℝ)*(v i-T (v i+v j))^2
    IsLeast (Set.range risk) (1/2) ∧ risk (fun _ => 0) = 1 := by
  intro v risk
  have h := (exchangeable_midpoint_prediction v (fun _ _ => (1/4:ℝ))
    (by intros; norm_num) (by intros; rfl)).1
  refine ⟨?_,by norm_num [risk,v,Fintype.sum_bool]⟩
  convert h using 1; norm_num [v,Fintype.sum_bool]
