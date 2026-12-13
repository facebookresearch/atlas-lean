/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.CensoredRunnerUpNominationRatios
public meta import CSLibExt.Algorithms.Lean.Probability.CensoredRunnerUpNominationRatios

import Mathlib.Tactic
open RunnerScan
private def f (_ : Nat) : ℚ := 1/2
private def ratio (i : Nat) : ℚ := if i=0 then 1/2 else 3/2
-- With two labels the conditional runner-up is always the second label. The raw hit mass is lost.
example : fit 2 f ratio (fun i => if i=0 then 1/4 else 1/3) (1/2) (1/2) 3 ∧
    fit 2 f ratio (fun i => if i=0 then 1/3 else 1/2) (2/3) (1/2) 2 := by
  constructor <;> refine ⟨by norm_num,by norm_num,rfl,?_,?_⟩
  all_goals intro i ix; have bound : i<2 := by omega
            interval_cases i <;> norm_num [mass,ratio,f,Finset.sum_range_succ] at *
