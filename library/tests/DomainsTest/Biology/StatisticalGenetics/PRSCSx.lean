/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PRSCSx

/-!
# Tests for the PRS-CSx hierarchy
-/

open WantedExt.Biology.PRSCSxWanted
open MathlibExt.Biology.StatisticalGenetics.LDScore
open scoped ENNReal

-- The SNP identity is shared, but the two population effect blocks are disjoint.
example : Disjoint (effectBlock 2 1 (fun _ => 1) 0) (effectBlock 2 1 (fun _ => 1) 1) := by
  decide

-- This concrete design and phenotype both have mean zero and sum of squares two.
example : IsStandardized (fun (i : Fin 2) (_ : Fin 1) => if i = 0 then 1 else -1) ∧
    IsStandardized (fun (i : Fin 2) (_ : Fin 1) => if i = 0 then -1 else 1) := by
  constructor <;> intro j <;> norm_num [Fin.sum_univ_two]

-- A standardized column anticorrelated with the phenotype has marginal estimate −1.
example : marginalSummary 2 1 (fun i _ => if i = 0 then 1 else -1)
    (fun i => if i = 0 then -1 else 1) 0 = -1 := by
  norm_num [marginalSummary, Fin.sum_univ_two]

private def state : State 2 1 (fun _ => 1)
  | .inl k => if k = 0 then 1 else 2
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr ⟨k, _⟩)) => if k = 0 then 1 else 3

-- A concrete two-population state is on the support: its residual variances are 1 and 2,
-- and its shared scale and auxiliary rate are both 1.
example : PositiveParameters state := by
  refine ⟨fun k => ?_, fun _ => zero_lt_one, fun _ => zero_lt_one⟩
  fin_cases k <;> norm_num [state, residualVariance]

-- Both populations contribute: the count is two and the variance-weighted signal is twenty.
example : sharedScaleWeight (fun k => if k = 0 then 2 else 4) (fun _ _ => 0)
    2 state 0 4 = ENNReal.ofReal (Real.exp (-(13 / 2 : ℝ))) := by
  norm_num [sharedScaleWeight, state, Fin.sum_univ_two, Fin.sum_univ_one,
    auxiliaryRate, effect, residualVariance]

example : sharedScaleWeight (fun _ => 1) (fun _ _ => 0) 2 state 0 0 = 0 := by
  simp [sharedScaleWeight]
