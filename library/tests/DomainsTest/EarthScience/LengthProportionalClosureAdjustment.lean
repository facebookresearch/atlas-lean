/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.LengthProportionalClosureAdjustment
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for distance-weighted leveling -/

open Domains.EarthScience WantedExt.EarthScience

-- A loop closes four units high. After one of four distance units the correction is
-- minus one, not the minus two that equal weighting would give.
example :
    let adj := lengthProportionalClosureAdjustment 2 (by decide) (fun _ => ()) 0 0
      (fun _ => rfl) (fun _ => 2) (fun _ => 0) (fun _ => 1) ![0, 2]
      (fun _ => by norm_num) (by intro i; fin_cases i <;> norm_num)
      (by norm_num [Fin.sum_univ_two])
    adj.val 0 = 0 ∧ adj.val 1 = 1 ∧ adj.val 2 = 0 := by
  norm_num [lengthProportionalClosureAdjustment, differential_leveling_run, Fin.sum_univ_two,
    Finset.filter_eq', Finset.sum_range_succ]

-- A low closing observation needs a positive correction. The zero-length first setup
-- receives none, so the middle elevation is still the observed value of -1.
example :
    let adj := lengthProportionalClosureAdjustment 2 (by decide) id 0 2
      (by intro h; exact absurd h (by decide)) (fun _ => 0) (fun _ => 1) ![0, 2] (fun _ => 0)
      (by intro i; fin_cases i <;> norm_num) (fun _ => le_rfl)
      (by norm_num [Fin.sum_univ_two])
    adj.val 1 = -1 ∧ adj.val 2 = 2 := by
  norm_num [lengthProportionalClosureAdjustment, differential_leveling_run, Fin.sum_univ_two,
    Finset.filter_eq', Finset.sum_range_succ]
