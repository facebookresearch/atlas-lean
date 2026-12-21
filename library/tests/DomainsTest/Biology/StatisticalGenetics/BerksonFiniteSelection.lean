/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
import Mathlib.Tactic.NormNum

open Finset Domains.Biology.StatisticalGenetics.BerksonFiniteSelection

private noncomputable def incidence (i : Bool) : ℝ := if i then 1 / 2 else 1 / 3

private noncomputable def noTrigger (r : ℝ) (i : Bool) : ℝ := if i then 1 / 2 else r

private theorem pairedSets :
    (univ.filter (fun S : Finset Bool => S = {true} ∧ false ∉ S)) = {{true}} := by
  decide

private theorem absentDiagnoses : ({true} : Finset Bool)ᶜ.erase false = ∅ := by
  decide

-- With `t false = 1`, the masses with and without `false` are `1/12` and `1/6`.
-- Check the frequency from the pair formula, without using the zero-rate theorem.
example : hospitalFrequency incidence 1 (noTrigger 1) (fun S => S.erase false = {true}) false =
    1 / 3 := by
  rw [hospitalFrequency_eq_sum_erase incidence (noTrigger 1) 1 false (· = {true})]
  norm_num [pairedSets, absentDiagnoses, incidence, noTrigger]

-- If `t false = 1/2`, the same masses are `1/8` and `1/6`, so the frequency changes.
example :
    hospitalFrequency incidence 1 (noTrigger (1 / 2)) (fun S => S.erase false = {true}) false =
      3 / 7 := by
  rw [hospitalFrequency_eq_sum_erase incidence (noTrigger (1 / 2)) 1 false (· = {true})]
  norm_num [pairedSets, absentDiagnoses, incidence, noTrigger]

-- A client can use the theorem once the group's positive admitted mass is established.
example (hpos : 0 < ∑ S ∈ univ.filter (fun S => S.erase false = {true}),
    hospitalMass incidence 1 (noTrigger 1) S) :
    hospitalFrequency incidence 1 (noTrigger 1) (fun S => S.erase false = {true}) false = 1 / 3 := by
  refine hospitalFrequency_eq_of_rate_zero incidence (noTrigger 1) 1 ?_ ?_ ?_ ?_ ?_ ?_ false
    (by norm_num [noTrigger]) (· = {true}) hpos
  · intro i; cases i <;> norm_num [incidence]
  · intro i; cases i <;> norm_num [incidence]
  · intro i; cases i <;> norm_num [noTrigger]
  · intro i; cases i <;> norm_num [noTrigger]
  · norm_num
  · norm_num
