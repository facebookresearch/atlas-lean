/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyLt
public import Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
import Mathlib.Tactic.NormNum

/-!
# Tests for Berkson's inequality

On a two-disease instance with interior incidences, non-trigger probabilities and background
factor, the admitted frequency of `false` is strictly smaller among admitted persons with
`true` than among admitted persons without it (`freq_lt`), hence the two frequencies differ
(`freq_ne`). The comparison also holds with Berkson's original background factor `t₀ = 1`
(`freq_lt_background_one`).
-/

@[expose] public section

open Domains.Biology.StatisticalGenetics.BerksonFiniteSelection (hospitalFrequency)
open Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyLt (hospitalFrequency_lt)

namespace DomainsTest.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyLt

/-- Test incidences: `p = (1 / 2, 1 / 3)`. -/
noncomputable def incidence (i : Bool) : ℝ := if i then 1 / 3 else 1 / 2

/-- Test non-trigger probabilities: `t = (1 / 4, 1 / 2)`. -/
noncomputable def noTrigger (i : Bool) : ℝ := if i then 1 / 2 else 1 / 4

/-- On the two-disease instance, `false` is strictly less frequent among admitted `true` cases
than among admitted non-`true` cases. -/
public theorem freq_lt : hospitalFrequency incidence (3 / 4) noTrigger (fun S => true ∈ S) false
    < hospitalFrequency incidence (3 / 4) noTrigger (fun S => true ∉ S) false := by
  refine hospitalFrequency_lt incidence noTrigger (3 / 4) ?_ ?_ ?_ ?_ ?_ ?_ false true ?_ ?_ ?_
  · intro i; cases i <;> norm_num [incidence]
  · intro i; cases i <;> norm_num [incidence]
  · intro i; cases i <;> norm_num [noTrigger]
  · intro i; cases i <;> norm_num [noTrigger]
  · norm_num
  · norm_num
  · decide
  · norm_num [noTrigger]
  · norm_num [noTrigger]

/-- The same comparison with Berkson's original background factor `t₀ = 1`. -/
public theorem freq_lt_background_one :
    hospitalFrequency incidence 1 noTrigger (fun S => true ∈ S) false
      < hospitalFrequency incidence 1 noTrigger (fun S => true ∉ S) false := by
  refine hospitalFrequency_lt incidence noTrigger 1 ?_ ?_ ?_ ?_ ?_ ?_ false true ?_ ?_ ?_
  · intro i; cases i <;> norm_num [incidence]
  · intro i; cases i <;> norm_num [incidence]
  · intro i; cases i <;> norm_num [noTrigger]
  · intro i; cases i <;> norm_num [noTrigger]
  · norm_num
  · norm_num
  · decide
  · norm_num [noTrigger]
  · norm_num [noTrigger]

/-- Hence the two admitted frequencies differ. -/
public theorem freq_ne : hospitalFrequency incidence (3 / 4) noTrigger (fun S => true ∈ S) false
    ≠ hospitalFrequency incidence (3 / 4) noTrigger (fun S => true ∉ S) false :=
  ne_of_lt freq_lt

end DomainsTest.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyLt
