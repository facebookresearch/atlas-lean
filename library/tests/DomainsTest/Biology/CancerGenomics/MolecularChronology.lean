/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MolecularChronology
import Mathlib.Tactic.NormNum

/-! Tests for age conversion and the paired-sample estimate. -/

public section

namespace DomainsTest.Biology.CancerGenomics.MolecularChronology

open Domains.Biology.CancerGenomics.MolecularChronology TwoRateClock

/-- A test clock with a threefold rate change at age four and diagnosis at age ten. -/
noncomputable def clock : TwoRateClock :=
  ⟨2, 3, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- The baseline rate is two, not one: raw burdens at the knot and diagnosis are 8 and 44.
example : clock.cumulative 4 = 8 ∧ clock.cumulative 10 = 44 := by
  norm_num [clock, cumulative]

-- Both branches and the knot, with fractional rather than age units at the input.
example : clock.chronologicalTime (1 / 11) = 2 ∧ clock.chronologicalTime (2 / 11) = 4 ∧
    clock.chronologicalTime (5 / 11) = 6 := by
  norm_num [clock, chronologicalTime]

example : clock.molecularTime 6 = 5 / 11 ∧
    (5 / 11 : ℝ) * 10 < clock.chronologicalTime (5 / 11) := by
  norm_num [clock, molecularTime, cumulative, chronologicalTime]

example : clock.chronologicalTime 0 = 0 ∧ clock.chronologicalTime 1 = 10 := by
  norm_num [clock, chronologicalTime]

-- The age bound cannot be extended to fractions outside [0, 1] in either direction.
example : clock.chronologicalTime (3 / 2) = 41 / 3 ∧
    clock.chronologicalTime (3 / 2) < (3 / 2 : ℝ) * 10 ∧
    clock.chronologicalTime (-(1 / 2)) < (-(1 / 2) : ℝ) * 10 := by
  norm_num [clock, chronologicalTime]

-- Outside the normalized interval the algebraic extension is not an admissible age.
example : clock.chronologicalTime (3 / 2) ∉ Set.Icc 0 clock.diagnosis := by
  rw [← clock.molecularTime_mem_Icc_iff, clock.molecularTime_chronologicalTime]
  norm_num [Set.mem_Icc]

-- Each limiting clock, including acceleration already present at age zero, gives linear ages.
example : ({ clock with factor := 1, one_le_factor := le_rfl } : TwoRateClock).chronologicalTime
    (1 / 2) = 5 := by norm_num [clock, chronologicalTime]

example : (⟨2, 3, 0, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ :
    TwoRateClock).chronologicalTime (1 / 2) = 5 := by norm_num [chronologicalTime]

example : (⟨2, 3, 10, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ :
    TwoRateClock).chronologicalTime (1 / 2) = 5 := by norm_num [chronologicalTime]

-- The paired count formula uses elapsed time since diagnosis, not age at relapse. Observed
-- counts can give an estimate below one, or zero when the relapse-private count is zero.
example : pairedSampleAcceleration 20 1 10 2 = some (1 / 4) ∧
    pairedSampleAcceleration 20 0 10 2 = some 0 ∧ pairedSampleAcceleration 5 6 10 2 = some 6 := by
  norm_num [pairedSampleAcceleration]

example : pairedSampleAcceleration 0 6 10 2 = none ∧ pairedSampleAcceleration 5 6 10 0 = none ∧
    pairedSampleAcceleration 5 6 0 2 = none := by norm_num [pairedSampleAcceleration]

-- A consequence of the complete chronology statement: its estimate can differ from its factor.
example : pairedSampleAcceleration 20 1 clock.diagnosis 2 ≠ some clock.factor := by
  obtain ⟨_, _, _, _, _, _, estimate⟩ := chronologicalTime_spec clock
  rw [estimate 20 1 2 (by norm_num) (by norm_num)]
  norm_num [clock]

end DomainsTest.Biology.CancerGenomics.MolecularChronology
