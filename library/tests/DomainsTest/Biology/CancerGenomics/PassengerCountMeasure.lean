/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PassengerCountMeasure

/-! Tests for the passenger count measure and its diploid allele-frequency windows. -/

open MeasureTheory Set
open scoped ENNReal
open Domains.Biology.CancerGenomics.PassengerMutationFraction
open Domains.Biology.CancerGenomics.ClonalSubclonalPassengers

-- The open interval excludes the atom at one. Allele frequency 1/4 means cell fraction 1/2.
example :
    let ν := Measure.sum fun z : ℕ ↦ ENNReal.ofReal (1 / 2) • fractionLaw (z + 1) (1 / 2)
    ν.real (Ioo (1 / 2) 1) = 1 ∧ ν.real {1} = 1 / 2 ∧
      ν.real {x | x / 2 ∈ Ioo (1 / 8) (1 / 4)} = 2 := by
  intro ν
  obtain ⟨hs, hc, ha, -, -⟩ := passenger_count_measure (b := 2) zero_le_one one_lt_two
    ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (hs (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.1.trans (by norm_num)
  · exact hc.2.2.1.trans (by norm_num)
  · exact (ha (1 / 8) ⟨by norm_num, by norm_num⟩).2.1.trans (by norm_num)

-- In the absence of deaths, even a passenger at every division gives zero clonal mass.
example : (Measure.sum fun z : ℕ ↦ fractionLaw (z + 1) 0) {1} = 0 := by
  have hc := (passenger_count_measure (b := 1) (d := 0) le_rfl one_pos
    ⟨1, zero_le_one, le_rfl⟩).2.1.2
  have hm := ofReal_measureReal hc.1
  rw [hc.2.1] at hm
  simpa using hm.symm

-- No mutation and positive turnover: the first-step problem still has a solution.
example : ∃ m, IsFirstStepSolution 0 (1 / 2) (Ioo (1 / 3) 1) m ∧ m 1 = 0 := by
  have hs := (passenger_count_measure (b := 2) zero_le_one one_lt_two
    ⟨0, le_rfl, zero_le_one⟩).1 (1 / 3) ⟨by norm_num, by norm_num⟩
  obtain ⟨m, hm⟩ := hs.2.2.2.1
  exact ⟨m, hm, by simpa using hs.2.2.2.2 m hm⟩

-- A change of both parameters can preserve the entire allele-window curve.
example : ∀ f ∈ Ioo (0 : ℝ) (1 / 4),
    (Measure.sum fun z : ℕ ↦ ENNReal.ofReal (1 / 2) • fractionLaw (z + 1) (1 / 2)).real
        {x | x / 2 ∈ Ioo f (1 / 4)} =
      (Measure.sum fun z : ℕ ↦ ENNReal.ofReal 1 • fractionLaw (z + 1) 0).real
        {x | x / 2 ∈ Ioo f (1 / 4)} := by
  have h := passenger_count_measure (b := 2) zero_le_one one_lt_two
    ⟨1 / 2, by constructor <;> norm_num⟩
  exact (h.2.2.2.1 ⟨1, zero_le_one, le_rfl⟩ 0 ⟨le_rfl, one_pos⟩).2 (by norm_num)
