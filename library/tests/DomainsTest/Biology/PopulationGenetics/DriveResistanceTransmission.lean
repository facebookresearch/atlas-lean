/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DriveResistanceTransmission

namespace DomainsTest.Biology.DriveResistanceTransmission

open WantedExt.Biology.DriveResistanceTransmissionWanted
open MathlibExt.Biology.PopulationGenetics.Linkage

/-- A non-degenerate diploid frequency: cis and trans double heterozygotes along with drive
heterozygotes carrying zero and two resistance copies. -/
private noncomputable def Ztest : Diploid → ℝ := fun z =>
  if z = ((true, true), (false, false)) then 1 / 4
  else if z = ((false, false), (true, true)) then 1 / 4
  else if z = ((true, false), (false, true)) then 1 / 8
  else if z = ((false, true), (true, false)) then 1 / 8
  else if z = ((true, false), (false, false)) then 1 / 8
  else if z = ((true, true), (false, true)) then 1 / 8
  else 0

/-- Distortion levels `0`, `1 / 4` and `1 / 2` for `rr`, `Rr` and `RR`. -/
private noncomputable def δtest : Fin 3 → ℝ := fun j =>
  if j = 0 then 0 else if j = 1 then 1 / 4 else 1 / 2

/-- An alternative distortion vanishing at `RR` but matching at `Rr`. -/
private noncomputable def εtest : Fin 3 → ℝ := fun j =>
  if j = 1 then 1 / 4 else 0

/-- Complete dominant resistance with maximal distortion at `rr`. -/
private noncomputable def δres : Fin 3 → ℝ := fun j =>
  if j = 0 then 1 / 2 else 0

/-- A haplotype law with nonzero linkage disequilibrium. -/
private noncomputable def xru : Bool × Bool → ℝ := fun g =>
  if g = (true, true) then 3 / 8
  else if g = (false, false) then 3 / 8
  else if g = (true, false) then 1 / 8
  else 1 / 8

/-- The random union of the test haplotype law. -/
private noncomputable def Zru : Diploid → ℝ := fun z => xru z.1 * xru z.2

private theorem hZtest_nonneg : ∀ z, 0 ≤ Ztest z := by
  intro z
  simp only [Ztest]
  split_ifs <;> norm_num

private theorem hZtest_sum : ∑ z, Ztest z = 1 := by
  simp only [Ztest, Fintype.sum_prod_type, Fintype.sum_bool]
  simp
  norm_num

private theorem hδtest_nonneg : ∀ j, 0 ≤ δtest j := by
  intro j
  simp only [δtest]
  split_ifs <;> norm_num

private theorem hδtest_le : ∀ j, δtest j ≤ 1 / 2 := by
  intro j
  simp only [δtest]
  split_ifs <;> norm_num

private theorem hδtest0 : δtest 0 = 0 := by simp [δtest]

private theorem hδtest1 : δtest 1 = 1 / 4 := by simp [δtest]

private theorem hδtest2 : δtest 2 = 1 / 2 := by simp [δtest]

private theorem hεtest_nonneg : ∀ j, 0 ≤ εtest j := by
  intro j
  simp only [εtest]
  split_ifs <;> norm_num

private theorem hεtest_le : ∀ j, εtest j ≤ 1 / 2 := by
  intro j
  simp only [εtest]
  split_ifs <;> norm_num

private theorem hεtest1 : εtest 1 = δtest 1 := by
  simp only [εtest, δtest]
  simp

private theorem hεtest2 : εtest 2 = 0 := by simp [εtest]

private theorem hδres_nonneg : ∀ j, 0 ≤ δres j := by
  intro j
  simp only [δres]
  split_ifs <;> norm_num

private theorem hδres_le : ∀ j, δres j ≤ 1 / 2 := by
  intro j
  simp only [δres]
  split_ifs <;> norm_num

private theorem hδres0 : δres 0 = 1 / 2 := by simp [δres]

private theorem hδres1 : δres 1 = 0 := by simp [δres]

private theorem hδres2 : δres 2 = 0 := by simp [δres]

private theorem hZcis_test : cisFrequency Ztest = 1 / 2 := by
  simp only [cisFrequency, Ztest]
  simp
  norm_num

private theorem hZtr_test : transFrequency Ztest = 1 / 4 := by
  simp only [transFrequency, Ztest]
  simp
  norm_num

private theorem hZ10_test : genotypeFrequency Ztest 1 0 = 1 / 8 := by
  simp only [genotypeFrequency, copies, Ztest, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp

private theorem hZ12_test : genotypeFrequency Ztest 1 2 = 1 / 8 := by
  simp only [genotypeFrequency, copies, Ztest, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp

private theorem hpR_test : alleleFreqSnd (parentalGametes Ztest) true = 1 / 2 := by
  simp only [alleleFreqSnd, parentalGametes, Ztest, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp
  norm_num

private theorem hpA_test : alleleFreqFst (parentalGametes Ztest) true = 1 / 2 := by
  simp only [alleleFreqFst, parentalGametes, Ztest, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp
  norm_num

private theorem hxru_nonneg : ∀ g, 0 ≤ xru g := by
  intro g
  simp only [xru]
  split_ifs <;> norm_num

private theorem hxru_sum : ∑ g, xru g = 1 := by
  simp only [xru, Fintype.sum_prod_type, Fintype.sum_bool]
  simp
  norm_num

private theorem hZru_nonneg : ∀ z, 0 ≤ Zru z := by
  intro z
  simp only [Zru]
  exact mul_nonneg (hxru_nonneg _) (hxru_nonneg _)

private theorem hZru_sum : ∑ z, Zru z = 1 := by
  simp only [Zru, xru, Fintype.sum_prod_type, Fintype.sum_bool]
  simp
  norm_num

private theorem hfix : ∀ g, parentalGametes Zru g = xru g := by
  intro g
  obtain ⟨a, b⟩ := g
  cases a <;> cases b <;>
    simp only [parentalGametes, Zru, xru, Fintype.sum_prod_type,
      Fintype.sum_bool] <;>
    simp <;> norm_num

private theorem hZru : ∀ z, Zru z = parentalGametes Zru z.1 * parentalGametes Zru z.2 := by
  intro z
  simp only [Zru, hfix]

private theorem hD_ru : linkageDiseq (parentalGametes Zru) = 1 / 8 := by
  simp only [linkageDiseq, hfix, xru]
  simp
  norm_num

private theorem hpR_ru : alleleFreqSnd (parentalGametes Zru) true = 1 / 2 := by
  simp only [alleleFreqSnd, hfix, xru, Fintype.sum_bool]
  simp
  norm_num

example : genotypeFrequency Ztest 1 1 = 3 / 4 := by
  obtain ⟨h1, _, _, _, _, _, _⟩ :=
    transmissionIdentities Ztest hZtest_nonneg hZtest_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  rw [← h1, hZcis_test, hZtr_test]
  norm_num

example : alleleFreqSnd (transmittedGametes (1 / 4) δtest Ztest) true = 17 / 32 := by
  obtain ⟨_, _, h3, _, _, _, _⟩ :=
    transmissionIdentities Ztest hZtest_nonneg hZtest_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  rw [h3, hpR_test, hδtest1, hZcis_test, hZtr_test]
  norm_num

example : alleleFreqFst (transmittedGametes (1 / 4) δtest Ztest) false = 1 / 4 := by
  obtain ⟨h1, h2, _, _, _, _, _⟩ :=
    transmissionIdentities Ztest hZtest_nonneg hZtest_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  have hZ11 : genotypeFrequency Ztest 1 1 = 3 / 4 := by
    rw [← h1, hZcis_test, hZtr_test]
    norm_num
  rw [h2, hpA_test, hδtest0, hδtest1, hδtest2, hZ10_test, hZ11, hZ12_test]
  norm_num

example : (1 / 4 : ℝ) < 1 / 2 ∧ cisFrequency Ztest ≠ transFrequency Ztest ∧ 0 < δtest 1 := by
  obtain ⟨_, _, h3, h4, _, _, _⟩ :=
    transmissionIdentities Ztest hZtest_nonneg hZtest_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  apply h4
  rw [h3, hpR_test, hδtest1, hZcis_test, hZtr_test]
  norm_num

example : alleleFreqSnd (transmittedGametes (1 / 4) εtest Ztest) true = 17 / 32 ∧ εtest 2 = 0 := by
  obtain ⟨_, _, h3, _, h5, _, _⟩ :=
    transmissionIdentities Ztest hZtest_nonneg hZtest_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  have hδeq : alleleFreqSnd (transmittedGametes (1 / 4) δtest Ztest) true = 17 / 32 := by
    rw [h3, hpR_test, hδtest1, hZcis_test, hZtr_test]
    norm_num
  have hinv := h5 εtest hεtest_nonneg hεtest_le hεtest1
  exact ⟨hinv.trans hδeq, hεtest2⟩

example : alleleFreqSnd (transmittedGametes (1 / 4) δres Ztest) true = 1 / 2 ∧ δres 0 = 1 / 2 := by
  obtain ⟨_, _, _, _, _, h6, _⟩ :=
    transmissionIdentities Ztest hZtest_nonneg hZtest_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δres hδres_nonneg hδres_le
  exact ⟨(h6 ⟨hδres1, hδres2⟩).trans hpR_test, hδres0⟩

example : cisFrequency Zru = 9 / 32 ∧ transFrequency Zru = 1 / 32 := by
  obtain ⟨_, _, _, _, _, _, h7⟩ :=
    transmissionIdentities Zru hZru_nonneg hZru_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  obtain ⟨hcis, htr, _, _, _⟩ := h7 hZru
  constructor
  · rw [hcis]
    simp only [hfix, xru]
    simp
    norm_num
  · rw [htr]
    simp only [hfix, xru]
    simp
    norm_num

example : cisFrequency Zru - transFrequency Zru = 1 / 4 := by
  obtain ⟨_, _, _, _, _, _, h7⟩ :=
    transmissionIdentities Zru hZru_nonneg hZru_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  obtain ⟨_, _, hDsplit, _, _⟩ := h7 hZru
  rw [hDsplit, hD_ru]
  norm_num

example : alleleFreqSnd (transmittedGametes (1 / 4) δtest Zru) true = 17 / 32 := by
  obtain ⟨_, _, _, _, _, _, h7⟩ :=
    transmissionIdentities Zru hZru_nonneg hZru_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  obtain ⟨_, _, _, hpRD, _⟩ := h7 hZru
  rw [hpRD, hpR_ru, hδtest1, hD_ru]
  norm_num

example : (1 / 4 : ℝ) < 1 / 2 ∧ linkageDiseq (parentalGametes Zru) ≠ 0 ∧ 0 < δtest 1 := by
  obtain ⟨_, _, _, _, _, _, h7⟩ :=
    transmissionIdentities Zru hZru_nonneg hZru_sum (1 / 4 : ℝ) (by norm_num)
      (by norm_num) δtest hδtest_nonneg hδtest_le
  obtain ⟨_, _, _, hpRD, hforcesD⟩ := h7 hZru
  apply hforcesD
  rw [hpRD, hpR_ru, hδtest1, hD_ru]
  norm_num

end DomainsTest.Biology.DriveResistanceTransmission
