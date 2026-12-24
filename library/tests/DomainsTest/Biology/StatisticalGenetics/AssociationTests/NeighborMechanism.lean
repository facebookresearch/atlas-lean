/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.NeighborMechanism

/-!
# Tests for the neighbor mechanism

A study with one case and one control genotyped at two SNPs. On `D₀` the case carries `0` and the
control `2` copies of the counted allele at SNP `0`, and both carry `1` copy at SNP `1`; `D₁`
changes the control to `0` copies at SNP `0`.

* The allelic test statistic is `4` at SNP `0` and `0` at SNP `1` of `D₀`, and `0` at SNP `0` of
  `D₁`.
* At the threshold `ω = 1`, the neighbor distance of SNP `0` on `D₀` is at least `1`.
* `D₀` and `D₁` are neighbours, and the neighbor distances of SNP `0` on them differ by at most
  `1`, at every threshold.
* For `ε ≥ 0`, the neighbor mechanism releasing one SNP is `ε`-differentially private, and
  releasing both SNPs on `D₀` is a probability measure.
-/

open MeasureTheory Cslib.Crypto.Privacy Domains.Biology.StatisticalGenetics.NeighborMechanism

namespace DomainsTest.Biology.StatisticalGenetics.NeighborMechanism

/-- One case and one control at two SNPs: the case carries `0` and `1` copies, the control `2`
and `1`. -/
def D₀ : GenotypeDatabase 1 1 2 := Sum.elim (fun _ ↦ ![0, 1]) (fun _ ↦ ![2, 1])

/-- `D₀` with the control changed to `0` copies at SNP `0`. -/
def D₁ : GenotypeDatabase 1 1 2 := Sum.elim (fun _ ↦ ![0, 1]) (fun _ ↦ ![0, 1])

/-- The allelic test statistic of SNP `0` on `D₀` is `4`. -/
theorem snpStatistic_D₀ : snpStatistic D₀ 0 = 4 := by
  have h₁ : caseCount D₀ 0 0 = 1 := by rw [caseCount_def]; decide
  have h₂ : caseCount D₀ 0 1 = 0 := by rw [caseCount_def]; decide
  have h₃ : controlCount D₀ 0 0 = 0 := by rw [controlCount_def]; decide
  have h₄ : controlCount D₀ 0 1 = 0 := by rw [controlCount_def]; decide
  rw [snpStatistic_eq, h₁, h₂, h₃, h₄]
  norm_num

/-- The allelic test statistic of SNP `1` on `D₀` is `0`. -/
example : snpStatistic D₀ 1 = 0 := by
  have h₁ : caseCount D₀ 1 0 = 0 := by rw [caseCount_def]; decide
  have h₂ : caseCount D₀ 1 1 = 1 := by rw [caseCount_def]; decide
  have h₃ : controlCount D₀ 1 0 = 0 := by rw [controlCount_def]; decide
  have h₄ : controlCount D₀ 1 1 = 1 := by rw [controlCount_def]; decide
  rw [snpStatistic_eq, h₁, h₂, h₃, h₄]
  norm_num

/-- The allelic test statistic of SNP `0` on `D₁` is `0`. -/
theorem snpStatistic_D₁ : snpStatistic D₁ 0 = 0 := by
  have h₁ : caseCount D₁ 0 0 = 1 := by rw [caseCount_def]; decide
  have h₂ : caseCount D₁ 0 1 = 0 := by rw [caseCount_def]; decide
  have h₃ : controlCount D₁ 0 0 = 1 := by rw [controlCount_def]; decide
  have h₄ : controlCount D₁ 0 1 = 0 := by rw [controlCount_def]; decide
  rw [snpStatistic_eq, h₁, h₂, h₃, h₄]
  norm_num

/-- `D₀` and `D₁` are neighbours. -/
theorem neighbors_D₀_D₁ : Neighbors D₀ D₁ := by
  rw [neighbors_iff]
  decide

/-- At the threshold `ω = 1`, the neighbor distance of SNP `0` on `D₀` is at least `1`. -/
example : 1 ≤ neighborDistance 1 D₀ 0 :=
  one_le_neighborDistance (by rw [snpStatistic_D₀]; norm_num) (by rw [snpStatistic_D₁]; norm_num)

/-- The neighbor distances of SNP `0` on `D₀` and `D₁` differ by at most `1`, at every
threshold. -/
example (ω : ℝ) : |neighborDistance ω D₀ 0 - neighborDistance ω D₁ 0| ≤ 1 :=
  abs_neighborDistance_sub_le ω ((neighbors_iff D₀ D₁).mp neighbors_D₀_D₁).le 0

/-- For `ε ≥ 0`, releasing one of the two SNPs with the neighbor mechanism is
`ε`-differentially private. -/
example (ω : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate (Neighbors (R := 1) (S := 1) (K := 2)) (neighborMechanism ε ω 1) ε 0 :=
  neighborMechanism_differentiallyPrivate ω hε 1

/-- Releasing both SNPs in order on `D₀` is a probability measure on the ordered pairs of SNPs. -/
example (ε ω : ℝ) : IsProbabilityMeasure (neighborMechanism ε ω 2 D₀) :=
  isProbabilityMeasure_neighborMechanism ε ω le_rfl D₀

end DomainsTest.Biology.StatisticalGenetics.NeighborMechanism
