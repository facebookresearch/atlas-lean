/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.LocalAncestryMixture

/-!
# Tests for the local-ancestry mixture model for a dominant causal allele

When the allele `H` is fixed on ancestry `E` and absent on ancestry `A` (`P_E = 1`, `P_A = 0`),
an individual with no haplotype of ancestry `E` never carries `H`, one with a haplotype of each
ancestry always does, and the mean phenotypes at local ancestries `2` and `0` differ by the full
effect `μ_H - μ_L`. With one haplotype of each ancestry the carrier probability is
`P_E + P_A - P_E P_A`, and equal means `μ_H = μ_L` leave no difference between the mean phenotypes
at local ancestries `2` and `0`, whatever the frequencies.
-/

open MeasureTheory unitInterval
open scoped NNReal
open Domains.Biology.StatisticalGenetics.LocalAncestryMixture

namespace DomainsTest.Biology.StatisticalGenetics.LocalAncestryMixture

variable (μH : ℝ) (σH : ℝ≥0) (μL : ℝ) (σL : ℝ≥0) (hσH : σH ≠ 0) (hσL : σL ≠ 0)

include hσH hσL

-- With `P_E = 1` and `P_A = 0`, an individual with no haplotype of ancestry `E` carries no `H`.
example : (model 0 1 0 μH σH μL σL).real {x | ∃ j, x.1 j = true} = 0 := by
  have h := localAncestry_mixture 1 0 μH σH μL σL hσH hσL
  simp only at h
  rw [h.1 0]
  norm_num

-- With `P_E = 1` and `P_A = 0`, an individual with one haplotype of each ancestry carries `H`.
example : (model 1 1 0 μH σH μL σL).real {x | ∃ j, x.1 j = true} = 1 := by
  have h := localAncestry_mixture 1 0 μH σH μL σL hσH hσL
  simp only at h
  rw [h.1 1]
  norm_num

-- With `P_E = 1` and `P_A = 0`, the mean phenotypes at local ancestries `2` and `0` differ by the
-- full effect.
example : (∫ x, x.2 ∂model 2 1 0 μH σH μL σL) - ∫ x, x.2 ∂model 0 1 0 μH σH μL σL = μH - μL := by
  have h := localAncestry_mixture 1 0 μH σH μL σL hσH hσL
  simp only at h
  rw [h.2.2.2.1]
  norm_num

-- With one haplotype of each ancestry, the carrier probability is `P_E + P_A - P_E P_A`.
example (PE PA : I) :
    (model 1 PE PA μH σH μL σL).real {x | ∃ j, x.1 j = true} = PE + PA - PE * PA := by
  have h := localAncestry_mixture PE PA μH σH μL σL hσH hσL
  simp only at h
  rw [h.1 1]
  norm_num
  ring

-- Equal means give no difference between the mean phenotypes, whatever the frequencies.
example (PE PA : I) (μ : ℝ) :
    (∫ x, x.2 ∂model 2 PE PA μ σH μ σL) - ∫ x, x.2 ∂model 0 PE PA μ σH μ σL = 0 := by
  have h := localAncestry_mixture PE PA μ σH μ σL hσH hσL
  simp only at h
  rw [h.2.2.2.1, sub_self, zero_mul]

end DomainsTest.Biology.StatisticalGenetics.LocalAncestryMixture
