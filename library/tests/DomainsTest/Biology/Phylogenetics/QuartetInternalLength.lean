/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.QuartetInternalLength

/-!
# Tests for the quartet internal-length identity

These tests apply `WantedExt.Biology.QuartetInternalLengthWanted.internalDifference_eq`: the
probability that the gene tree displays the matching split is `1 - (2/3) e^{-T₁}`, and with equal
rates above the focal branch the matching-minus-discordant difference is the focal value.
-/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

namespace DomainsTest.Biology.QuartetInternalLength

open WantedExt.Biology.QuartetInternalLengthWanted

/-- Under `quartetExpectation`, the gene tree displays the split `01 | 23` with probability
`1 - (2/3) e^{-T₁}`. -/
theorem topologyProbability_split_01 {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    topologyProbability T₁ T₂ (DisplaysSplit 0 1) = 1 - 2 / 3 * Real.exp (-T₁) := by
  rw [(internalDifference_eq T₁ T₂ 0 0 0 hT₁ hT₂ le_rfl le_rfl le_rfl).1,
    geneTreeProb_caterpillar_split_01]

/-- With equal rates `μ` above the focal branch, the matching-minus-discordant difference is
`3 μ₁ (T₁ + e^{-T₁} - 1) / (3 - 2 e^{-T₁})` for every `T₂ ≥ 0`. -/
theorem internalDifference_equal_rates {T₁ T₂ μ₁ μ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hμ₁ : 0 ≤ μ₁) (hμ : 0 ≤ μ) :
    internalDifference T₁ T₂ μ₁ μ μ =
      3 * μ₁ * (T₁ + Real.exp (-T₁) - 1) / (3 - 2 * Real.exp (-T₁)) :=
  (internalDifference_eq T₁ T₂ μ₁ μ μ hT₁ hT₂ hμ₁ hμ hμ).2.2.2.2.2.2.2.1

end DomainsTest.Biology.QuartetInternalLength
