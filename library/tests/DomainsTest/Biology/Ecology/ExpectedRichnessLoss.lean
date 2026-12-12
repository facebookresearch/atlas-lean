/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ExpectedRichnessLoss

import Mathlib.Tactic.NormNum

/-!
# Tests for expected richness loss

Use two species with probabilities `1 / 3` and `2 / 3` to check partial removal,
the richness difference, zero removal, full removal, and zeroth powers.

## Main results

* `DomainsTest.Biology.Ecology.ExpectedRichnessLoss.partial_removal`: removing one of three
  individuals loses `2 / 9` species in expectation.
* `DomainsTest.Biology.Ecology.ExpectedRichnessLoss.richness_difference`: the same loss is the
  difference of the expected richnesses for three and two independent draws.
* `DomainsTest.Biology.Ecology.ExpectedRichnessLoss.zero_removal`: both expressions vanish.
* `DomainsTest.Biology.Ecology.ExpectedRichnessLoss.full_removal`: only the empty subset remains,
  and the expected loss is the original richness `5 / 3`.
* `DomainsTest.Biology.Ecology.ExpectedRichnessLoss.zeroth_powers`: both species satisfy the
  zeroth-power conclusion.
* `DomainsTest.Biology.Ecology.ExpectedRichnessLoss.probability_one`: the zeroth-power conclusion
  also holds for a species with probability one.

## References

* H. Shimadzu, "On species richness and rarefaction: size- and coverage-based
  techniques quantify different characteristics of richness change in biodiversity",
  Journal of Mathematical Biology 77 (2018), 1363–1381, Section 4, Proposition 1,
  equation (10), https://doi.org/10.1007/s00285-018-1255-5.
-/

@[expose] public section

namespace DomainsTest.Biology.Ecology.ExpectedRichnessLoss

open WantedExt.Biology.ExpectedRichnessLossWanted
open MathlibExt.Biology.PopulationGenetics.FounderSampling
open scoped BigOperators

private noncomputable def community (i : Bool) : ℝ := if i then 1 / 3 else 2 / 3

private theorem community_pos : ∀ i, 0 < community i := by
  intro i
  cases i <;> norm_num [community]

private theorem community_sum : ∑ i, community i = 1 := by
  norm_num [Fintype.sum_bool, community]

private theorem partial_removal : expectedRichnessLoss community 3 1 = 2 / 9 := by
  rw [(expectedRichnessLoss_eq Bool community community_pos community_sum 3 1 (by decide)).1]
  norm_num [Fintype.sum_bool, community]

private theorem richness_difference : expectedRichnessLoss community 3 1 =
    expectedRichness community 3 - expectedRichness community 2 := by
  exact (expectedRichnessLoss_eq Bool community community_pos community_sum 3 1
    (by decide)).2.1

private theorem zero_removal : expectedRichnessLoss community 3 0 = 0 ∧
    (∑ i, (1 - (1 - community i) ^ (0 : ℕ)) * (1 - community i) ^ (3 - 0)) = 0 := by
  exact (expectedRichnessLoss_eq Bool community community_pos community_sum 3 1
    (by decide)).2.2.1

private theorem full_removal : retainedSubsets 3 3 = {∅} ∧
    expectedRichnessLoss community 3 3 = expectedRichness community 3 ∧
    expectedRichnessLoss community 3 3 = 5 / 3 := by
  have h := (expectedRichnessLoss_eq Bool community community_pos community_sum 3 1
    (by decide)).2.2.2.1
  refine ⟨h.1, h.2, ?_⟩
  rw [h.2, expectedRichness_eq community community_sum]
  norm_num [Fintype.sum_bool, community]

private theorem zeroth_powers : ∀ i : Bool, (1 - community i) ^ (0 : ℕ) = 1 := by
  exact (expectedRichnessLoss_eq Bool community community_pos community_sum 3 1
    (by decide)).2.2.2.2

private theorem probability_one : (1 - (1 : ℝ)) ^ (0 : ℕ) = 1 := by
  have h := expectedRichnessLoss_eq Unit (fun _ => (1 : ℝ)) (by intro i; norm_num)
    (by simp) 3 1 (by decide)
  exact h.2.2.2.2 ()

end DomainsTest.Biology.Ecology.ExpectedRichnessLoss
