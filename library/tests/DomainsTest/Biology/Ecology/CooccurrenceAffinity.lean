/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.CooccurrenceAffinity
import Mathlib.Tactic.NormNum

/-! # Tests for the log-odds affinity under the extended hypergeometric model

* On $2$ sites with one site for each species and $p_1 = p_2 = 1/2$, the urn gives the two species
  the same site with conditional probability $1/2$.
-/

public section

namespace DomainsTest.Biology.Ecology.CooccurrenceAffinity

open Domains.Biology.Ecology.CooccurrenceAffinity ProbabilityTheory Finset Real

/-- On $2$ sites, with species $A$ on one uniformly random site and species $B$ on each site with
probability $1/2$, the conditional probability that the two species share a site, given that $B$
occupies one site, is $1/2$. -/
theorem urn_two_sites :
    urnProb 2 1 (1 / 2) (1 / 2) (fun A B => (A ∩ B).card = 1 ∧ B.card = 1) /
      urnProb 2 1 (1 / 2) (1 / 2) (fun _ B => B.card = 1) = 1 / 2 := by
  rw [(urn_conditional_law (N := 2) (mA := 1) (mB := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1 1]
  have h : log ((1 / 2 : ℝ) * (1 - 1 / 2) / (1 / 2 * (1 - 1 / 2))) = 0 := by norm_num
  rw [h, extHypergeom_zero (by norm_num) (by norm_num),
    ProbabilityTheory.hypergeometricReal_of_le (by norm_num)]
  norm_num [Nat.choose]

end DomainsTest.Biology.Ecology.CooccurrenceAffinity
