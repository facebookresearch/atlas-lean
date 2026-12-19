/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.CompleteAssortativeMating

/-!
# Tests for complete assortative mating without dominance

The non-degenerate instance `r = 1`, `s = 2`, `t = 3`: all three genotypes are present, and
`r ≠ t` distinguishes the two homozygote formulas. Both cases of `genotype_proportions` are
exercised: the `G₂` weights `(3 / 2, 1, 7 / 2)` and the general-`n` weights at `G₃`,
`(7 / 4, 1 / 2, 15 / 4)`. A corollary derives heterozygote halving from `Gₙ` to `Gₙ₊₁`.
-/

namespace DomainsTest.Biology.CompleteAssortativeMating

open WantedExt.Biology.CompleteAssortativeMatingWanted

/-! ### The instance `r = 1`, `s = 2`, `t = 3` -/

/-- `G₂` weights of the instance: `(3 / 2, 1, 7 / 2)`. -/
example : genotypeWeights (generation 1 2 3 2) = (3 / 2, 1, 7 / 2) := by
  have h := (genotype_proportions 1 2 3 (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at h
  exact h

/-- `G₃` weights of the instance: `(7 / 4, 1 / 2, 15 / 4)`. -/
example : genotypeWeights (generation 1 2 3 3) = (7 / 4, 1 / 2, 15 / 4) := by
  have h :=
    (genotype_proportions 1 2 3 (by norm_num) (by norm_num) (by norm_num)).2 3 (by norm_num)
  norm_num at h
  exact h

/-! ### Heterozygote halving -/

/-- The heterozygote weight halves from `Gₙ` to `Gₙ₊₁` for `n ≥ 2`. -/
example (r s t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) (hn : 2 ≤ n) :
    (genotypeWeights (generation r s t (n + 1))).2.1
      = (genotypeWeights (generation r s t n)).2.1 / 2 := by
  have hn1 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hn2 : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h1 := (genotype_proportions r s t hr hs ht).2 n hn
  have h2 := (genotype_proportions r s t hr hs ht).2 (n + 1) (by omega)
  simp only [h1, h2]
  field_simp
  ring

end DomainsTest.Biology.CompleteAssortativeMating
