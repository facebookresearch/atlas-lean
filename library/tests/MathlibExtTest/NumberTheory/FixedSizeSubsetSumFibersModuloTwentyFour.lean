/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FixedSizeSubsetSumFibersModuloTwentyFour

#print axioms MetaMathlibExt.fixed_size_subset_sum_counts_for_the_residues_modulo_twenty_four

open MetaMathlibExt.MurtySubsetSums

-- Of the two-element subsets of {0, 1, 2, 3}, only {0, 1} has sum 1 modulo 24.
example : count 4 2 1 = 1 := by decide
-- 1 + 23 = 24 is zero modulo 24.
example : total {1, 23} = 0 := by decide
-- Each residue modulo 24 is the sum of exactly one one-element subset of {0, ..., 23}.
example : spread 1 = 0 := by decide
example : middle 24 = 112716 := by decide
