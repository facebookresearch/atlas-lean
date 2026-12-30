/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA179524InertResidueCongruenceHolds

namespace MathlibExtTest.NumberTheory.OeisA179524InertResidueCongruenceHolds

open MathlibExt.NumberTheory.OeisA179524Wanted

example : ∑ n ∈ Finset.range 31, a n ≡ 0 [ZMOD (31 : ℤ) ^ 2] := by
  exact inertResidueCongruence_holds 31 (by decide) (Or.inl (by decide))

example : ∑ n ∈ Finset.range 53, a n ≡ 0 [ZMOD (53 : ℤ) ^ 2] := by
  exact inertResidueCongruence_holds 53 (by decide) (Or.inr (Or.inl (by decide)))

example : ∑ n ∈ Finset.range 37, a n ≡ 0 [ZMOD (37 : ℤ) ^ 2] := by
  exact inertResidueCongruence_holds 37 (by decide) (Or.inr (Or.inr (Or.inl (by decide))))

example : ∑ n ∈ Finset.range 59, a n ≡ 0 [ZMOD (59 : ℤ) ^ 2] := by
  exact inertResidueCongruence_holds 59 (by decide) (Or.inr (Or.inr (Or.inr (by decide))))

end MathlibExtTest.NumberTheory.OeisA179524InertResidueCongruenceHolds
