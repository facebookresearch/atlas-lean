/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount

/-! # Boundary cases for sparse strong Schreier sets and partitions without small parts -/

open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

example : sparseStrongCount 3 1 = 2 ∧ sparseStrongCount 3 2 = 1 := by decide

example : partitionNoSmallPartCount 2 1 = 2 ∧ partitionNoSmallPartCount 2 2 = 1 := by
  have h₁ := sparseStrongCount_eq_noSmall 3 1 (by decide) (by decide)
  have h₂ := sparseStrongCount_eq_noSmall 3 2 (by decide) (by decide)
  exact ⟨h₁.symm.trans (by decide), h₂.symm.trans (by decide)⟩

example : sparseStrongCount 1 2 = 1 ∧ partitionNoSmallPartCount 0 2 = 1 := by decide

example : sparseStrongCount 3 2 = partitionNoSmallPartCount 2 2 :=
  sparseStrongCount_eq_noSmall 3 2 (by decide) (by decide)
