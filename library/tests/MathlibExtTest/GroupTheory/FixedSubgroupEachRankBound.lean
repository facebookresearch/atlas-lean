/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FixedSubgroupEachRankBound

/-! # Consequences of the bound for fixed subgroups of free group automorphisms in each rank -/

open MathlibExt.GroupTheory.FixedSubgroupBasisLengthKourovka14Problem23Wanted

-- One bound serves all automorphisms of the same rank whose norm is at most `N`.
example (n N : ℕ) : ∃ L, ∀ α : MulAut (FreeGroup (Fin n)), autNorm α ≤ N →
    HasShortFixedBasis α L := by
  obtain ⟨f, -, hf⟩ := fixedSubgroupBasisRecursiveBoundEachRank_holds n
  refine ⟨(Finset.range (N + 1)).sup f, fun α hα => ?_⟩
  obtain ⟨k, b, hb⟩ := hf α
  exact ⟨k, b, fun i => (hb i).trans
    (Finset.le_sup (f := f) (Finset.mem_range.2 (Nat.lt_succ_of_le hα)))⟩

-- The fixed subgroup of an automorphism of a free group of finite rank is free of finite rank.
example {n : ℕ} (α : MulAut (FreeGroup (Fin n))) :
    ∃ k : ℕ, Nonempty (fixedSubgroup α ≃* FreeGroup (Fin k)) := by
  obtain ⟨f, -, hf⟩ := fixedSubgroupBasisRecursiveBoundEachRank_holds n
  obtain ⟨k, b, -⟩ := hf α
  exact ⟨k, ⟨b.repr⟩⟩
