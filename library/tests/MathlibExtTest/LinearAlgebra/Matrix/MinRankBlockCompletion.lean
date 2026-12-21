/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MinRankBlockCompletion
import MathlibExt.LinearAlgebra.Matrix.RankManifold

/-! # Tests for the attainable minimum over a missing corner -/

open Matrix

-- With a zero pivot and identities on either side, both fixed strips have rank n.
-- Their independent contributions force full rank 2n for *every* completion.
example {K : Type*} [Field K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K) :
    (fromBlocks (0 : Matrix (Fin n) (Fin n) K) 1 1 X).rank = 2 * n := by
  let I := (1 : Matrix (Fin n) (Fin n) K)
  let Z := (0 : Matrix (Fin n) (Fin n) K)
  have hI : I.rank = n := by simp [I]
  have hcols : (fromCols Z I).rank = n := by
    apply le_antisymm (by simpa using (fromCols Z I).rank_le_card_height)
    apply hI.ge.trans; exact (fromCols Z I).rank_submatrix_le id Sum.inr
  have hrows : (fromRows Z I).rank = n := by
    apply le_antisymm (by simpa using (fromRows Z I).rank_le_card_width)
    apply hI.ge.trans; exact (fromRows Z I).rank_submatrix_le Sum.inr id
  have lo := (isLeast_rank_fromBlocks Z I I).2 (Set.mem_range_self X)
  change (fromCols Z I).rank + (fromRows Z I).rank - Z.rank ≤ (fromBlocks Z I I X).rank at lo
  rw [hcols, hrows, show Z.rank = 0 by simp [Z], Nat.sub_zero] at lo
  have hi := (fromBlocks Z I I X).rank_le_card_width
  simp only [Fintype.card_sum, Fintype.card_fin] at hi
  change (fromBlocks Z I I X).rank = 2 * n; omega

-- The zero completion need not minimize. With three identity blocks, the minimum
-- is n, and the Schur-complement identity forces every attaining corner to be the identity.
example {K : Type*} [Field K] {n : ℕ} : let I := (1 : Matrix (Fin n) (Fin n) K)
    ∃ X : Matrix (Fin n) (Fin n) K, (fromBlocks I I I X).rank = n ∧ X = I := by
  intro I
  obtain ⟨X, hX⟩ := (isLeast_rank_fromBlocks I I I).1
  have hI : I.rank = n := by simp [I]
  have hcols : (fromCols I I).rank = n := by
    apply le_antisymm (by simpa using (fromCols I I).rank_le_card_height)
    apply hI.ge.trans; exact (fromCols I I).rank_submatrix_le id Sum.inl
  have hrows : (fromRows I I).rank = n := by
    apply le_antisymm (by simpa using (fromRows I I).rank_le_card_width)
    apply hI.ge.trans; exact (fromRows I I).rank_submatrix_le Sum.inl id
  change (fromBlocks I I I X).rank = _ at hX
  rw [hcols, hrows, hI, Nat.add_sub_cancel] at hX
  refine ⟨X, hX, ?_⟩
  have hz := (rank_fromBlocks_eq_card_iff I I I X (by simp [I])).mp (by simpa using hX)
  simpa [I, sub_eq_zero] using hz
