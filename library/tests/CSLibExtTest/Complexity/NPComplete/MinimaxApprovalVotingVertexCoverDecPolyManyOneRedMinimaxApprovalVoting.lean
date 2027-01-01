/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingVertexCoverDecPolyManyOneRedMinimaxApprovalVoting
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-! # Testing the voting reduction on a single edge and an incomplete encoding -/

open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimaxApprovalVotingDec (f (encodeKG 1 2 [true])) = true ∧
    minimaxApprovalVotingDec (f (encodeKG 0 2 [true])) = false ∧
    minimaxApprovalVotingDec (f (encodeKG 1 2 [])) = false := by
  obtain ⟨f, hf, h⟩ := vertexCoverDec_polyManyOneRed_minimaxApprovalVoting
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h]
  have hl : (pairs 2).length = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    refine ⟨hl.symm, {0}, by simp, ?_⟩
    intro a b ha
    have hn := ha.ne
    simp only [Finset.mem_coe, Finset.mem_singleton]
    omega
  · apply Bool.eq_false_iff.mpr
    rw [Ne, vertexCoverDec, kgDec_encodeKG_eq_true]
    rintro ⟨_, s, hs, cover⟩
    have ha : (toGraph 2 [true]).Adj 0 1 := by
      exact ⟨by decide, by decide⟩
    have := cover ha
    simp [Finset.card_eq_zero.mp hs] at this
  · apply Bool.eq_false_iff.mpr
    rw [Ne, vertexCoverDec, kgDec_encodeKG_eq_true]
    simp [hl]
