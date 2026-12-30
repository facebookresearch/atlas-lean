/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetRegularHamiltonianHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for feedback vertex set on regular Hamiltonian graphs

The least sizes fail the cycle requirement even with a budget covering every vertex.
The same reduction handles both SAT decisions and an undecodable string.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open FeedbackVertexSetRegularHamiltonian

example (k n : ℕ) (hn : n < 3) (E : List (ℕ × ℕ)) :
    feedbackVertexSetRegularHamiltonianDec k
      (bitEncode ((n, E, n) : FeedbackVertexSet.FeedbackVertexSetInstance)) = false := by
  classical
  simp only [feedbackVertexSetRegularHamiltonianDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨_, _, a, p, hp⟩, _⟩
  exact hn.not_ge (by simpa using
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mp hp).2)

example (k : ℕ) (hk : 4 ≤ k) : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    feedbackVertexSetRegularHamiltonianDec k (f (encodeCNF [])) = true ∧
    feedbackVertexSetRegularHamiltonianDec k (f (encodeCNF [[]])) = false ∧
    feedbackVertexSetRegularHamiltonianDec k (f []) = false := by
  obtain ⟨f, hf, eq⟩ := satDec_polyManyOneRed_feedbackVertexSetRegularHamiltonian k hk
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← eq, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← eq, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← eq]
    exact satDec_of_decodeCNF_eq_none rfl
