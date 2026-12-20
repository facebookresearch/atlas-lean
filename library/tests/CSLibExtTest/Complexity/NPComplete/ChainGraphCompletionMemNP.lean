/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainGraphCompletionMemNP

/-!
# Tests for CHAIN GRAPH COMPLETION membership

A single added edge suffices for two independent edges, even with an isolated column. Two
encodings of the same edge still constitute a repeated edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChainGraphCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion

private abbrev matching : ChainGraphCompletionInstance := (2, 3, [(0, 0), (1, 2)], 1)

example : ¬ IsChainGraph (Edges matching) := by
  intro h
  have hcross := isChainGraph_iff_cross.mp h 0 1 0 2 (by decide) (by decide)
  exact absurd hcross (by decide)

private theorem one_edge_suffices : chainGraphCompletionDec (bitEncode matching) = true := by
  simp only [chainGraphCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed matching; decide,
    ({(0, 0), (1, 2), (0, 2)} : Finset (Fin 2 × Fin 3)), by decide, by decide,
    isChainGraph_iff_cross.mpr ?_⟩
  decide

-- Both [false] and [false, true] decode to 2. The second coordinate is zero in each edge.
private def repeated : List Bool :=
  delimit (bitEncode 3) ++ (delimit (bitEncode 1) ++
    (delimit (delimit (delimit [false]) ++ delimit (delimit [false, true])) ++ bitEncode 0))

private theorem repeated_rejected : chainGraphCompletionDec repeated = false := by
  have hd : bitDecode (α := ChainGraphCompletionInstance) repeated =
      some (3, 1, [(2, 0), (2, 0)], 0) := rfl
  simp [chainGraphCompletionDec, hd, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode matching).length ∧
      R (bitEncode matching, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval repeated.length ∧ R (repeated, w) = true := by
  obtain ⟨p, R, ht, h⟩ := chainGraphCompletion_mem_NP
  refine ⟨p, R, ht, (h _).mp one_edge_suffices, ?_⟩
  rw [← h, repeated_rejected]
  decide

end CSLibExtTest.Complexity.NPComplete.ChainGraphCompletionMemNP
