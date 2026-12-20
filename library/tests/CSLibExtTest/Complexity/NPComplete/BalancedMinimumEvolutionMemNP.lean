/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BalancedMinimumEvolutionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution

open BitstringEncoding
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution (UTree RTree)

example : balancedMinimumEvolutionDec ∈ Cslib.Complexity.NP := balancedMinimumEvolution_mem_NP

-- Opposite entries have different encodings of the same dissimilarity.
private abbrev sample : BalancedMinimumEvolutionInstance :=
  (2, [[(0, 1), (1, 3)], [(2, 6), (0, 1)]], (1, 3))

private noncomputable def edge : UTree (Fin 2) := ⟨.leaf 0, 0, .leaf 1⟩

example : verify (bitEncode sample, witness edge 3 [1]) = true := by
  apply accept (bitDecode_bitEncode sample) (by unfold WellFormed entry; decide)
  · unfold edge
    decide
  · simp [Paid, edge, Scaled, UTree.pairs, RTree.pairs, RTree.leaves, divisor, num, entry]

-- Understating the pair contribution fails even though the claimed total meets the bound.
example : scoreOK (bitEncode sample) (bitEncode (3 : ℕ)) (bitEncode ([0] : List ℕ))
    (frames pairCode edge.pairs) = false := by
  rw [Bool.eq_false_iff, ne_eq, scoreIff (bitDecode_bitEncode sample)
    (by unfold WellFormed entry; decide) _ edge (bitDecode_bitEncode _)]
  simp [Paid, edge, Scaled, UTree.pairs, RTree.pairs, RTree.leaves, divisor, num, entry]

-- No leaf can justify itself by a binary join.
example (s b : List Bool) : forkOK s s b = false := by simp [forkOK]

example : verify ([true], []) = false := rfl

end MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution
