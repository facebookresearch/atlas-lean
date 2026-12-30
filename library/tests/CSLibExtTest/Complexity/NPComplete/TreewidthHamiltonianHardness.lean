/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreewidthHamiltonianHardness

/-! # Tests for the two-clique reduction to TREEWIDTH on Hamiltonian graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian

open MetaMathlibExt.BitstringEncoding

-- Witness 133 represents (0, 1). Only a missing edge forces it to touch block 2.
example : linked 3 2 2 [(0, 1)] 82 133 = false ∧ linked 3 2 2 [] 82 133 = true := by
  decide

-- The single edge is necessary and sufficient at the same width bound.
example : treewidthHamiltonianDec (bitEncode (output 3 2 2 [(0, 1)])) = true := by
  rw [output_correct _ _ (by decide) (by decide)]
  refine ⟨{0, 1}, by decide, ?_⟩
  unfold relation
  decide

example : treewidthHamiltonianDec (bitEncode (output 3 2 2 [])) = false := by
  rw [← Bool.not_eq_true, output_correct _ _ (by decide) (by decide)]
  unfold Good relation
  decide +kernel

-- The empty clique exists, but the no-instance used for malformed SAT inputs asks for one vertex.
example : treewidthHamiltonianDec (bitEncode (output 2 0 0 [])) = true := by
  rw [output_correct _ _ (by decide) (by decide)]
  exact ⟨∅, rfl, by simp⟩

example : treewidthHamiltonianDec (bitEncode (output 3 1 0 [])) = false := by
  rw [← Bool.not_eq_true, output_correct _ _ (by decide) (by decide)]
  rintro ⟨S, hs, h⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  simpa [relation, allowed] using h v hv v hv

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec treewidthHamiltonianDec :=
  satDec_polyManyOneRed_treewidthHamiltonian

end MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian
