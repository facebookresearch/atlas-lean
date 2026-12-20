/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeMemNP

/-! # Tests for the complement certificate and the induced-copy check -/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free

example : independentDominatingSetTwoP3FreeDec ∈ Cslib.Complexity.NP :=
  independentDominatingSetTwoP3Free_mem_NP

-- Even an exponentially large edgeless graph has an empty list of omissions.
example : check (2 ^ 100, [], 2 ^ 100) ([], 0, 2 ^ 100, []) := by
  refine ⟨by decide, ?_, by decide, by decide, rfl, by decide, by decide, by simp,
    by simp, by simp⟩
  rintro ⟨g, hg, -⟩
  simpa [ends] using hg (.inl 0) (Finset.mem_univ _)

-- One edge, with its second endpoint omitted. The colouring witness is the identity.
example : check (2, [(0, 1)], 1) ([1], 1, 1, [(0, 1)]) := by
  refine ⟨by decide, ?_, by decide, by decide, rfl, rfl, by decide, by simp,
    by simp, by simp⟩
  rw [extend_iff (k := 1) (by unfold IndependentDominatingSet.WellFormed; decide)]
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f f.injective
  simp at h

-- Counting an omitted vertex twice would artificially reduce the size of the set.
example : ¬ check (3, [(0, 1)], 1) ([1, 1], 2, 1, [(0, 1)]) := by
  intro h
  have hs := h.2.2.2.2.2.2.2.1.1
  simp at hs

-- The two components themselves witness the forbidden induced subgraph.
example (c : Cert) : ¬ check (6, [(0, 1), (1, 2), (3, 4), (4, 5)], 2) c := by
  intro h
  apply h.2.1
  refine ⟨Sum.elim Fin.val (fun v => v.val + 3), ?_, by simp, ?_⟩
  · simp only [ends, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    decide
  · intro i j
    cases i <;> cases j <;> rename_i a b <;> revert a b <;>
      simp [patternGraph, linked, SimpleGraph.pathGraph_adj] <;> decide

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free
