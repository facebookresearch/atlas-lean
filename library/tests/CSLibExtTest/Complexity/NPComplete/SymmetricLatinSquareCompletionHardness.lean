/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for symmetric Latin square completion hardness
-/

namespace CSLibExtTest.Complexity.NPComplete.SymmetricLatinSquareCompletionHardness

open MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Two equal candidates do not require choosing the same triple twice.
example : SymmetricLatinSquareCompletionFeasible (reduce (1, [[0, 1, 2], [0, 1, 2]])) := by
  apply (reduce_spec _).2.mpr
  refine ⟨(valid_iff _).mp (by decide) |>.2, [[0, 1, 2]], by decide, ?_⟩
  intro x hx
  refine ⟨[0, 1, 2], ⟨by simp, ?_⟩, fun t ht => List.mem_singleton.mp ht.1⟩
  simp
  omega

-- The marker moves from the erased bridge to the cap loop.
example : let u := clue 17 (links 3 1 (fun _ j => j)) (fun i => decide (i < 3)) 0
    u 0 0 = 18 ∧ u 0 3 = 0 ∧ u 3 0 = 0 := by decide

-- Two copies of the same triple leave element 3 uncovered despite the size bound.
example : let p := reduce (2, [[0, 1, 2], [0, 1, 2]])
    WellFormed p ∧ ¬SymmetricLatinSquareCompletionFeasible p := by
  refine ⟨(reduce_spec _).1, fun h => ?_⟩
  obtain ⟨s, hs, hc⟩ := ((reduce_spec _).2.mp h).2
  obtain ⟨t, ⟨ht, h3⟩, _⟩ := hc 3 (by decide)
  have := hs.subset ht
  simp at this
  simp [this] at h3

-- The same reduction accepts the empty conjunction and rejects a malformed word.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    symmetricLatinSquareCompletionDec (f (encodeCNF [])) = true ∧
    symmetricLatinSquareCompletionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_symmetricLatinSquareCompletion
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.SymmetricLatinSquareCompletionHardness
