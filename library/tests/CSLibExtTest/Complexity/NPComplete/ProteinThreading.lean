/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ProteinThreading

/-! # Tests for PROTEIN THREADING -/

namespace MetaMathlibExt.Complexity.NPComplete.ProteinThreading

open BitstringEncoding

example : Cslib.Complexity.NPComplete proteinThreadingDec := proteinThreading_npComplete

-- The edge queries the head before the tail. Both exterior gaps are empty and the interior
-- gap has one character. The total meets a negative budget exactly.
private def sample : ProteinThreadingInstance :=
  ([[4], [5]], [((0, 0), (1, 0), 7)], [1, 2, 0], [((1, 4), (2, 1))],
    [((0, 1, 7), (0, 3))], [([], (2, 1)), ([2], (1, 5))], (0, 4))

example : score sample [0, 2] = -4 := by decide

example : proteinThreadingDec (bitEncode sample) = true := by
  simp only [proteinThreadingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, [0, 2], ⟨rfl, ?_, by decide⟩, by decide⟩
  · unfold sample WellFormed IsVertex
    decide
  · intro i hi
    change i + 1 < 2 at hi
    have : i = 0 := by omega
    subst i
    decide

-- A noncanonical payload for 2 still denotes the same loop key as the canonical payload.
example : ¬ WellFormed ([[0]], [], [2], [], [],
    [([2], (0, 1)), ((bitDecode (α := List ℕ) (delimit [false])).getD [], (1, 0))], (0, 0)) := by
  intro h
  have bad : ([[2], [2]] : List (List ℕ)).Nodup := h.2.2.2.2.2.2.2.2.2.1
  simp at bad

end MetaMathlibExt.Complexity.NPComplete.ProteinThreading
