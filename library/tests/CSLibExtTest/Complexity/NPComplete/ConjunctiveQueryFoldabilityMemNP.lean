/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConjunctiveQueryFoldabilityMemNP

/-! # Tests for the sparse substitution certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability

example : conjunctiveQueryFoldabilityDec ∈ Cslib.Complexity.NP :=
  conjunctiveQueryFoldability_mem_NP

-- Only the variable at index 17 occurs, twice. The target lists the resulting atom once.
private abbrev sparse : ConjunctiveQueryFoldabilityInstance :=
  (2, [(1, [[0]])], 0, 2 ^ 40, ([], [(0, [(2, 17)]), (0, [(2, 17)])]),
    ([], [(0, [(0, 1)])]))

example : (traceTable sparse (fun _ => (0, 1))).length = 2 := rfl

example : Accepts sparse [((2, 17), (0, 1))] := by
  simp [Accepts, Valid, WellFormed, IsQuery, IsTerm, Sends, List.forall₂_cons_left_iff]

-- A matching entry cannot hide a second, incompatible image for the same variable.
example : ¬ Accepts sparse [((2, 17), (0, 1)), ((2, 17), (0, 0))] := by
  intro h
  have hv := h.2.1
  simp [Valid] at hv

-- Matching every source atom is not enough: every target atom must also be hit.
example : ¬ Accepts (0, [(0, [[]])], 0, 0, ([], []), ([], [(0, [])])) [] := by
  intro h
  have hb := h.2.2.2.2
  simp at hb

-- A non-variable cannot be renamed, even by a functional table.
example : ¬ Sends [((0, 0), (0, 1))] (0, [(0, 0)]) (0, [(0, 1)]) := by
  simp [Sends, List.forall₂_cons_left_iff]

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability
