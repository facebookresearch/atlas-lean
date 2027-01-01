/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Route

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

/-- An edge used in both directions would count only once. -/
example (i : PipeManiaInstance) (w : List (ℕ × ℕ)) (h : Route i w) :
    (usedEdges i w).card = w.length := h.card_usedEdges.trans h.1.symm

/-- The vertical edges at an intersection cannot be used by two separate turns. -/
example (i : PipeManiaInstance) (w : List (ℕ × ℕ)) (h : Route i w)
    (a : s((0, 1), (1, 1)) ∈ usedEdges i w) (b : s((1, 1), (2, 1)) ∈ usedEdges i w) :
    ∃ k, 0 < k ∧ k < target i ∧ tile i w k = (1, 1) ∧
      s(tile i w (k - 1), tile i w (k + 1)) = s((0, 1), (2, 1)) :=
  h.pass_of_opposite a b (by decide) (Or.inr ⟨rfl, rfl⟩)

/-- On the first visit an edge out of the source uses a free destination. -/
example (i : PipeManiaInstance) (w : List (ℕ × ℕ)) (h : Route i w)
    (ht : 0 < target i) (hw : WellFormed i) : IsFree i (tile i w 1) :=
  h.free_of_mem hw (h.step_mem ht)

end MetaMathlibExt.Complexity.NPComplete.PipeMania
