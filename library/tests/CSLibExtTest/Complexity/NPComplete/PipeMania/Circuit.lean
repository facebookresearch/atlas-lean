/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Circuit

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- A feasible nonempty board yields one circuit satisfying the selection bound. -/
example {q : ℕ} {c : List (List ℕ)} (hn : 0 < c.length) (hq : q ≤ c.length)
    (h : PipeManiaFeasible (board q c)) :
    ∃ s : Finset (Fin c.length), s.card ≤ q ∧ Switch.Single c s := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨s, hs⟩ := lifts_of_route hn hq hw
  exact ⟨s, hs.card_le hn hw, hs.single hq hw⟩

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
