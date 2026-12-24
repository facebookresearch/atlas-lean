/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Contract

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- The lifting cannot use both switches when the universe has three elements. -/
example {c : List (List ℕ)} {w : List (ℕ × ℕ)} (hn : 1 ≤ c.length) (h : Route (board 1 c) w) :
    ∃ s : Finset (Fin c.length), Lifts 1 c w s ∧ s.card ≤ 1 := by
  obtain ⟨s, hs⟩ := lifts_of_route hn hn h
  exact ⟨s, hs, hs.card_le hn h⟩

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
