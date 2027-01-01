/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Wire

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

variable {s : Slots} {x y : ℕ} {a b : Bool}

-- A horizontal seam has no marked gap between the two binary pairs.
example (h : s.Pair y (x + 24) a) (g : s.Pair y (x + 26) b) : a = b := h.join g

-- A vertical seam lies between the inverted offset in row 17 and the bit in row 18.
example (h : s.Signal (y + 17) x (!a)) (g : s.Signal (y + 18) x b) : a = b := h.join g

-- At a bend the central run reaches only the enabled side.
example (h : s.Hits (y + 8) x (Slots.barGaps true false))
    (g : s.Hits (y + 9) x (Slots.barGaps true false))
    (u : ∀ j < 8, s.Hits (y + j) x Slots.legGaps) :
    ∃ b, s.Pair (y + 8) x b ∧ s.Signal y (x + 12) b := by
  obtain ⟨b, center, left, _⟩ := Slots.bar h g
  exact ⟨b, left rfl, center.north u⟩

example : ∀ l r : Bool, (Slots.barGaps l r).sum = 26 := by decide
