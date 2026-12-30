/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.PathBlocks

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- An unused central slot between contacts on different pages.
example : (Shape.mk (some false) none (some true) false).arms = [(9, false), (13, true)] := by
  decide

-- One new contact leaves the group nine positions shorter, or longer if the
-- preceding contact count was odd.
example : (Shape.mk none (some true) none false).size = 47 ∧
    (Shape.mk none (some true) none true).size = 65 := by decide

example : (Shape.mk none none none false).size = 56 := by decide

example (s : Shape) : (s.size - 3, s.size - 1, true) ∈ s.chords := s.cut.2

example {s : Shape} {a b : ℕ} {p q : Bool} (h : (a, p) ∈ s.arms) : ¬s.Pair q a b :=
  fun he => he.not_arm p h

example {s : Shape} {t : Finset ℕ} (h : s.Free t) (ht : s.score < t.card) :
    s.contact 0 ∈ t ∧ s.contact 1 ∈ t ∧ s.contact 2 ∈ t := by
  have hc (i : ℕ) (hi : i < 3) : s.contact i ∈ t := by
    by_contra hn
    exact ht.not_ge (h.missing hi hn)
  exact ⟨hc 0 (by decide), hc 1 (by decide), hc 2 (by decide)⟩

example (s : Shape) : ∃ t, s.Free t ∧ t.card = s.score ∧ s.contact 1 ∉ t := by
  obtain ⟨t, ht, he, _, hc⟩ := s.realize false
  exact ⟨t, ht, he, fun h => Bool.false_ne_true ((hc 1 (by decide)).mp h)⟩
