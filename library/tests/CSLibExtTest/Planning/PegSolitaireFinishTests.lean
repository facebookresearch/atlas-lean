/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.PegSolitaireFinish

/-!
# Tests for the last peg of peg solitaire

The examples check that the English board has $33$ holes; that its first jump from the board without
its centre keeps the parities of the $4$ sums of class counts; that no sequence of jumps from the
board without its centre ends with a single peg at the corner hole $(2, 0)$ of the cross; and that
on the $7 \times 7$ square every position reached by jumps from the square without its centre has
the parities of the start. No example assumes a hypothesis.
-/

namespace Cslib.Planning.PegSolitaireFinish

open Finset MetaMathlibExt.Complexity.NPComplete.PegSolitaire

/-- The English board has $33$ holes. -/
example : #english = 33 := by decide

/-- The jump from $(1, 3)$ over $(2, 3)$ into the centre keeps the parities of the $4$ sums of
class counts of the English board without its centre. -/
example : signature (insert (3, 3) (((english.erase (3, 3)).erase (1, 3)).erase (2, 3))) =
    signature (english.erase (3, 3)) := by
  decide +kernel

/-- No sequence of jumps from the English board without its centre ends with a single peg at
$(2, 0)$. -/
example : ¬ Relation.ReflTransGen (JumpOn english) (english.erase (3, 3)) {(2, 0)} := by
  intro h
  rcases english_finish h (card_singleton _) with h1 | h1 | h1 | h1 | h1 <;>
    simp [Finset.singleton_inj] at h1

/-- On the $7 \times 7$ square, a position reached by jumps from the square without its centre has
the parities of the start. -/
example (Q : Finset (ℕ × ℕ))
    (h : Relation.ReflTransGen (Jump 7) ((range 7 ×ˢ range 7).erase (3, 3)) Q) :
    signature Q = signature ((range 7 ×ˢ range 7).erase (3, 3)) := by
  refine signature_reachable (B := range 7 ×ˢ range 7) ?_
  have heq : Jump 7 = JumpOn (range 7 ×ˢ range 7) := by
    funext P R
    exact propext (jump_iff_jumpOn 7 P R)
  rwa [heq] at h

end Cslib.Planning.PegSolitaireFinish
