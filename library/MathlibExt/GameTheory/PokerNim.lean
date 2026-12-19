/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BoutonNim
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

namespace MathlibExt.GameTheory.PokerNim

/-- **Poker Nim position.** The state records the heaps and the reserves of the player to move
and the opponent, in that order. Reserves count chips available to put back on a heap.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes, 8 September 2016, §1.11, p. 26. -/
structure Position where
  heaps : List ℕ
  own : ℕ
  other : ℕ

/-- **Poker Nim move.** Remove a positive number of chips from one heap into the mover's
reserve, or return a positive number from that reserve to one heap. Turns then switch.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes, 8 September 2016, §1.11, p. 26. -/
inductive Move : Position → Position → Prop where
  | take {hs : List ℕ} {r s : ℕ} (i : Fin hs.length) (y : ℕ) (hy : y < hs.get i) :
      Move ⟨hs, r, s⟩ ⟨hs.set i y, s, r + (hs.get i - y)⟩
  | put {hs : List ℕ} {r s : ℕ} (i : Fin hs.length) (k : ℕ) (hk : 0 < k) (hr : k ≤ r) :
      Move ⟨hs, r, s⟩ ⟨hs.set i (hs.get i + k), s, r - k⟩

/-- **Forcing a finite win.** The flag is true when the designated player is to move and false
when the opponent is. On the designated player's turn there must be a move to a winning
continuation. On the other turn every legal move must have a winning continuation;
this includes winning by leaving the opponent no move. Infinite plays do not qualify.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes, 8 September 2016, §1.11, p. 26, for forcing termination in Poker Nim. -/
inductive ForcesWin : Bool → Position → Prop where
  | choose {p q} (move : Move p q) (next : ForcesWin false q) : ForcesWin true p
  | answer {p} (all : ∀ q, Move p q → ForcesWin true q) : ForcesWin false p

private theorem budget_set (l : List ℕ) (i : Fin l.length) (y : ℕ) :
    (l.set i y).sum + l.get i = l.sum + y := by
  have hs := List.sum_set l i.val (l.get i)
  simp only [List.get_eq_getElem] at hs ⊢
  rw [List.set_getElem_self i.isLt] at hs
  rw [List.sum_set]; simp only [ite_eq_left i.isLt] at hs ⊢; omega

private theorem lose (h : List ℕ) (r s : ℕ) (hz : h.foldl Nat.xor 0 = 0) :
    ForcesWin false ⟨h, r, s⟩ := by
  apply ForcesWin.answer
  intro q move
  cases move with
  | take i y hy =>
    obtain ⟨j, z, hsmall, hzero⟩ := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions
      (h.set i y)).2 ((MetaMathlibExt.BoutonNim.bouton_nim_p_positions h).1 hz i y hy)
    apply ForcesWin.choose (.take j z hsmall)
    apply lose _ _ _ hzero
  | put i k hk hr =>
    let j : Fin (h.set i (h.get i + k)).length := ⟨i.val, by simp⟩
    have hnew : (h.set i (h.get i + k)).get j = h.get i + k := by simp [j, List.get_eq_getElem]
    apply ForcesWin.choose (.take j (h.get i) (by rw [hnew]; omega))
    apply lose
    simpa [j, List.set_set, List.get_eq_getElem] using hz
termination_by h.sum + r
decreasing_by
  · have h₁ := budget_set h i y
    have h₂ := budget_set (h.set i y) j z
    omega
  · simp only [List.set_set, List.get_eq_getElem, List.set_getElem_self]
    omega

/-- **Poker Nim has the same winning player as ordinary Nim.** With any finite chip reserves,
if the heaps have nim-sum zero the second player can force a finite win; otherwise the first
player can force a finite win. This does not assert that every legal play terminates.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes, 8 September 2016, §1.11, p. 26, together with the nim-sum rule of §1.10. -/
theorem nim_sum_outcome (p : Position) :
    (p.heaps.foldl Nat.xor 0 = 0 → ForcesWin false p) ∧
      (p.heaps.foldl Nat.xor 0 ≠ 0 → ForcesWin true p) := by
  obtain ⟨h, r, s⟩ := p
  refine ⟨lose h r s, fun hn => ?_⟩
  obtain ⟨i, y, hy, hz⟩ := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions h).2 hn
  exact .choose (.take i y hy) (lose _ _ _ hz)

end MathlibExt.GameTheory.PokerNim
