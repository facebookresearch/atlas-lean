/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic

/-!
# The first player wins Kayles on every row of at least one pin

Kayles is played on a row of $n$ pins: the two players in turn knock down either one standing pin
or two standing pins at adjacent places, and the player who cannot move loses. For every
$n \ge 1$ the first player wins. She knocks down the middle pin when $n$ is odd and the two middle
pins when $n$ is even; the standing pins are then symmetric about the middle, and no standing pin
is its own mirror image or next to it. From such a position, answering every move by its mirror
image keeps these two properties, so the player to move loses.

**Setting.** The game is an impartial game in the sense of `ImpartialGame`: a position is the set
of standing pins among $0, \dots, n - 1$, the rank of a position is its number of pins, and the
game starts with all $n$ pins standing. The positions from which the player to move loses are the
P-positions `IsP`, characterized by `isP_iff`; the mirror image of pin $k$ is $n - 1 - k$.

* `moves`, `game`: the moves of Kayles and the game on $n$ pins.
* `isP_of_symmetric`: a symmetric position with no standing pin that a move could join with its
  mirror image is lost for the player to move.
* `not_isP_start`: for every $n \ge 1$ the first player wins Kayles on a row of $n$ pins.

## References

* H. E. Dudeney, *The Canterbury Puzzles*, Nelson, 1907, puzzle 73, "The game of Kayles".
-/

@[expose] public section

namespace MetaMathlibExt.SpragueGrundy.Kayles

open Finset

/-- **The moves of Kayles: knock down one standing pin, or two standing pins at adjacent places.**
For a set $p$ of standing pins among $0, \dots, n - 1$, the positions $p \setminus \{k\}$ for
$k \in p$ and $p \setminus \{k, k + 1\}$ for $k, k + 1 \in p$.

Source: the rules of H. E. Dudeney, *The Canterbury Puzzles*, Nelson, 1907, puzzle 73, "The game
of Kayles"; introduced here as notation. -/
def moves {n : ℕ} (p : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  p.powerset.filter fun q => (∃ k ∈ p, q = p.erase k) ∨
    ∃ k ∈ p, ∃ l ∈ p, l.val = k.val + 1 ∧ q = (p.erase k).erase l

/-- **Kayles on a row of $n$ pins as an impartial game.** The positions are the sets of standing
pins among $0, \dots, n - 1$, the moves are those of Kayles, the rank of a position is its number of
pins, which every move decreases, and the game starts with all $n$ pins standing.

Source: introduced here as notation. -/
abbrev game (n : ℕ) : ImpartialGame where
  Pos := Finset (Fin n)
  eqDec := inferInstance
  moves := moves
  rank p := #p
  rank_lt p q h := by
    simp only [moves, mem_filter] at h
    rcases h.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, -, rfl⟩
    · exact card_erase_lt_of_mem hi
    · exact (card_erase_le).trans_lt (card_erase_lt_of_mem hi)
  start := univ

-- Membership after erasing, in terms of values.
private theorem mem_erase_iff {n : ℕ} {p : Finset (Fin n)} {a k : Fin n} :
    k ∈ p.erase a ↔ k.val ≠ a.val ∧ k ∈ p := by
  rw [mem_erase, ne_eq, Fin.ext_iff]

/-- **A position that is symmetric about the middle, with no standing pin that a move could join
with its mirror image, is lost for the player to move.** For a set $p$ of standing pins among
$0, \dots, n - 1$ such that $k \in p$ exactly when $n - 1 - k \in p$, and such that every $k \in p$
differs from $n - 1 - k$ by at least $2$, the position $p$ is a P-position of Kayles.

Source: in substance, the mirror strategy of H. E. Dudeney, *The Canterbury Puzzles*, Nelson,
1907, puzzle 73, "The game of Kayles". Derived here: this statement. -/
theorem isP_of_symmetric {n : ℕ} (p : Finset (Fin n)) (hsym : ∀ k, k ∈ p ↔ k.rev ∈ p)
    (hsep : ∀ k ∈ p, k.val + 1 < k.rev.val ∨ k.rev.val + 1 < k.val) : IsP (game n) p := by
  induction hN : #p using Nat.strong_induction_on generalizing p with
  | _ N ih =>
  rw [isP_iff]
  intro q hq
  rw [isP_iff]
  simp only [not_forall, not_not]
  simp only [game, moves, mem_filter] at hq
  -- the mirror reply leaves a symmetric separated position with fewer pins
  have reply : ∀ r : Finset (Fin n), r ⊂ p → (∀ k, k ∈ r ↔ k.rev ∈ r) → r ∈ (game n).moves q →
      ∃ r, ∃ (_ : r ∈ (game n).moves q), IsP (game n) r := by
    intro r hrp hrsym hrq
    exact ⟨r, hrq, ih #r (hN ▸ card_lt_card hrp) r hrsym
      (fun k hk => hsep k (hrp.subset hk)) rfl⟩
  rcases hq.2 with ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hxy, rfl⟩
  · have hxr := (hsym x).1 hx
    have hsx := hsep x hx
    simp only [Fin.val_rev] at hsx
    refine reply (((p.erase x).erase x.rev)) ?_ ?_ ?_
    · refine (erase_subset _ _).trans_ssubset (erase_ssubset hx)
    · intro k
      have hk := hsym k
      simp only [mem_erase_iff, Fin.val_rev]
      have := k.isLt
      have := x.isLt
      by_cases hkp : k ∈ p
      · simp only [hkp, hk.1 hkp, and_true]
        omega
      · simp only [hkp, show k.rev ∉ p from fun h => hkp (hk.2 h), and_false]
    · simp only [moves, mem_filter, mem_powerset]
      refine ⟨erase_subset _ _, Or.inl ⟨x.rev, mem_erase_iff.2 ⟨?_, hxr⟩, rfl⟩⟩
      rw [Fin.val_rev]
      omega
  · have hxr := (hsym x).1 hx
    have hyr := (hsym y).1 hy
    have hsx := hsep x hx
    have hsy := hsep y hy
    simp only [Fin.val_rev] at hsx hsy
    refine reply ((((p.erase x).erase y).erase y.rev).erase x.rev) ?_ ?_ ?_
    · exact ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))).trans_ssubset
        (erase_ssubset hx)
    · intro k
      have hk := hsym k
      simp only [mem_erase_iff, Fin.val_rev]
      have := k.isLt
      have := x.isLt
      have := y.isLt
      by_cases hkp : k ∈ p
      · simp only [hkp, hk.1 hkp, and_true]
        omega
      · simp only [hkp, show k.rev ∉ p from fun h => hkp (hk.2 h), and_false]
    · have := x.isLt
      have := y.isLt
      simp only [moves, mem_filter, mem_powerset]
      refine ⟨(erase_subset _ _).trans (erase_subset _ _),
        Or.inr ⟨y.rev, ?_, x.rev, ?_, ?_, rfl⟩⟩
      · refine mem_erase_iff.2 ⟨?_, mem_erase_iff.2 ⟨?_, hyr⟩⟩ <;> rw [Fin.val_rev] <;> omega
      · refine mem_erase_iff.2 ⟨?_, mem_erase_iff.2 ⟨?_, hxr⟩⟩ <;> rw [Fin.val_rev] <;> omega
      · simp only [Fin.val_rev]
        omega

/-- **For every $n \ge 1$ the first player wins Kayles on a row of $n$ pins.** The starting
position, with all $n \ge 1$ pins standing, is not a P-position: the player to move has a move to a
P-position. With no pin the first player cannot move and loses.

Source: in substance, H. E. Dudeney, *The Canterbury Puzzles*, Nelson, 1907, puzzle 73, "The game
of Kayles". Derived here: this statement. -/
theorem not_isP_start {n : ℕ} (hn : 1 ≤ n) : ¬ IsP (game n) (game n).start := by
  rw [isP_iff]
  simp only [not_forall, not_not]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 1 ∨ n = 2 * m + 2 := ⟨(n - 1) / 2, by omega⟩
  · refine ⟨univ.erase ⟨m, by omega⟩, ?_, isP_of_symmetric _ ?_ ?_⟩
    · simp only [moves, mem_filter, mem_powerset]
      exact ⟨erase_subset _ _, Or.inl ⟨_, mem_univ _, rfl⟩⟩
    · intro k
      simp only [mem_erase_iff, Fin.val_rev, mem_univ, and_true]
      omega
    · intro k hk
      simp only [mem_erase_iff, mem_univ, and_true] at hk
      simp only [Fin.val_rev]
      omega
  · refine ⟨(univ.erase ⟨m, by omega⟩).erase ⟨m + 1, by omega⟩, ?_, isP_of_symmetric _ ?_ ?_⟩
    · simp only [moves, mem_filter, mem_powerset]
      exact ⟨(erase_subset _ _).trans (erase_subset _ _),
        Or.inr ⟨_, mem_univ _, _, by simp, rfl, rfl⟩⟩
    · intro k
      simp only [mem_erase_iff, Fin.val_rev, mem_univ, and_true]
      omega
    · intro k hk
      simp only [mem_erase_iff, mem_univ, and_true] at hk
      simp only [Fin.val_rev]
      omega

end MetaMathlibExt.SpragueGrundy.Kayles
