/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Cram: the second player wins on even-by-even boards and the first on even-by-odd boards

In Cram two players in turn place a domino on two empty squares that share a side, in either
direction, on a board with $m$ rows and $n$ columns; who cannot move loses. When $m$ and $n$ are
both even, the player to move on the empty board loses: the second player answers every domino with
its image under the half-turn about the center of the board, and since no square is equal or
adjacent to its image, the answer is free after every move. When $m, n \ge 1$ and exactly one of
them is even, the first player wins by covering the two central squares, which are each other's
images, and then answering in the same way.

**Setting.** The game is an `ImpartialGame`: a position is the set of empty squares, a move covers
two empty squares adjacent in Mathlib's box product of two path graphs, and the game starts with
every square empty. The second player wins exactly when the start is a P-position (`IsP`).

* `moves`, `game`: Cram on the board with $m$ rows and $n$ columns.
* `isP_of_symmetric`: a position symmetric about the center, in which no empty square is equal or
  adjacent to its image, is lost for the player to move.
* `isP_start`: when $m$ and $n$ are both even, the player to move on the empty board loses.
* `not_isP_start`: when $m, n \ge 1$ and exactly one of them is even, the first player wins.

## References

* M. Gardner, *Mathematical Games: Cram, crosscram and quadraphage: new games having elusive winning
  strategies*, Scientific American 230 (February 1974).
-/

@[expose] public section

namespace MetaMathlibExt.SpragueGrundy.Cram

open Finset SimpleGraph

open Classical in
/-- **The moves of Cram: a domino covers two empty squares that share a side.** For a set $p$ of
empty squares of the board with $m$ rows and $n$ columns, the positions $p \setminus \{a, b\}$ for
$a, b \in p$ adjacent in the box product of two path graphs.

Source: the rules of M. Gardner, *Mathematical Games: Cram, crosscram and quadraphage: new games
having elusive winning strategies*, Scientific American 230 (February 1974); introduced here as
notation. -/
noncomputable def moves {m n : ℕ} (p : Finset (Fin m × Fin n)) : Finset (Finset (Fin m × Fin n)) :=
  p.powerset.filter fun q =>
    ∃ a ∈ p, ∃ b ∈ p, (pathGraph m □ pathGraph n).Adj a b ∧ q = (p.erase a).erase b

/-- **Cram on the board with $m$ rows and $n$ columns as an impartial game.** The positions are the
sets of empty squares, the moves are those of Cram, the rank of a position is its number of empty
squares, which every move decreases by $2$, and the game starts with every square empty.

Source: introduced here as notation. -/
noncomputable abbrev game (m n : ℕ) : ImpartialGame where
  Pos := Finset (Fin m × Fin n)
  eqDec := inferInstance
  moves := moves
  rank p := #p
  rank_lt p q h := by
    simp only [moves, mem_filter] at h
    obtain ⟨-, a, ha, b, -, -, rfl⟩ := h
    exact (card_erase_le).trans_lt (card_erase_lt_of_mem ha)
  start := univ

-- Adjacency on the board: the squares differ by one in exactly one coordinate.
private theorem adj_iff {m n : ℕ} {p q : Fin m × Fin n} :
    (pathGraph m □ pathGraph n).Adj p q ↔
      ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2.val = q.2.val) ∨
        ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1.val = q.1.val) := by
  simp [boxProd_adj, pathGraph_adj, Fin.ext_iff]

-- The square opposite to a square through the center of the board.
private def rot {m n : ℕ} (x : Fin m × Fin n) : Fin m × Fin n := (x.1.rev, x.2.rev)

-- The opposite of the opposite is the square itself.
private theorem rot_rot {m n : ℕ} (x : Fin m × Fin n) : rot (rot x) = x := by
  simp [rot]

-- Opposite squares of adjacent squares are adjacent.
private theorem adj_rot {m n : ℕ} {x y : Fin m × Fin n} (h : (pathGraph m □ pathGraph n).Adj x y) :
    (pathGraph m □ pathGraph n).Adj (rot x) (rot y) := by
  rw [adj_iff] at h ⊢
  simp only [rot, Fin.val_rev]
  have := x.1.isLt
  have := x.2.isLt
  have := y.1.isLt
  have := y.2.isLt
  omega

-- Two squares are opposite exactly when the second is the opposite of the first.
private theorem rot_eq_iff {m n : ℕ} {x y : Fin m × Fin n} : rot x = y ↔ x = rot y :=
  ⟨fun h => by rw [← h, rot_rot], fun h => by rw [h, rot_rot]⟩

/-- **A position symmetric about the center of the board, in which no empty square is equal or
adjacent to its image, is lost for the player to move.** For a set $p$ of empty squares that
contains $(r, c)$ exactly when it contains its image $(m - 1 - r, n - 1 - c)$ under the half-turn
about the center, and in which no square is equal or adjacent to its image, the position $p$ is a
P-position of Cram.

Source: in substance, the strategy of M. Gardner, *Mathematical Games: Cram, crosscram and
quadraphage: new games having elusive winning strategies*, Scientific American 230 (February
1974). Derived here: this statement. -/
theorem isP_of_symmetric {m n : ℕ} (p : Finset (Fin m × Fin n))
    (hsym : ∀ x, x ∈ p ↔ (x.1.rev, x.2.rev) ∈ p)
    (hsep : ∀ x ∈ p, (x.1.rev, x.2.rev) ≠ x ∧
      ¬ (pathGraph m □ pathGraph n).Adj x (x.1.rev, x.2.rev)) :
    IsP (game m n) p := by
  induction hN : #p using Nat.strong_induction_on generalizing p with
  | _ N ih =>
  have hsym' : ∀ x, x ∈ p ↔ rot x ∈ p := hsym
  have hsep' : ∀ x ∈ p, rot x ≠ x ∧ ¬ (pathGraph m □ pathGraph n).Adj x (rot x) := hsep
  rw [isP_iff]
  intro q hq
  rw [isP_iff]
  simp only [not_forall, not_not]
  simp only [game, moves, mem_filter] at hq
  obtain ⟨-, a, ha, b, hb, hab, rfl⟩ := hq
  have hra : rot a ∈ p := (hsym' a).1 ha
  have hrb : rot b ∈ p := (hsym' b).1 hb
  obtain ⟨hna, hsa⟩ := hsep' a ha
  obtain ⟨hnb, hsb⟩ := hsep' b hb
  have h1 : rot a ≠ b := fun h => hsa (h ▸ hab)
  have h2 : rot b ≠ a := fun h => hsb (h ▸ hab.symm)
  -- the reply removes the opposite domino
  have hsub : (((p.erase a).erase b).erase (rot a)).erase (rot b) ⊂ p :=
    ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))).trans_ssubset
      (erase_ssubset ha)
  refine ⟨(((p.erase a).erase b).erase (rot a)).erase (rot b), ?_,
    ih _ (hN ▸ card_lt_card hsub) _ ?_ (fun x hx => hsep x (hsub.subset hx)) rfl⟩
  · simp only [moves, mem_filter, mem_powerset]
    refine ⟨(erase_subset _ _).trans (erase_subset _ _), rot a, ?_, rot b, ?_, adj_rot hab, rfl⟩
    · exact mem_erase.2 ⟨h1, mem_erase.2 ⟨hna, hra⟩⟩
    · exact mem_erase.2 ⟨hnb, mem_erase.2 ⟨h2, hrb⟩⟩
  · intro x
    change _ ↔ rot x ∈ _
    simp only [mem_erase, ne_eq, rot_eq_iff, rot_rot, ← hsym' x]
    tauto

-- Removing a domino formed by two opposite squares, from the full board, leaves a position lost
-- for the player to move, when no other square is equal or adjacent to its opposite.
private theorem not_isP_start_of {m n : ℕ} (a b : Fin m × Fin n)
    (hab : (pathGraph m □ pathGraph n).Adj a b) (hrot : rot a = b)
    (hsep : ∀ x, x ≠ a → x ≠ b → rot x ≠ x ∧ ¬ (pathGraph m □ pathGraph n).Adj x (rot x)) :
    ¬ IsP (game m n) (game m n).start := by
  rw [isP_iff]
  simp only [not_forall, not_not]
  have hrb : rot b = a := by rw [← hrot, rot_rot]
  refine ⟨(univ.erase a).erase b, ?_, isP_of_symmetric _ (fun x => ?_) (fun x hx => ?_)⟩
  · simp only [moves, mem_filter, mem_powerset]
    exact ⟨(erase_subset _ _).trans (erase_subset _ _), a, mem_univ _, b, mem_univ _, hab, rfl⟩
  · change _ ↔ rot x ∈ _
    simp only [mem_erase, mem_univ, and_true, ne_eq, rot_eq_iff, hrot, hrb]
    tauto
  · simp only [mem_erase, mem_univ, and_true] at hx
    exact hsep x hx.2 hx.1

/-- **When $m$ and $n$ are both even, the player to move on the empty board loses.** For even $m$
and $n$, the empty board with $m$ rows and $n$ columns is a P-position of Cram; this includes the
boards with no square, on which the first player cannot move.

Source: in substance, M. Gardner, *Mathematical Games: Cram, crosscram and quadraphage: new games
having elusive winning strategies*, Scientific American 230 (February 1974). Derived here: this
statement. -/
theorem isP_start {m n : ℕ} (hm : Even m) (hn : Even n) : IsP (game m n) (game m n).start := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨l, rfl⟩ := hn
  refine isP_of_symmetric _ (fun x => by simp) (fun x _ => ⟨fun h => ?_, fun h => ?_⟩)
  · have := congrArg (fun y : Fin (k + k) × Fin (l + l) => y.1.val) h
    simp only [Fin.val_rev] at this
    omega
  · rw [adj_iff] at h
    simp only [Fin.val_rev] at h
    omega

/-- **When $m, n \ge 1$ and exactly one of them is even, the first player wins.** For $m, n \ge 1$
with $m + n$ odd, the empty board with $m$ rows and $n$ columns is not a P-position of Cram: the
player to move has a move to a P-position.

Source: in substance, M. Gardner, *Mathematical Games: Cram, crosscram and quadraphage: new games
having elusive winning strategies*, Scientific American 230 (February 1974). Derived here: this
statement. -/
theorem not_isP_start {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Odd (m + n)) :
    ¬ IsP (game m n) (game m n).start := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨l, hl⟩ : Odd n := by
      rcases Nat.even_or_odd n with ⟨l, rfl⟩ | h
      · exact absurd hmn (by rw [Nat.odd_iff]; omega)
      · exact h
    subst hl
    refine not_isP_start_of (⟨k - 1, by omega⟩, ⟨l, by omega⟩) (⟨k, by omega⟩, ⟨l, by omega⟩)
      ?_ ?_ (fun x hxa hxb => ⟨fun h => ?_, fun h => ?_⟩)
    · rw [adj_iff]
      dsimp only
      omega
    · simp only [rot, Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
      omega
    · have := congrArg (fun y : Fin (k + k) × Fin (2 * l + 1) => y.1.val) h
      simp only [rot, Fin.val_rev] at this
      omega
    · rw [adj_iff] at h
      simp only [rot, Fin.val_rev] at h
      simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] at hxa hxb
      omega
  · obtain ⟨l, rfl⟩ : Even n := by
      rcases Nat.even_or_odd n with h | ⟨l, rfl⟩
      · exact h
      · exact absurd hmn (by rw [Nat.odd_iff]; omega)
    refine not_isP_start_of (⟨k, by omega⟩, ⟨l - 1, by omega⟩) (⟨k, by omega⟩, ⟨l, by omega⟩)
      ?_ ?_ (fun x hxa hxb => ⟨fun h => ?_, fun h => ?_⟩)
    · rw [adj_iff]
      dsimp only
      omega
    · simp only [rot, Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
      omega
    · have := congrArg (fun y : Fin (2 * k + 1) × Fin (l + l) => y.2.val) h
      simp only [rot, Fin.val_rev] at this
      omega
    · rw [adj_iff] at h
      simp only [rot, Fin.val_rev] at h
      simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] at hxa hxb
      omega

end MetaMathlibExt.SpragueGrundy.Cram
