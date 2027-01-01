/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PegSolitaireDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# On the English peg solitaire board a single last peg can stand in exactly five holes

Where can the last peg of a game of peg solitaire be? A board is given by its finite set of holes in
the plane; a jump moves a peg over an adjacent peg, in a row or a column, into an empty hole of the
board and removes the peg jumped over. Color every hole $(x, y)$ by $(x + y) \bmod 3$, and also by
$(x - y) \bmod 3$: the parities of $4$ sums of the numbers of pegs in two color classes do not
change along a sequence of jumps, on every board. On the English board of $33$ holes, starting with
a peg in every hole but the centre, every position with one peg that can be reached has its peg at
the centre or at one of the $4$ holes three steps from it along a row or a column, and each of these
five holes is reached.

**Setting.** Holes are pairs of natural numbers $(x, y)$, and three holes are in line when they are
consecutive in one row or one column, as in the peg solitaire on the $n \times n$ square, whose
jumps are the jumps on the board of all holes $(x, y)$ with $x, y < n$. The English board is the set
of holes $(x, y)$ with $x, y \le 6$ and $2 \le x \le 4$ or $2 \le y \le 4$; its centre is $(3, 3)$.

* `JumpOn`: one jump on a board.
* `jump_iff_jumpOn`: the jumps of the peg solitaire on the $n \times n$ square are the jumps on the
  board of all its holes.
* `classCount`, `signature`: the numbers of pegs in the color classes, and the parities of $4$ sums
  of two of them.
* `signature_reachable`: on every board, these $4$ parities do not change along a sequence of jumps.
* `english`: the English board.
* `english_finish`: from the English board without its centre, every reachable position with one peg
  has it at $(3, 3)$, $(3, 0)$, $(0, 3)$, $(6, 3)$ or $(3, 6)$.
* `english_reach`: each of these five holes is the place of a single last peg of some game.

## References

* E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your Mathematical Plays*, vol. 4,
  2nd ed., A K Peters (2004), chapter 23.
* J. D. Beasley, *The Ins and Outs of Peg Solitaire*, Oxford University Press (1985).
-/

@[expose] public section

namespace Cslib.Planning.PegSolitaireFinish

open Finset MetaMathlibExt.Complexity.NPComplete.PegSolitaire

/-- **The jump of peg solitaire on a board given by its set of holes: a jump moves a peg over an
adjacent peg, in a row or a column, into an empty hole of the board and removes the peg jumped
over.** For a finite set $B$ of holes and positions $P$, $Q$ (the holes with a peg), $Q$ follows $P$
by a jump when there are holes $x$, $y$, $z$ in line in this order with pegs on $x$ and $y$, no peg
on $z$ and $z \in B$, and $Q$ is $P$ with $x$ and $y$ emptied and $z$ filled. Only $z$ is checked
against the board.

Source: the jumps of E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your
Mathematical Plays*, vol. 4, 2nd ed., A K Peters (2004), chapter 23, written here on a board
given by its set of holes. -/
def JumpOn (B P Q : Finset (ℕ × ℕ)) : Prop :=
  ∃ x y z, InLine x y z ∧ z ∈ B ∧ x ∈ P ∧ y ∈ P ∧ z ∉ P ∧ Q = insert z ((P.erase x).erase y)

/-- **The jumps of the peg solitaire on the $n \times n$ square are the jumps on the board of all
holes $(x, y)$ with $x, y < n$.** For every $n$ and all positions $P$ and $Q$, $Q$ follows $P$ by a
jump on the $n \times n$ square exactly when it follows $P$ by a jump on the board
$\{0, \dots, n - 1\}^2$.

Source: derived here. -/
theorem jump_iff_jumpOn (n : ℕ) (P Q : Finset (ℕ × ℕ)) :
    Jump n P Q ↔ JumpOn (range n ×ˢ range n) P Q := by
  simp only [Jump, JumpOn, mem_product, mem_range]
  constructor
  · rintro ⟨x, y, z, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨x, y, z, h1, ⟨h2, h3⟩, h4, h5, h6, h7⟩
  · rintro ⟨x, y, z, h1, ⟨h2, h3⟩, h4, h5, h6, h7⟩
    exact ⟨x, y, z, h1, h2, h3, h4, h5, h6, h7⟩

/-- **The number of pegs of a position in one color class.** For a coloring $f$ of the holes by
natural numbers, a class $r$ and a position $P$, the number of holes $p \in P$ with
$f(p) \bmod 3 = r$.

Source: the color classes of E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your
Mathematical Plays*, vol. 4, 2nd ed., A K Peters (2004), chapter 23, introduced here as notation. -/
def classCount (f : ℕ × ℕ → ℕ) (r : ℕ) (P : Finset (ℕ × ℕ)) : ℕ :=
  #(P.filter fun p => f p % 3 = r)

/-- **The parities of $4$ sums of class counts of a position, for the colorings $(x + y) \bmod 3$
and $(x - y) \bmod 3$.** For a position $P$, with $n_r$ the number of pegs on holes $(x, y)$ with
$(x + y) \bmod 3 = r$ and $m_r$ the number with $(x + 2y) \bmod 3 = r$, which is
$(x - y) \bmod 3 = r$, the parities of $n_0 + n_1$, $n_1 + n_2$, $m_0 + m_1$ and $m_1 + m_2$.

Source: the invariant of E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your
Mathematical Plays*, vol. 4, 2nd ed., A K Peters (2004), chapter 23, introduced here as notation. -/
def signature (P : Finset (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  let s : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let d : ℕ × ℕ → ℕ := fun p => p.1 + 2 * p.2
  ((classCount s 0 P + classCount s 1 P) % 2, (classCount s 1 P + classCount s 2 P) % 2,
    (classCount d 0 P + classCount d 1 P) % 2, (classCount d 1 P + classCount d 2 P) % 2)

-- A jump removes one peg of each of two classes and adds one of the third, for both colorings.
private theorem classes_of_inLine {x y z : ℕ × ℕ} (h : InLine x y z) (r : ℕ) (hr : r < 3) :
    ((if (x.1 + x.2) % 3 = r then 1 else 0) + (if (y.1 + y.2) % 3 = r then 1 else 0) +
        (if (z.1 + z.2) % 3 = r then 1 else 0) = 1) ∧
      ((if (x.1 + 2 * x.2) % 3 = r then 1 else 0) + (if (y.1 + 2 * y.2) % 3 = r then 1 else 0) +
        (if (z.1 + 2 * z.2) % 3 = r then 1 else 0) = 1) := by
  unfold InLine at h
  constructor <;> split_ifs <;> omega

-- The count of a class after a jump.
private theorem classCount_jump (f : ℕ × ℕ → ℕ) (r : ℕ) {P : Finset (ℕ × ℕ)} {x y z : ℕ × ℕ}
    (hxy : x ≠ y) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∉ P) :
    classCount f r (insert z ((P.erase x).erase y)) + (if f x % 3 = r then 1 else 0) +
        (if f y % 3 = r then 1 else 0) = classCount f r P + (if f z % 3 = r then 1 else 0) := by
  simp only [classCount, card_filter]
  have hz' : z ∉ (P.erase x).erase y := fun h => hz (mem_of_mem_erase (mem_of_mem_erase h))
  have hy' : y ∈ P.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  rw [sum_insert hz', ← add_sum_erase _ _ hx, ← add_sum_erase _ _ hy']
  omega

-- One peg leaves or enters each class: the parity of each class count flips.
private theorem parity_flip {q p a b c : ℕ} (h : q + a + b = p + c) (habc : a + b + c = 1) :
    (q + p) % 2 = 1 := by
  omega

-- A jump keeps the signature.
private theorem signature_jumpOn {B P Q : Finset (ℕ × ℕ)} (h : JumpOn B P Q) :
    signature Q = signature P := by
  obtain ⟨x, y, z, hl, -, hx, hy, hz, rfl⟩ := h
  have hxy : x ≠ y := by
    rintro rfl
    unfold InLine at hl
    omega
  have hs := fun r => classCount_jump (fun p : ℕ × ℕ => p.1 + p.2) r hxy hx hy hz
  have hd := fun r => classCount_jump (fun p : ℕ × ℕ => p.1 + 2 * p.2) r hxy hx hy hz
  have s0 := parity_flip (hs 0) (classes_of_inLine hl 0 (by decide)).1
  have s1 := parity_flip (hs 1) (classes_of_inLine hl 1 (by decide)).1
  have s2 := parity_flip (hs 2) (classes_of_inLine hl 2 (by decide)).1
  have d0 := parity_flip (hd 0) (classes_of_inLine hl 0 (by decide)).2
  have d1 := parity_flip (hd 1) (classes_of_inLine hl 1 (by decide)).2
  have d2 := parity_flip (hd 2) (classes_of_inLine hl 2 (by decide)).2
  simp only [signature, Prod.mk.injEq]
  omega

/-- **On every board, where a jump moves a peg over an adjacent peg, in a row or a column, into an
empty hole of the board and removes the peg jumped over, the parities of the $4$ sums of class
counts do not change along a sequence of jumps.** For every finite set $B$ of holes and all
positions $P$ and $Q$, if $Q$ is reached from $P$ by finitely many jumps on $B$, then the parities
of $n_0 + n_1$, $n_1 + n_2$, $m_0 + m_1$ and $m_1 + m_2$ are the same for $Q$ as for $P$.

Source: in substance, E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your
Mathematical Plays*, vol. 4, 2nd ed., A K Peters (2004), chapter 23; derived here: this
statement. -/
theorem signature_reachable {B P Q : Finset (ℕ × ℕ)}
    (h : Relation.ReflTransGen (JumpOn B) P Q) : signature Q = signature P := by
  induction h with
  | refl => rfl
  | tail _ hjump ih => exact (signature_jumpOn hjump).trans ih

/-- **The English board of $33$ holes.** The holes $(x, y)$ with $x, y \le 6$ and $2 \le x \le 4$ or
$2 \le y \le 4$: a cross of three rows and three columns of $7$ holes, with centre $(3, 3)$.

Source: the board of E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your
Mathematical Plays*, vol. 4, 2nd ed., A K Peters (2004), chapter 23. -/
def english : Finset (ℕ × ℕ) :=
  (range 7 ×ˢ range 7).filter fun p => (2 ≤ p.1 ∧ p.1 ≤ 4) ∨ (2 ≤ p.2 ∧ p.2 ≤ 4)

-- Jumps on a board keep the pegs on the board.
private theorem subset_of_reachable {B P Q : Finset (ℕ × ℕ)}
    (h : Relation.ReflTransGen (JumpOn B) P Q) (hP : P ⊆ B) : Q ⊆ B := by
  induction h with
  | refl => exact hP
  | tail _ hjump ih =>
    obtain ⟨x, y, z, -, hzB, -, -, -, rfl⟩ := hjump
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact hzB
    · exact ih (mem_of_mem_erase (mem_of_mem_erase hp))

/-- **On the English board, where a jump moves a peg over an adjacent peg, in a row or a column,
into an empty hole of the board and removes the peg jumped over, every position with one peg that
can be reached from the board without its centre has its peg at the centre or at one of the $4$
holes three steps from it.** If a position $Q$ with exactly one peg is reached by finitely many
jumps from the English board without its centre $(3, 3)$, then its peg is at $(3, 3)$, $(3, 0)$,
$(0, 3)$, $(6, 3)$ or $(3, 6)$.

Source: in substance, E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your
Mathematical Plays*, vol. 4, 2nd ed., A K Peters (2004), chapter 23; derived here: this
statement. -/
theorem english_finish {Q : Finset (ℕ × ℕ)}
    (h : Relation.ReflTransGen (JumpOn english) (english.erase (3, 3)) Q) (hQ : #Q = 1) :
    Q = {(3, 3)} ∨ Q = {(3, 0)} ∨ Q = {(0, 3)} ∨ Q = {(6, 3)} ∨ Q = {(3, 6)} := by
  obtain ⟨p, rfl⟩ := card_eq_one.1 hQ
  have hp : p ∈ english := subset_of_reachable h (erase_subset _ _) (mem_singleton_self p)
  have hsig := signature_reachable h
  have key : ∀ p ∈ english, signature {p} = signature (english.erase (3, 3)) →
      p = (3, 3) ∨ p = (3, 0) ∨ p = (0, 3) ∨ p = (6, 3) ∨ p = (3, 6) := by
    decide +kernel
  rcases key p hp hsig with rfl | rfl | rfl | rfl | rfl <;> simp

-- The position after one jump.
private def applyJump (P : Finset (ℕ × ℕ)) (m : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    Finset (ℕ × ℕ) :=
  insert m.2.2 ((P.erase m.1).erase m.2.1)

-- Whether three holes are in line is decidable.
private instance instDecidableInLine (x y z : ℕ × ℕ) : Decidable (InLine x y z) := by
  unfold InLine
  infer_instance

-- Every jump of a list of jumps is legal on the board.
private def legal (B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) → List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) → Bool
  | _, [] => true
  | P, m :: ms => decide (InLine m.1 m.2.1 m.2.2 ∧ m.2.2 ∈ B ∧ m.1 ∈ P ∧ m.2.1 ∈ P ∧ m.2.2 ∉ P) &&
      legal B (applyJump P m) ms

-- A legal list of jumps is a sequence of jumps on the board, ending at its last position.
private theorem reach_of_legal (B : Finset (ℕ × ℕ)) :
    ∀ (ms : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) (P : Finset (ℕ × ℕ)), legal B P ms = true →
      Relation.ReflTransGen (JumpOn B) P (ms.foldl applyJump P)
  | [], _, _ => Relation.ReflTransGen.refl
  | m :: ms, P, h => by
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hrest⟩ := h
    exact Relation.ReflTransGen.head ⟨m.1, m.2.1, m.2.2, h1, h2, h3, h4, h5, rfl⟩
      (reach_of_legal B ms _ hrest)

-- A sequence of 31 jumps that ends with a single peg at the centre.
private def solution : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  [((1, 3), (2, 3), (3, 3)), ((2, 1), (2, 2), (2, 3)), ((0, 2), (1, 2), (2, 2)),
    ((0, 4), (0, 3), (0, 2)), ((2, 3), (2, 2), (2, 1)), ((2, 0), (2, 1), (2, 2)),
    ((2, 4), (1, 4), (0, 4)), ((2, 6), (2, 5), (2, 4)), ((3, 2), (2, 2), (1, 2)),
    ((0, 2), (1, 2), (2, 2)), ((3, 0), (3, 1), (3, 2)), ((3, 2), (2, 2), (1, 2)),
    ((3, 4), (3, 3), (3, 2)), ((3, 6), (3, 5), (3, 4)), ((3, 4), (2, 4), (1, 4)),
    ((0, 4), (1, 4), (2, 4)), ((4, 2), (3, 2), (2, 2)), ((1, 2), (2, 2), (3, 2)),
    ((4, 0), (4, 1), (4, 2)), ((4, 3), (4, 2), (4, 1)), ((5, 4), (4, 4), (3, 4)),
    ((4, 6), (4, 5), (4, 4)), ((6, 2), (5, 2), (4, 2)), ((3, 2), (4, 2), (5, 2)),
    ((6, 4), (6, 3), (6, 2)), ((6, 2), (5, 2), (4, 2)), ((4, 1), (4, 2), (4, 3)),
    ((4, 3), (4, 4), (4, 5)), ((2, 4), (3, 4), (4, 4)), ((4, 5), (4, 4), (4, 3)),
    ((5, 3), (4, 3), (3, 3))]

-- A sequence of 31 jumps that ends with a single peg at `(3, 0)`.
private def solutionWest : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  [((1, 3), (2, 3), (3, 3)), ((2, 1), (2, 2), (2, 3)), ((0, 2), (1, 2), (2, 2)),
    ((0, 4), (0, 3), (0, 2)), ((2, 3), (2, 2), (2, 1)), ((2, 0), (2, 1), (2, 2)),
    ((2, 5), (2, 4), (2, 3)), ((2, 3), (2, 2), (2, 1)), ((4, 0), (3, 0), (2, 0)),
    ((2, 0), (2, 1), (2, 2)), ((3, 2), (2, 2), (1, 2)), ((0, 2), (1, 2), (2, 2)),
    ((3, 4), (3, 3), (3, 2)), ((3, 6), (3, 5), (3, 4)), ((4, 1), (3, 1), (2, 1)),
    ((2, 1), (2, 2), (2, 3)), ((4, 4), (3, 4), (2, 4)), ((2, 3), (2, 4), (2, 5)),
    ((2, 6), (2, 5), (2, 4)), ((1, 4), (2, 4), (3, 4)), ((4, 6), (4, 5), (4, 4)),
    ((4, 3), (4, 4), (4, 5)), ((6, 4), (5, 4), (4, 4)), ((3, 4), (4, 4), (5, 4)),
    ((6, 2), (6, 3), (6, 4)), ((6, 4), (5, 4), (4, 4)), ((4, 5), (4, 4), (4, 3)),
    ((5, 3), (4, 3), (3, 3)), ((3, 3), (3, 2), (3, 1)), ((5, 2), (4, 2), (3, 2)),
    ((3, 2), (3, 1), (3, 0))]

-- A sequence of 31 jumps that ends with a single peg at `(0, 3)`.
private def solutionNorth : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  [((1, 3), (2, 3), (3, 3)), ((2, 1), (2, 2), (2, 3)), ((0, 2), (1, 2), (2, 2)),
    ((0, 4), (0, 3), (0, 2)), ((2, 3), (2, 2), (2, 1)), ((2, 0), (2, 1), (2, 2)),
    ((2, 5), (2, 4), (2, 3)), ((2, 3), (2, 2), (2, 1)), ((4, 0), (3, 0), (2, 0)),
    ((2, 0), (2, 1), (2, 2)), ((3, 2), (2, 2), (1, 2)), ((0, 2), (1, 2), (2, 2)),
    ((4, 1), (3, 1), (2, 1)), ((2, 1), (2, 2), (2, 3)), ((3, 3), (2, 3), (1, 3)),
    ((4, 3), (4, 2), (4, 1)), ((4, 4), (3, 4), (2, 4)), ((1, 4), (2, 4), (3, 4)),
    ((3, 5), (3, 4), (3, 3)), ((4, 6), (4, 5), (4, 4)), ((2, 6), (3, 6), (4, 6)),
    ((6, 2), (5, 2), (4, 2)), ((4, 1), (4, 2), (4, 3)), ((4, 3), (4, 4), (4, 5)),
    ((4, 6), (4, 5), (4, 4)), ((6, 3), (5, 3), (4, 3)), ((4, 3), (4, 4), (4, 5)),
    ((6, 4), (5, 4), (4, 4)), ((4, 5), (4, 4), (4, 3)), ((4, 3), (3, 3), (2, 3)),
    ((2, 3), (1, 3), (0, 3))]

-- A sequence of 31 jumps that ends with a single peg at `(6, 3)`.
private def solutionSouth : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  [((1, 3), (2, 3), (3, 3)), ((2, 1), (2, 2), (2, 3)), ((0, 2), (1, 2), (2, 2)),
    ((0, 4), (0, 3), (0, 2)), ((2, 3), (2, 2), (2, 1)), ((2, 0), (2, 1), (2, 2)),
    ((2, 4), (1, 4), (0, 4)), ((2, 6), (2, 5), (2, 4)), ((3, 2), (2, 2), (1, 2)),
    ((0, 2), (1, 2), (2, 2)), ((3, 0), (3, 1), (3, 2)), ((3, 2), (2, 2), (1, 2)),
    ((3, 4), (3, 3), (3, 2)), ((3, 6), (3, 5), (3, 4)), ((3, 4), (2, 4), (1, 4)),
    ((0, 4), (1, 4), (2, 4)), ((4, 2), (3, 2), (2, 2)), ((1, 2), (2, 2), (3, 2)),
    ((4, 0), (4, 1), (4, 2)), ((4, 3), (4, 2), (4, 1)), ((5, 4), (4, 4), (3, 4)),
    ((4, 6), (4, 5), (4, 4)), ((6, 2), (5, 2), (4, 2)), ((3, 2), (4, 2), (5, 2)),
    ((6, 4), (6, 3), (6, 2)), ((6, 2), (5, 2), (4, 2)), ((4, 1), (4, 2), (4, 3)),
    ((4, 3), (4, 4), (4, 5)), ((2, 4), (3, 4), (4, 4)), ((4, 5), (4, 4), (4, 3)),
    ((4, 3), (5, 3), (6, 3))]

-- A sequence of 31 jumps that ends with a single peg at `(3, 6)`.
private def solutionEast : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  [((1, 3), (2, 3), (3, 3)), ((2, 1), (2, 2), (2, 3)), ((0, 2), (1, 2), (2, 2)),
    ((0, 4), (0, 3), (0, 2)), ((2, 3), (2, 2), (2, 1)), ((2, 0), (2, 1), (2, 2)),
    ((2, 5), (2, 4), (2, 3)), ((2, 2), (2, 3), (2, 4)), ((4, 0), (3, 0), (2, 0)),
    ((4, 1), (3, 1), (2, 1)), ((2, 0), (2, 1), (2, 2)), ((3, 2), (2, 2), (1, 2)),
    ((0, 2), (1, 2), (2, 2)), ((3, 4), (3, 3), (3, 2)), ((1, 4), (2, 4), (3, 4)),
    ((4, 3), (4, 2), (4, 1)), ((2, 2), (3, 2), (4, 2)), ((4, 1), (4, 2), (4, 3)),
    ((4, 4), (4, 3), (4, 2)), ((4, 6), (4, 5), (4, 4)), ((2, 6), (3, 6), (4, 6)),
    ((6, 3), (5, 3), (4, 3)), ((4, 3), (4, 2), (4, 1)), ((6, 2), (5, 2), (4, 2)),
    ((4, 1), (4, 2), (4, 3)), ((4, 3), (4, 4), (4, 5)), ((6, 4), (5, 4), (4, 4)),
    ((3, 4), (4, 4), (5, 4)), ((4, 6), (4, 5), (4, 4)), ((5, 4), (4, 4), (3, 4)),
    ((3, 4), (3, 5), (3, 6))]

/-- **On the English board, where a jump moves a peg over an adjacent peg, in a row or a column,
into an empty hole of the board and removes the peg jumped over, each of the five holes, the centre
and the $4$ holes three steps from it, is the place of a single last peg of some game from the board
without its centre.** For $p$ equal to $(3, 3)$, $(3, 0)$, $(0, 3)$, $(6, 3)$ or $(3, 6)$, the
position with a single peg at $p$ is reached by finitely many jumps, here $31$, from the English
board without its centre.

Source: in substance, E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your
Mathematical Plays*, vol. 4, 2nd ed., A K Peters (2004), chapter 23; derived here: the sequences of
jumps, found by a search. -/
theorem english_reach (p : ℕ × ℕ)
    (hp : p = (3, 3) ∨ p = (3, 0) ∨ p = (0, 3) ∨ p = (6, 3) ∨ p = (3, 6)) :
    Relation.ReflTransGen (JumpOn english) (english.erase (3, 3)) {p} := by
  have key : ∀ ms : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)),
      legal english (english.erase (3, 3)) ms = true →
        ms.foldl applyJump (english.erase (3, 3)) = {p} →
          Relation.ReflTransGen (JumpOn english) (english.erase (3, 3)) {p} := by
    intro ms hl he
    rw [← he]
    exact reach_of_legal english ms _ hl
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact key solution (by decide +kernel) (by decide +kernel)
  · exact key solutionWest (by decide +kernel) (by decide +kernel)
  · exact key solutionNorth (by decide +kernel) (by decide +kernel)
  · exact key solutionSouth (by decide +kernel) (by decide +kernel)
  · exact key solutionEast (by decide +kernel) (by decide +kernel)

end Cslib.Planning.PegSolitaireFinish
