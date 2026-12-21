/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.OfFn
public import MathlibExt.GameTheory.BoutonNim
import Mathlib.Tactic

/-!
# Up-and-Down Rooks

**A finite winning strategy on a board that admits cycles.**
In each column two opposing rooks may approach or retreat but never pass. Whichever player
can move to a zero xor of the intervening gaps can force a finite win, even against a player
who keeps retreating. On the standard opening board the second player has such a strategy.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, asks for an eight-by-eight opening strategy
using Nim; §1.1.2, Theorem 1.1.12, pp. 17–18, concerns ordinary Nim. The general gap-xor
criterion, finite winning strategy and opening outcome for this rook game are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.UpDownRooks

open Finset

/-- **One column from the mover's end.**
Three natural numbers count the empty cells behind the mover's rook, between the rooks and
behind the opponent's rook, respectively. Thus a column has height $b+g+f+2$, the two rooks
occupy different cells, and neither has crossed the other.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, for the standard board's rook rules.
The three-count encoding for columns of arbitrary finite height is defined here. -/
@[ext] structure Column where
  back : ℕ
  gap : ℕ
  far : ℕ
  deriving DecidableEq, Repr

variable {k : ℕ}

/-- **Change one gap and hand the turn to the opponent.**
On a board of $k$ columns, a natural $k$, take column $i$ and a natural target gap $y$. If
its old counts are $(b,g,f)$, the legal range is $0\le y\le b+g$ with $y\ne g$. The mover
relocates its rook while the other rook stays put. From the next player's perspective the
new counts are $(f,y,\max(b+g-y,0))$. All other columns simply reverse perspective. The
formula is total but only targets in the legal range are moves.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, for the standard board's rook rules. The
turn reversal, gap update and legal range on arbitrary finite columns are defined here. -/
def step (p : Fin k → Column) (i : Fin k) (y : ℕ) (j : Fin k) : Column :=
  let z := Function.update (fun t => (p t).gap) i y j
  ⟨(p j).far, z, (p j).back + (p j).gap - z⟩

/-- **A legal rook move in either direction.**
For a natural number $k$ of columns and ordered boards $P,Q$ with one rook per side in each
column, $P$ can move to $Q$ when the mover changes one gap $g$ to an integer $y$ between
zero and $b+g$, inclusive, distinct from $g$; $b$ counts its retreat space. The board $Q$ is
viewed from the new mover's end. Both advancing and retreating moves are included.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, for the standard board's rook rules. The
coordinate relation describing both directions for any finite collection of columns is
defined here. -/
def Move (p q : Fin k → Column) : Prop :=
  ∃ i y, y ≤ (p i).back + (p i).gap ∧ y ≠ (p i).gap ∧ q = step p i y

/-- **A gap move in physical row coordinates.**
Let $P,Q$ be boards on the same natural number of columns, with $Q$ viewed from the next
player's end. A legal move changes the mover's row in exactly one column and preserves every
opposing row and every column height. In coordinates, the old mover's distances from its
home edge are $P_j.b$ before and $Q_j.f$ after; the other rook's distances from its own
edge are $P_j.f$ before and $Q_j.b$ after. The sum of the gap and the old mover's home
margin is unchanged in every column, so the occupied rows stay distinct and in order.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, describes physical moves on the standard
board. The equivalence with the coordinate move on general finite boards is proved here. -/
theorem move_iff_rows (p q : Fin k → Column) : Move p q ↔
    ∃ i, (q i).far ≠ (p i).back ∧ ∀ j, (q j).back = (p j).far ∧
      (q j).gap + (q j).far = (p j).back + (p j).gap ∧ (j ≠ i → (q j).far = (p j).back) := by
  constructor
  · rintro ⟨i, y, le, ne, rfl⟩
    refine ⟨i, by simp only [step, Function.update_self]; omega, fun j => ?_⟩
    by_cases h : j = i
    · subst j; simp [step]; omega
    · simp [step, Function.update_of_ne h, Nat.add_comm]
  · rintro ⟨i, ne, all⟩
    obtain ⟨_, total, _⟩ := all i
    refine ⟨i, (q i).gap, by omega, by omega, ?_⟩
    funext j
    obtain ⟨back, eq, unchanged⟩ := all j
    have g : (Function.update (fun t => (p t).gap) i (q i).gap) j = (q j).gap := by
      by_cases h : j = i
      · simp [h]
      · rw [Function.update_of_ne h]; have := unchanged h; omega
    apply Column.ext
    · exact back
    · exact g.symm
    · simp only [step, g]; omega

/-- **Forcing a win in finitely many turns.**
For a board of $k$ columns with natural space counts, the player about to move can force a
finite win if it has a legal move such that, after every legal reply, it can again force a
finite win. This is an inductive condition: an infinite repetition is not a victory. A
move leaving the opponent stuck needs no further witnesses; a stuck mover cannot win.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, asks for an optimal standard-board strategy
despite possible cycles. The inductive finite-win condition for general boards is defined here. -/
inductive Wins : (Fin k → Column) → Prop
  | play {p q : Fin k → Column} (move : Move p q) (reply : ∀ r, Move q r → Wins r) : Wins p

/-- **Nim-sum of the open gaps.**
For any natural $k$ and board of $k$ columns, take the bitwise xor of the numbers of empty
squares strictly between the two rooks in each column. The empty xor is zero. The spaces
behind the rooks do not enter this statistic.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, suggests using eight Nim piles; §1.1.2
defines the Nim-sum. The particular xor statistic on arbitrary finite rook boards is
defined here. -/
def gapXor (p : Fin k → Column) : ℕ := (List.ofFn fun j => (p j).gap).foldl Nat.xor 0

private abbrev nim (f : Fin k → ℕ) := (List.ofFn f).foldl Nat.xor 0

private theorem updated (f : Fin k → ℕ) (i : Fin k) (y : ℕ) :
    List.ofFn (Function.update f i y) = (List.ofFn f).set i.val y := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_ofFn, List.getElem_set, List.getElem_ofFn]
  split <;> rename_i h
  · subst j; simp
  · rw [Function.update_of_ne (by rintro eq; exact h (congrArg Fin.val eq).symm)]

private theorem decrease_zero {f : Fin k → ℕ} (h : nim f = 0) (i : Fin k) {y : ℕ}
    (hy : y < f i) : nim (Function.update f i y) ≠ 0 := by
  have H := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions (List.ofFn f)).1 h
  let j : Fin (List.ofFn f).length := ⟨i.val, by simp⟩
  have e : (List.ofFn f).get j = f i := by simp [j, List.get_eq_getElem]
  simpa only [nim, updated] using H j y (e ▸ hy)

private theorem change_zero {f : Fin k → ℕ} (h : nim f = 0) (i : Fin k) {y : ℕ}
    (hy : y ≠ f i) : nim (Function.update f i y) ≠ 0 := by
  rcases lt_or_gt_of_ne hy with lt | gt
  · exact decrease_zero h i lt
  · intro hn
    have back := decrease_zero hn i (y := f i) (by simpa using gt)
    have restore : Function.update (Function.update f i y) i (f i) = f := by
      funext j; by_cases hj : j = i <;> simp [Function.update, hj]
    rw [restore] at back; exact back h

private theorem winning_cut {f : Fin k → ℕ} (h : nim f ≠ 0) :
    ∃ i y, y < f i ∧ nim (Function.update f i y) = 0 := by
  obtain ⟨j, y, hy, hz⟩ := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions (List.ofFn f)).2 h
  let i : Fin k := ⟨j.val, by simpa using j.isLt⟩
  refine ⟨i, y, ?_, ?_⟩
  · simpa [i, List.get_eq_getElem] using hy
  · simpa only [nim, updated] using hz

private theorem leaves_zero {p q : Fin k → Column} (h : gapXor p = 0) (m : Move p q) :
    gapXor q ≠ 0 := by
  obtain ⟨i, y, _, ne, rfl⟩ := m
  exact change_zero h i ne

-- The distance the same player can still advance, measured all the way to the opposite
-- edge (not just to its opponent), is unaffected by an opposing move.
private def budget (p : Fin k → Column) := ∑ j, ((p j).gap + (p j).far)

private theorem reply_budget {q r : Fin k → Column} (m : Move q r) :
    budget r = ∑ j, ((q j).gap + (q j).back) := by
  obtain ⟨i, y, le, _, rfl⟩ := m
  apply sum_congr rfl; intro j _
  by_cases h : j = i
  · subst j; simp [step]; omega
  · simp [step, Function.update_of_ne h, Nat.add_comm]

private theorem advance_budget (p : Fin k → Column) (i : Fin k) {y : ℕ} (lt : y < (p i).gap)
    (r : Fin k → Column) (m : Move (step p i y) r) : budget r < budget p := by
  rw [reply_budget m]; apply sum_lt_sum _ ⟨i, mem_univ _, ?_⟩
  · intro j _; by_cases h : j = i
    · subst j; simp [step]; omega
    · simp [step, Function.update_of_ne h]
  · simp [step]; omega

private theorem force_nonzero (p : Fin k → Column) (h : gapXor p ≠ 0) : Wins p := by
  induction p using (measure (fun p : Fin k → Column => budget p)).wf.induction with
  | h p ih =>
    obtain ⟨i, y, lt, zero⟩ := winning_cut h
    have m : Move p (step p i y) := ⟨i, y, by omega, lt.ne, rfl⟩
    apply Wins.play m
    intro r mr
    exact ih r (advance_budget p i lt r mr) (leaves_zero (p := step p i y) zero mr)

private theorem incompatible {p : Fin k → Column} (h : Wins p) :
    ¬ ∀ q, Move p q → Wins q := by
  induction h with
  | play move reply ih =>
    intro H
    obtain ⟨_, respond⟩ := H _ move
    exact ih _ ‹Move _ _› respond

/-- **Winner of Up-and-Down Rooks from any position.**
Let $k$ be a natural number. Each of its $k$ finite columns contains one rook for each
player, in their original order, and any natural amounts of free space behind and between
them. The mover can force a finite normal-play win exactly when the xor of the intervening
gaps is nonzero. At xor zero, every legal move gives the opponent a finite winning strategy,
so the second player wins even though retreats are legal. This includes zero columns.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, asks for the standard opening strategy.
The xor criterion for every position on arbitrary finite columns, including termination
against all legal retreats, is proved here. -/
theorem winning_iff (p : Fin k → Column) :
    (Wins p ↔ gapXor p ≠ 0) ∧ (gapXor p = 0 ↔ ∀ q, Move p q → Wins q) := by
  have second (z : gapXor p = 0) := fun q m => force_nonzero q (leaves_zero z m)
  constructor
  · exact ⟨fun h z => incompatible h (second z), force_nonzero p⟩
  · exact ⟨second, fun h => by by_contra ne; exact incompatible (force_nonzero p ne) h⟩

/-- **An advancing move that wins against every reply.**
Let $P$ have any natural number $k$ of columns with natural space counts. If the gap xor is
nonzero, the mover can advance in some column, reducing its gap to a smaller natural $y$ and
leaving xor zero. After any legal reply the mover again has nonzero xor and can force a win.
Moreover, the sum, over columns, of the mover's gap plus the space behind the opposing rook
is strictly smaller than before the two turns. This comparison uses the same player's view
at its two successive turns, including when the opponent retreats.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, asks for a strategy using Nim on the
standard board. The general advancing strategy, decreasing two-turn bound and finite-win
guarantee are proved here. -/
theorem winning_advance (p : Fin k → Column) (h : gapXor p ≠ 0) :
    ∃ i y, y < (p i).gap ∧ Move p (step p i y) ∧ gapXor (step p i y) = 0 ∧
      ∀ r, Move (step p i y) r → gapXor r ≠ 0 ∧ Wins r ∧
        (∑ j, ((r j).gap + (r j).far)) < ∑ j, ((p j).gap + (p j).far) := by
  obtain ⟨i, y, lt, z⟩ := winning_cut h
  have hz : gapXor (step p i y) = 0 := z
  refine ⟨i, y, lt, ⟨i, y, by omega, lt.ne, rfl⟩, hz, fun r hr => ?_⟩
  have nonzero := leaves_zero hz hr
  exact ⟨nonzero, force_nonzero r nonzero, advance_budget p i lt r hr⟩

/-- **The second player wins the eight-column opening.**
On the ordinary eight-by-eight board with a rook at either end of each column, every legal
first move leaves a position from which the other player can force a finite normal-play win.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, asks for a strategy on this board. The
second-player outcome and its finite-win guarantee are proved here. -/
theorem standard_opening : ∀ q, Move (fun _ : Fin 8 => ⟨0, 6, 0⟩) q → Wins q :=
  (winning_iff _).2.mp (by decide)

end MathlibExt.GameTheory.UpDownRooks
