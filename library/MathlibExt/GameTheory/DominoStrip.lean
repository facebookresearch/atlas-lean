/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-!
# Domino placement on a strip

**A central opening wins on every nonempty even strip.**
On a row of $2k$ free cells with $k>0$, covering the middle pair leaves a losing position.
The second mover's placements can then be answered by reflection. On an eleven-cell row
there are four winning openings, counting a placement and its reflection separately.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8(a,b), p. 33. The exercise asks for an opening
at eleven and a win at positive even lengths; the strategy and opening list are proved here.
-/

public section

namespace MathlibExt.GameTheory.DominoStrip

open Finset

/-- **Cover the adjacent cells beginning at a specified index.**
For a finite set $S$ of free natural-number cell indices and natural $i$, remove $i$ and
$i+1$ from $S$. This formula represents a placement when both cells are available and belong
to the board; on an illegal input it merely deletes whichever of the two indices occur.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8, p. 33, for strip placements; the set encoding
is defined here. -/
@[expose] def cover (S : Finset ℕ) (i : ℕ) := (S.erase i).erase (i + 1)

/-- **Legal moves on a partially occupied strip.**
For a natural length $n$ and a finite set $S$ of free cell indices, a natural $i$ is a legal
start if both $i$ and $i+1$ belong to $S$ and $i+1<n$. Cells are numbered from zero. Therefore
even if $S$ contains numbers outside the strip, these cannot be used in a placement.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8, p. 33, for adjacency and nonoverlap; this
finite-board encoding is defined here. -/
@[expose] def legal (n : ℕ) (S : Finset ℕ) (i : ℕ) : Prop := i + 1 < n ∧ i ∈ S ∧ i + 1 ∈ S

instance (n : ℕ) (S : Finset ℕ) (i : ℕ) : Decidable (legal n S i) := by
  unfold legal; infer_instance

private def starts (n : ℕ) (S : Finset ℕ) := (List.range n).filter (fun i => decide (legal n S i))

private theorem mem_starts {n i : ℕ} {S : Finset ℕ} : i ∈ starts n S ↔ legal n S i := by
  simp only [starts, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => lt_trans (Nat.lt_succ_self _) h.1

private theorem decrease {n i : ℕ} {S : Finset ℕ} (h : legal n S i) : (cover S i).card < S.card :=
  (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem h.2.1)

-- A primitive-recursive evaluator, with enough turns for all legal placements. At depth
-- zero no turns are left. The recursion theorem below discharges the finite-depth bound.
private def eval (n : ℕ) : ℕ → Finset ℕ → Bool
  | 0, _ => true
  | t + 1, S => (starts n S).all fun i => !(eval n t (cover S i))

/-- **Normal-play losing positions of the domino game.**
For any natural row length $n$ and any finite set $S$ of free natural indices, the mover
loses if every legal placement leaves a winning turn for the opponent. With no legal move
the mover loses. Only indices below $n$ can be used. Evaluation stops after at most $|S|$
turns, since each placement consumes two previously free cells.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8, p. 33, for the normal-play rule; the finite
evaluator and its depth bound are derived here. -/
def loses (n : ℕ) (S : Finset ℕ) : Bool := eval n S.card S

private theorem stable (n t : ℕ) (S : Finset ℕ) (h : S.card ≤ t) :
    eval n t S = eval n (t + 1) S := by
  induction t generalizing S with
  | zero =>
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [eval, starts, legal]
  | succ t ih =>
    change (starts n S).all (fun i => !eval n t (cover S i)) =
      (starts n S).all (fun i => !eval n (t + 1) (cover S i))
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact forall_congr' fun i => forall_congr' fun hi => by
      rw [ih _ (by have := decrease (mem_starts.mp hi); omega)]

private theorem enough (n : ℕ) {S : Finset ℕ} {t : ℕ} (h : S.card ≤ t) :
    eval n t S = loses n S := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (stable n t S ht).symm.trans ih

/-- **Recursion over exactly the legal placements.**
Given a strip of natural length $n$ and finite free set $S$, the mover loses if and only if
for each legal start $i$, the position obtained by covering $i,i+1$ does not lose for the
next player. This equivalence includes the empty strip and any terminal free set.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8, p. 33, for the last-move rule; the recursion
for this encoding is proved here. -/
theorem loses_iff (n : ℕ) (S : Finset ℕ) : loses n S = true ↔
    ∀ i, legal n S i → loses n (cover S i) ≠ true := by
  change eval n S.card S = true ↔ _
  rw [stable n _ _ le_rfl]; simp only [eval, List.all_eq_true, Bool.not_eq_true']
  constructor <;> intro H i hi
  · have := H i (mem_starts.mpr hi)
    simpa only [Bool.not_eq_true, enough n (decrease hi).le] using this
  · have m := mem_starts.mp hi
    simpa [enough n (decrease m).le] using H i m

private def Balanced (k : ℕ) (S : Finset ℕ) : Prop :=
  k - 1 ∉ S ∧ ∀ x < 2 * k, x ∈ S ↔ 2 * k - 1 - x ∈ S

private theorem reflect_reply {k : ℕ} (hk : 0 < k) {S : Finset ℕ} (sym : Balanced k S)
    {i : ℕ} (hi : legal (2 * k) S i) :
    let j := 2 * k - 2 - i
    legal (2 * k) (cover S i) j ∧ Balanced k (cover (cover S i) j) := by
  let j := 2 * k - 2 - i
  change legal _ _ j ∧ Balanced k (cover (cover S i) j)
  obtain ⟨hole, sym⟩ := sym
  obtain ⟨fit, left, right⟩ := hi
  have neq : i ≠ k - 1 := fun h => hole (h ▸ left)
  have l : j ∈ S := by
    simpa only [show 2 * k - 1 - (i + 1) = j by dsimp [j]; omega] using (sym _ fit).mp right
  have r : j + 1 ∈ S := by
    simpa only [show 2 * k - 1 - i = j + 1 by dsimp [j]; omega] using (sym i (by omega)).mp left
  have le : i < j → i + 1 < j := by dsimp [j]; omega
  have ge : j ≤ i → j + 1 < i := by dsimp [j]; omega
  have sum : j + i + 2 = 2 * k := by dsimp [j]; omega
  constructor
  · refine ⟨by omega, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, l⟩⟩, ?_⟩
    exact mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, r⟩⟩
  · constructor
    · intro h
      exact hole (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h))))
    · intro x hx
      simp only [cover, mem_erase]
      rw [sym x hx]
      constructor <;> rintro ⟨h₁, h₂, h₃, h₄, hm⟩ <;>
        exact ⟨by omega, by omega, by omega, by omega, hm⟩

private theorem balanced_loses {k : ℕ} (hk : 0 < k) (S : Finset ℕ) (h : Balanced k S) :
    loses (2 * k) S = true := by
  induction S using (measure (fun s : Finset ℕ => s.card)).wf.induction with
  | h S ih =>
    rw [loses_iff]; intro i hi hwin
    obtain ⟨reply, next⟩ := reflect_reply hk h hi
    have small := (decrease reply).trans (decrease hi)
    exact (loses_iff ..).mp hwin _ reply (ih _ small next)

/-- **The middle domino wins on a positive even strip.**
For every positive natural $k$, start with all $2k$ cells free, numbered from zero. The
placement starting at $k-1$ is legal and leaves a losing normal-play turn for the opponent.
Thus the opening player can force a win, even when the opponent changes which side it plays.
Here $k-1$ in natural arithmetic denotes $\max(k-1,0)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8(b), p. 33, asks for a winning strategy on even
strips; the central choice and reflection proof are supplied here. -/
theorem middle_wins (k : ℕ) (hk : 0 < k) :
    legal (2 * k) (range (2 * k)) (k - 1) ∧
      loses (2 * k) (cover (range (2 * k)) (k - 1)) = true := by
  constructor
  · simp [legal]; omega
  · apply balanced_loses hk
    unfold Balanced cover
    simp only [mem_erase, mem_range]; constructor <;> intros <;> omega

/-- **A legal reflected reply after the middle has been blocked.**
Let $k>0$ be a natural number. On a strip of $2k$ cells let $S$ be a finite free set,
invariant inside the strip under $x\mapsto 2k-1-x$, with $k-1$ blocked. If a legal domino
starts at $i$, its reflected start $j=2k-2-i$ is legal immediately afterwards. After the two
placements $k-1$ is still blocked and the remaining cells are again reflection invariant.
Indices start at zero; a natural difference $a-b$ denotes $\max(a-b,0)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8(b), p. 33, asks for an even-strip win.
The reply formula and its invariant for intermediate positions are proved here. -/
theorem mirror_reply {k i : ℕ} (hk : 0 < k) {S : Finset ℕ} (blocked : k - 1 ∉ S)
    (sym : ∀ x < 2 * k, x ∈ S ↔ 2 * k - 1 - x ∈ S) (hi : legal (2 * k) S i) :
    let j := 2 * k - 2 - i
    let T := cover (cover S i) j
    legal (2 * k) (cover S i) j ∧ k - 1 ∉ T ∧ ∀ x < 2 * k, x ∈ T ↔ 2 * k - 1 - x ∈ T :=
  reflect_reply hk ⟨blocked, sym⟩ hi

/-- **Winning first placements on eleven cells.**
On an initially empty eleven-cell strip, take any natural candidate starting index $i$,
numbering cells from zero. The placement is legal and leaves a losing turn for the opponent
exactly when $i$ is one of $0,2,7,9$. Both orientations of the strip are counted.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8(a), p. 33, asks where to play. The full list
and its verification by the game recurrence are derived here. -/
theorem eleven_winning_iff (i : ℕ) :
    legal 11 (range 11) i ∧ loses 11 (cover (range 11) i) = true ↔
      i ∈ ({0, 2, 7, 9} : Finset ℕ) := by
  by_cases bound : i < 10
  · interval_cases i <;> decide +kernel
  · have no : ¬ legal 11 (range 11) i := fun h => by have := h.1; omega
    simp only [no, false_and, false_iff, mem_insert, mem_singleton]; omega

end MathlibExt.GameTheory.DominoStrip
