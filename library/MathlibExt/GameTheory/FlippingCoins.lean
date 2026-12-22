/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Numbers and one-sided wins in Flipping Coins

**Flipping Coins is a number-valued partizan game.**
Every bit string of finite length has recursively separated Left and Right options in Conway's
game order. Left wins in either turn order from a positive even number of ones, or from a row
beginning with one and containing at least two ones. An all-zero row is terminal instead.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §3, Theorems 3.1–3.2; §1 explicitly requires a nonzero even count.
-/

public section

namespace MathlibExt.GameTheory.FlippingCoins

open Finset

variable {n : ℕ}

/-- **Left's legal options.**
For a natural row length $n$, a subset $S$ of the indices $0\le i<n$ records the ones
(the index type is empty for $n=0$). Left may reach a set $T$ by erasing any two distinct
members of $S$. Trailing zeros are inert and need not be trimmed.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §1, definition of the partizan rules. -/
@[expose] def LeftMove (s t : Finset (Fin n)) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ t = (s.erase i).erase j

/-- **Right's legal options.**
For any natural row length $n$, let $S,T$ be sets of one-indices in the row. Right can move
from $S$ to $T$ by replacing a one at $j$ by a one at any strictly earlier zero $i$. The
indices between them do not affect legality; exactly these two bits change.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §1, definition of the partizan rules. -/
@[expose] def RightMove (s t : Finset (Fin n)) : Prop :=
  ∃ j ∈ s, ∃ i : Fin n, i < j ∧ i ∉ s ∧ t = insert i (s.erase j)

private def mass (s : Finset (Fin n)) := ∑ i ∈ s, (i.val + 1)

private theorem left_lt {s t : Finset (Fin n)} (h : LeftMove s t) : mass t < mass s := by
  obtain ⟨i, hi, j, hj, ne, rfl⟩ := h
  have H := sum_erase_add s (fun a => a.val + 1) hi
  have K := sum_erase_add (s.erase i) (fun a => a.val + 1) (mem_erase.mpr ⟨ne.symm, hj⟩)
  unfold mass; omega

private theorem right_lt {s t : Finset (Fin n)} (h : RightMove s t) : mass t < mass s := by
  obtain ⟨j, hj, i, lt, hi, rfl⟩ := h
  have H := sum_erase_add s (fun a => a.val + 1) hj
  unfold mass; rw [sum_insert (fun hm => hi (mem_of_mem_erase hm))]; change i.val < j.val at lt
  omega

/-- **Conway comparison on finite coin rows.**
For any natural $n$ and rows $A,B$ of that length, $A\le B$ forbids both a Left option of
$A$ greater than or equal to $B$ and a Right option of $B$ less than or equal to $A$.
The comparisons on options use the same definition recursively. Strict inequality means
that this comparison holds in one direction but not the reverse.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §2, game comparison and numbers; comparison is implemented here on rows. -/
def GameLE (a b : Finset (Fin n)) : Prop :=
  (∀ l, ∀ _ : LeftMove a l, ¬ GameLE b l) ∧ (∀ r, ∀ _ : RightMove b r, ¬ GameLE r a)
termination_by mass a + mass b
decreasing_by
  · have := left_lt ‹LeftMove _ _›; omega
  · have := right_lt ‹RightMove _ _›; omega

private abbrev LTg (a b : Finset (Fin n)) := GameLE a b ∧ ¬ GameLE b a

private theorem refl (a : Finset (Fin n)) : GameLE a a := by
  rw [GameLE.eq_1]; constructor
  · intro l hl h; exact (GameLE.eq_1 .. ▸ h).1 l hl (refl l)
  · intro r hr h; exact (GameLE.eq_1 .. ▸ h).2 r hr (refl r)
termination_by mass a
decreasing_by all_goals first | apply left_lt; assumption | apply right_lt; assumption

private theorem trans {a b c : Finset (Fin n)} (ab : GameLE a b) (bc : GameLE b c) :
    GameLE a c := by
  rw [GameLE.eq_1]; constructor
  · intro l hl cl
    exact ((GameLE.eq_1 ..).mp ab).1 l hl (trans bc cl)
  · intro r hr ra
    exact ((GameLE.eq_1 ..).mp bc).2 r hr (trans ra ab)
termination_by mass a + mass b + mass c
decreasing_by
  · have := left_lt ‹LeftMove _ _›; omega
  · have := right_lt ‹RightMove _ _›; omega

private theorem lt_trans {a b c : Finset (Fin n)} (ab : LTg a b) (bc : LTg b c) : LTg a c :=
  ⟨trans ab.1 bc.1, fun ca => ab.2 (trans bc.1 ca)⟩

-- If the moved one is also one that Left erases, Left can erase its new location instead;
-- otherwise both moves survive and commute.
private theorem diamond {s l r : Finset (Fin n)} (hl : LeftMove s l) (hr : RightMove s r) :
    LeftMove r l ∨ ∃ z, RightMove l z ∧ LeftMove r z := by
  obtain ⟨a, ha, b, hb, ne, rfl⟩ := hl
  obtain ⟨j, hj, i, lt, hi, rfl⟩ := hr
  have ia : i ≠ a := fun eq => hi (eq ▸ ha)
  have ib : i ≠ b := fun eq => hi (eq ▸ hb)
  by_cases ja : j = a
  · subst j; left
    refine ⟨i, mem_insert_self .., b, mem_insert_of_mem (mem_erase.mpr ⟨ne.symm, hb⟩), ib, ?_⟩
    ext x; simp only [mem_insert, mem_erase]; grind
  by_cases jb : j = b
  · subst j; left
    refine ⟨a, mem_insert_of_mem (mem_erase.mpr ⟨ne, ha⟩), i, mem_insert_self .., ia.symm, ?_⟩
    ext x; simp only [mem_insert, mem_erase]; grind
  · right
    let z := insert i (((s.erase a).erase b).erase j)
    refine ⟨z, ⟨j, by simp [ja, jb, hj], i, lt,
      fun h => hi (mem_of_mem_erase (mem_of_mem_erase h)), rfl⟩,
      ⟨a, mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ja, ha⟩), b,
        mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm jb, hb⟩), ne, ?_⟩⟩
    ext x; simp only [z, mem_insert, mem_erase]; grind

/-- **The hereditary separated-option criterion.**
For a row $S$ of any finite length $n$, being a Conway number means that every option of
either player is itself a number and each Left option is strictly smaller, in the recursive
game order, than every Right option. An empty side produces no comparisons with that side.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §2, definition of a number, applied here to the actual move tree. -/
def IsNumber (s : Finset (Fin n)) : Prop :=
  (∀ l, ∀ _ : LeftMove s l, IsNumber l) ∧ (∀ r, ∀ _ : RightMove s r, IsNumber r) ∧
    ∀ l r, LeftMove s l → RightMove s r → GameLE l r ∧ ¬ GameLE r l
termination_by mass s
decreasing_by all_goals first | apply left_lt; assumption | apply right_lt; assumption

private theorem number_aux (s : Finset (Fin n)) : IsNumber s ∧
    (∀ l, LeftMove s l → LTg l s) ∧ ∀ r, RightMove s r → LTg s r := by
  have sep (l r) (hl : LeftMove s l) (hr : RightMove s r) : LTg l r := by
    rcases diamond hl hr with move | ⟨z, lz, rz⟩
    · exact (number_aux r).2.1 l move
    · exact lt_trans ((number_aux l).2.2 z lz) ((number_aux r).2.1 z rz)
  refine ⟨(IsNumber.eq_1 s).mpr ⟨fun l _ => (number_aux l).1, fun r _ => (number_aux r).1, sep⟩,
    fun l hl => ⟨?_, fun h => ((GameLE.eq_1 ..).mp h).1 l hl (refl l)⟩,
    fun r hr => ⟨?_, fun h => ((GameLE.eq_1 ..).mp h).2 r hr (refl r)⟩⟩
  · rw [GameLE.eq_1]; constructor
    · intro ll hll h
      exact ((GameLE.eq_1 ..).mp (trans h ((number_aux l).2.1 ll hll).1)).1 l hl (refl l)
    · exact fun r hr => (sep l r hl hr).2
  · rw [GameLE.eq_1]; constructor
    · exact fun l hl => (sep l r hl hr).2
    · intro rr hrr h
      exact ((GameLE.eq_1 ..).mp (trans ((number_aux r).2.2 rr hrr).1 h)).2 r hr (refl r)
termination_by mass s
decreasing_by all_goals first | apply left_lt; assumption | apply right_lt; assumption

/-- **All Flipping Coins positions are numbers.**
For every natural row length $n$ and every set $S$ of its one-indices, all followers are
numbers, and every Left option is strictly below every Right option under Conway comparison.
The assertion includes rows on which only one player can move and terminal rows.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §3, Theorem 3.2; the comparison inequalities are proved directly here. -/
theorem isNumber (s : Finset (Fin n)) : IsNumber s := (number_aux s).1

/-- **Every option lies strictly on its own side of the row.**
Let $S$ be a bit row of any natural length $n$ represented by its one-indices. Each legal
Left move leads to a row strictly below $S$, and each legal Right move leads to a row strictly
above $S$, in the recursive Conway order on rows of this length.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §§2–3, number property and Theorem 3.2; these bounds are proved here. -/
theorem option_bounds (s : Finset (Fin n)) :
    (∀ l, LeftMove s l → GameLE l s ∧ ¬ GameLE s l) ∧
      ∀ r, RightMove s r → GameLE s r ∧ ¬ GameLE r s := (number_aux s).2

/-- **Winning as Left under normal play.**
For a row $S$ of any natural length $n$, the Boolean flag is true when Left moves next and
false when Right moves next. Against the zero game (the empty set of ones), Left can win as
starter if $S\not\le0$, and as responder if $0\le S$. These predicates satisfy the legal-move
recursions: Left needs one winning choice, whereas all of Right's choices must be covered.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §§1–3, normal outcomes and comparison to zero. -/
def LeftWins (s : Finset (Fin n)) (leftToMove : Bool) :=
  if leftToMove then ¬ GameLE s ∅ else GameLE ∅ s

/-- **Turn-specific move test.**
For any natural length $n$ and row $S$, a winning Left turn requires some legal move to a
position Left wins as responder. Left wins on a Right turn precisely when she wins as starter
after every legal Right move. Thus if neither side has a move, the starter loses.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §§1–2, for the rules; the move tests for comparison to zero are proved here. -/
theorem leftWins_turns (s : Finset (Fin n)) :
    (LeftWins s true ↔ ∃ l, LeftMove s l ∧ LeftWins l false) ∧
    (LeftWins s false ↔ ∀ r, RightMove s r → LeftWins r true) := by
  classical
  have el (t : Finset (Fin n)) : ¬ LeftMove ∅ t := by simp [LeftMove]
  have er (t : Finset (Fin n)) : ¬ RightMove ∅ t := by simp [RightMove]
  constructor
  · change ¬ GameLE s ∅ ↔ ∃ l, LeftMove s l ∧ GameLE ∅ l
    rw [GameLE.eq_1]; simp [er]
  · change GameLE ∅ s ↔ ∀ r, RightMove s r → ¬ GameLE r ∅
    rw [GameLE.eq_1]; simp [el]

private def Safe (s : Finset (Fin n)) := s.card % 2 = 0 ∨ ∃ f ∈ s, f.val = 0

private theorem safe_left {s : Finset (Fin n)} (big : 2 ≤ s.card) (h : Safe s) :
    ∃ l, LeftMove s l ∧ Safe l := by
  by_cases even : s.card % 2 = 0
  · obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp big
    have a := card_erase_add_one hi
    have b := card_erase_add_one (mem_erase.mpr ⟨ne.symm, hj⟩ : j ∈ s.erase i)
    exact ⟨_, ⟨i, hi, j, hj, ne, rfl⟩, Or.inl (by omega)⟩
  · obtain ⟨f, hf, h0⟩ := h.resolve_left even
    have H := card_erase_add_one hf
    obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp (by omega : 1 < (s.erase f).card)
    refine ⟨_, ⟨i, mem_of_mem_erase hi, j, mem_of_mem_erase hj, ne, rfl⟩, Or.inr ⟨f, ?_, h0⟩⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, hf⟩⟩

private theorem safe_right {s r : Finset (Fin n)} (h : Safe s) (hr : RightMove s r) :
    2 ≤ r.card ∧ Safe r := by
  obtain ⟨j, hj, i, lt, hi, rfl⟩ := hr
  have size : (insert i (s.erase j)).card = s.card := by
    rw [card_insert_of_notMem (fun h => hi (mem_of_mem_erase h)), card_erase_add_one hj]
  rcases h with even | ⟨f, hf, h0⟩
  · have := card_pos.mpr ⟨_, hj⟩; exact ⟨by omega, Or.inl (by rwa [size])⟩
  · have ne : f ≠ j := by change i.val < j.val at lt; intro eq; subst j; omega
    have big := one_lt_card.mpr ⟨f, hf, j, hj, ne⟩
    exact ⟨by omega, Or.inr ⟨f, mem_insert_of_mem (mem_erase.mpr ⟨ne, hf⟩), h0⟩⟩

private theorem wins_aux (s : Finset (Fin n)) (h : Safe s) :
    LeftWins s false ∧ (2 ≤ s.card → LeftWins s true) := by
  induction s using (measure (fun s : Finset (Fin n) => mass s)).wf.induction with
  | h s ih =>
    refine ⟨(leftWins_turns s).2.mpr (fun r hr => ?_), fun big => ?_⟩
    · obtain ⟨big, safe⟩ := safe_right h hr
      exact (ih r (right_lt hr) safe).2 big
    · obtain ⟨l, hl, safe⟩ := safe_left big h
      exact (leftWins_turns s).1.mpr ⟨l, hl,(ih l (left_lt hl) safe).1⟩

/-- **Left wins in both turn orders under the count or first-bit condition.**
Let $n$ be any natural length and let $S$ record the ones of a row with at least two ones.
If their count is even, or the index zero belongs to $S$, Left can win both as starter and
as responder. This is sufficient, not a classification of the other odd-count positions.
In particular the all-zero row is excluded: neither player has a move there.

Source: A. Bonato, M. A. Huggan and R. J. Nowakowski,
[*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1
(25 February 2021), §3, Theorem 3.1, read with the positive even-count requirement in §1. -/
theorem left_wins_both (s : Finset (Fin n)) (hs : 2 ≤ s.card)
    (h : s.card % 2 = 0 ∨ ∃ f ∈ s, f.val = 0) : LeftWins s true ∧ LeftWins s false := by
  have H := wins_aux s h
  exact ⟨H.2 hs, H.1⟩

end MathlibExt.GameTheory.FlippingCoins
