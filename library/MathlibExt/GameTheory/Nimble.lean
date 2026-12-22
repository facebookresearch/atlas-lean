/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Multiset.Fold
public import Mathlib.Data.Multiset.FinsetOps
public import Mathlib.Data.Finset.Fold
public import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.GameTheory.SpragueGrundyValues
import MathlibExt.GameTheory.SpragueGrundyZero
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Tactic

/-!
# Nimble: coins sharing slots

**The odd-occupancy xor is the full nimber.**
For any finite row of slots and any finite multiset of coins on it, a turn moves a single
coin any positive distance to the left, regardless of intervening coins or occupancy at the
destination. Under normal play the nimber is the xor of the zero-based indices of the slots
with an odd number of coins. In particular this xor vanishes precisely at losing positions.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.3, p. 32, asks which starting boards lose.
The occupancy formula, its extension to full nimbers, and the winning moves are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Nimble

open Finset Multiset MetaMathlibExt MetaMathlibExt.SpragueGrundy

variable {n : ℕ}

/-- **Move one coin to a lower slot.**
On a row of natural length $n$ with slots $0\le i<n$, the initial board $S$ is a finite
multiset of occupied indices: each coin contributes one occurrence. From a board $T$ one may
replace one occurrence of $i$ by $j$ for any $j<i$, even if $j$ is already occupied. The
player without a move loses. When $n=0$ only the empty multiset exists.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.3, p. 32, describes the rules and asks for the
losing boards; the multiset game and empty-row extension are defined here. -/
abbrev game (S : Multiset (Fin n)) : ImpartialGame where
  Pos := Multiset (Fin n)
  eqDec := inferInstance
  moves T := T.toFinset.biUnion fun i => (Finset.Iio i).image fun j => j ::ₘ T.erase i
  rank T := (T.map Fin.val).sum
  rank_lt := by
    intro T U h
    obtain ⟨i, hi, h'⟩ := mem_biUnion.mp h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h'
    have eq := congrArg (fun t : Multiset (Fin n) => (t.map Fin.val).sum)
      (cons_erase (Multiset.mem_toFinset.mp hi))
    simp only [Multiset.map_cons, Multiset.sum_cons] at eq ⊢
    have lt : j < i := Finset.mem_Iio.mp hj
    rw [← eq]; exact Nat.add_lt_add_right lt _
  start := S

private abbrev move (s t : Multiset (Fin n)) := t ∈ (game s).moves s

/-- **A legal follower differs in one occurrence.**
For a row of any natural length and two finite multisets $S,T$ of slot indices, $T$ is an
option from $S$ exactly when deleting a coin from some $i$ in $S$ and a coin from some $j<i$
in $T$ leaves identical multisets. No vacancy condition is imposed on $j$ in $S$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.3, p. 32, for the move rule; the exact
multiset characterization is proved here. -/
theorem mem_moves_iff {s t : Multiset (Fin n)} : t ∈ (game s).moves s ↔
    ∃ (i j : Fin n) (r : Multiset (Fin n)), j < i ∧ s = i ::ₘ r ∧ t = j ::ₘ r := by
  constructor
  · intro h
    change t ∈ s.toFinset.biUnion (fun i => (Finset.Iio i).image fun j => j ::ₘ s.erase i) at h
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp h
    have hmem : i ∈ s := Multiset.mem_toFinset.mp hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    exact ⟨i, j, _, Finset.mem_Iio.mp hj, (Multiset.cons_erase hmem).symm, rfl⟩
  · rintro ⟨i, j, r, lt, rfl, rfl⟩
    exact mem_biUnion.mpr ⟨i, by simp, mem_image.mpr ⟨j, Finset.mem_Iio.mpr lt, by simp⟩⟩

/-- **Xor of the odd-occupancy slots.**
For a natural number $n$ of slots and a finite multiset $S$ of coin locations, combine by
bitwise exclusive or the indices $i$ whose multiplicity in $S$ is odd. Each such index is
included once, even when it carries several coins; the empty xor is zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.3, p. 32, poses the outcome question; this
occupancy statistic is defined here for its solution. -/
def oddXor (s : Multiset (Fin n)) : ℕ :=
  ((univ : Finset (Fin n)).filter fun i => s.count i % 2 = 1).fold ((· ^^^ ·) : ℕ → ℕ → ℕ) 0 Fin.val

private abbrev supportOdd (s : Multiset (Fin n)) :=
  (univ : Finset (Fin n)).filter fun i => s.count i % 2 = 1

private theorem cons_xor (i : Fin n) (s : Multiset (Fin n)) :
    oddXor (i ::ₘ s) = i.val ^^^ oddXor s := by
  by_cases odd : s.count i % 2 = 1
  · have h : i ∈ supportOdd s := by simp [supportOdd, odd]
    have eq : supportOdd (i ::ₘ s) = (supportOdd s).erase i := by
      ext j; by_cases e : j = i
      · subst j; simp [supportOdd, count_cons_self]; omega
      · simp [supportOdd, e, count_cons_of_ne e]
    have back : oddXor s =
        i.val ^^^ ((supportOdd s).erase i).fold ((· ^^^ ·) : ℕ → ℕ → ℕ) 0 Fin.val := by
      change (supportOdd s).fold _ _ _ = _
      conv_lhs => rw [← insert_erase h]
      rw [fold_insert (Finset.notMem_erase i _)]
    change (supportOdd (i ::ₘ s)).fold _ _ _ = _
    rw [eq, back, Nat.xor_xor_cancel_left]
  · have h : i ∉ supportOdd s := by simp [supportOdd, odd]
    have eq : supportOdd (i ::ₘ s) = insert i (supportOdd s) := by
      ext j; by_cases e : j = i
      · subst j; simp [supportOdd, count_cons_self]; omega
      · simp [supportOdd, e, count_cons_of_ne e]
    change (supportOdd (i ::ₘ s)).fold _ _ _ = _
    rw [eq, fold_insert h]; rfl

-- For a requested smaller nimber, either the newly adjoined coin can reach it, or a
-- suitable replacement of a coin in the remaining multiset can reach it.
private theorem reach (s : Multiset (Fin n)) (g : ℕ) (hg : g < oddXor s) :
    ∃ t, move s t ∧ oddXor t = g := by
  induction s using Multiset.induction_on generalizing g with
  | empty => simp [oddXor] at hg
  | cons i s ih =>
    rw [cons_xor] at hg
    rcases Nat.lt_xor_cases hg with left | right
    · let j : Fin n := ⟨g ^^^ oddXor s, left.trans i.isLt⟩
      exact ⟨j ::ₘ s, mem_moves_iff.mpr ⟨i, j, s, left, rfl, rfl⟩, by
        rw [cons_xor]; exact Nat.xor_xor_cancel_right ..⟩
    · obtain ⟨u, hm, eq⟩ := ih _ right
      obtain ⟨a, b, r, lt, he, hu⟩ := mem_moves_iff.mp hm
      refine ⟨i ::ₘ u, mem_moves_iff.mpr ⟨a, b, i ::ₘ r, lt, ?_, ?_⟩, ?_⟩
      · rw [he, Multiset.cons_swap]
      · rw [hu, Multiset.cons_swap]
      · rw [cons_xor, eq, Nat.xor_comm g, Nat.xor_xor_cancel_left]

private theorem avoids {s t : Multiset (Fin n)} (hm : move s t) : oddXor t ≠ oddXor s := by
  obtain ⟨i, j, r, lt, rfl, rfl⟩ := mem_moves_iff.mp hm
  rw [cons_xor, cons_xor]
  intro eq
  have e := congrArg (· ^^^ oddXor r) eq
  simp only [Nat.xor_xor_cancel_right] at e
  exact lt.ne (Fin.ext e)

/-- **Full nimber from slot multiplicities.**
For any finite multiset $S$ of coins on $n$ slots, with $n$ any natural number, the normal-play
position is equivalent in every disjunctive sum to a single Nim heap of size equal to the xor
of all indices occupied an odd number of times. This includes zero coins and any number of
coins already at slot zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.3, p. 32, asks only for the losing positions;
the full nimber formula and its mex proof are derived here. -/
theorem nimber_eq_oddXor (s : Multiset (Fin n)) :
    SpragueGrundy.Equiv (game s) (nimHeap (oddXor s)) := by
  induction s using (measure (fun t : Multiset (Fin n) => (t.map Fin.val).sum)).wf.induction with
  | h s ih =>
    obtain ⟨v, hv⟩ := sprague_grundy (game s)
    suffices v = oddXor s by rwa [← this]
    obtain ⟨avoid, lower⟩ := spragueGrundyValue_eq_mex_options (game s) v hv
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · obtain ⟨t, hm, eq⟩ := reach s v lt
      exact avoid t hm (eq ▸ ih t ((game s).rank_lt s t hm))
    · obtain ⟨t, hm, eq⟩ := lower (oddXor s) gt
      exact avoids hm ((equiv_nimHeap_iff_eq_of_equiv_nimHeap (ih t ((game s).rank_lt s t hm)) _).mp
        eq).symm

/-- **Losing boards in Nimble.**
Let $n$ be any natural number and $S$ any finite multiset of its slot indices. The first
player loses under optimal normal play exactly when the xor of the indices occurring with
odd multiplicity is zero. Two coins in the same slot cancel in this test, not in the rules:
either may still be moved if that slot is not zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.3, p. 32, asks for this classification; the
odd-occupancy criterion is proved here. -/
theorem losing_iff (s : Multiset (Fin n)) : IsP (game s) s ↔ oddXor s = 0 :=
  isP_start_iff_of_equiv_nimHeap _ _ (nimber_eq_oddXor s)

/-- **A winning single-coin transfer.**
For any natural row length and finite multiset $S$ of slot indices, let $X$ be the xor of
its odd-occupancy indices. If $X\ne0$, some occupied index $i$ has $j=i\oplus X<i$.
Moving one coin from $i$ to $j$ is legal and leaves a losing board, even if $j$ was already
occupied. All other coins, including any other occurrences of $i$, stay in place.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.3, p. 32, poses the game and the outcome
question. The explicit xor transfer and its guarantee are proved here. -/
theorem winning_transfer (s : Multiset (Fin n)) (hs : oddXor s ≠ 0) :
    ∃ i ∈ s, ∃ j : Fin n, j.val = i.val ^^^ oddXor s ∧ j < i ∧
      (j ::ₘ s.erase i) ∈ (game s).moves s ∧ IsP (game (j ::ₘ s.erase i)) (j ::ₘ s.erase i) := by
  obtain ⟨t, hm, eq⟩ := reach s 0 (Nat.pos_of_ne_zero hs)
  obtain ⟨i, j, r, lt, rfl, rfl⟩ := mem_moves_iff.mp hm
  refine ⟨i, by simp, j, ?_, lt, by simpa only [erase_cons_head] using hm, ?_⟩
  · rw [cons_xor, Nat.xor_xor_cancel_left]
    exact Nat.xor_eq_zero_iff.mp (cons_xor j r ▸ eq)
  · exact (congrArg (fun u : Multiset (Fin n) => IsP (game u) u)
      (show j ::ₘ (i ::ₘ r).erase i = j ::ₘ r by rw [erase_cons_head])).mpr ((losing_iff _).mpr eq)

end MathlibExt.GameTheory.Nimble
