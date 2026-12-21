/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.BoutonNim
public import MathlibExt.GameTheory.SpragueGrundy
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Global power-of-two Nim

The amount removed, not twice that amount, becomes the common cap for the next turn. The name
of the game does not restrict legal removals to powers of two. An absent initial restriction is
represented separately from a finite cap, including the finite cap zero.

Source: Urban Larsson and Simon Rubinstein-Salzedo, [*Global Fibonacci Nim*](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, Theorem 22 and Corollary 23, p. 12.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PowerOfTwoNim

open Finset MetaMathlibExt.SpragueGrundy

/-- **Board with one shared cap.**
A board consists of a finite list of natural heap sizes and one removal bound for the whole
list. A finite bound may be zero; the extra value $\infty$ means that the choice of heap and
amount is initially unrestricted apart from the contents of the chosen heap.

Source: Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, p. 12. -/
abbrev Board := List ℕ × WithTop ℕ

/-- **Legal single-heap reductions with a global cap.**
On a finite list of natural heap sizes with bound $r\in\mathbb N\cup\{\infty\}$, replace one
heap of size $x$ by a natural $y<x$ with $x-y\le r$. With `carry` true the next bound, on
all heaps, is $x-y$. With `carry` false it is infinity, giving ordinary Nim from an unrestricted
opening. The differences are ordinary nonnegative differences since $y<x$.

Source: Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, Theorem 22 and Corollary 23, p. 12. -/
def moves (carry : Bool) (b : Board) : Finset Board :=
  univ.biUnion fun i : Fin b.1.length =>
    ((range (b.1.get i)).filter fun y => ((b.1.get i - y : ℕ) : WithTop ℕ) ≤ b.2).image fun y =>
      (b.1.set i.val y, if carry then ((b.1.get i - y : ℕ) : WithTop ℕ) else ⊤)

private theorem options (carry : Bool) (b c : Board) : c ∈ moves carry b ↔
    ∃ (i : Fin b.1.length) (y : ℕ), y < b.1.get i ∧ ((b.1.get i - y : ℕ) : WithTop ℕ) ≤ b.2 ∧
      (b.1.set i.val y, if carry then ((b.1.get i - y : ℕ) : WithTop ℕ) else ⊤) = c := by
  constructor
  · intro h; obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    obtain ⟨y, hy, he⟩ := mem_image.mp hi
    exact ⟨i, y, mem_range.mp (mem_filter.mp hy).1, (mem_filter.mp hy).2, he⟩
  · rintro ⟨i, y, hy, hc, he⟩
    exact mem_biUnion.mpr ⟨i, mem_univ _,
      mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_range.mpr hy, hc⟩, he⟩⟩

private theorem token_drop (l : List ℕ) (i : Fin l.length) {y : ℕ} (hy : y < l.get i) :
    (l.set i.val y).sum < l.sum := by
  have h := List.sum_set l i.val (l.get i)
  rw [List.get_eq_getElem, List.set_getElem_self] at h
  rw [List.sum_set, h]; simp [i.isLt, List.get_eq_getElem] at hy ⊢; omega

/-- **Normal-play game on a finite heap list.**
Starting from a finite list of natural heap sizes and a finite or infinite common cap, players
alternate making a positive legal removal from one heap. A player with no move loses. In the
power-of-two variant (`carry` true) the removal becomes the next cap; in the comparison game
(`carry` false) every later turn is unrestricted. All plays terminate by strict token loss.

Source: Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, p. 12. -/
def game (carry : Bool) (b : Board) : ImpartialGame where
  Pos := Board
  eqDec := inferInstance
  moves := moves carry
  rank := fun c => c.1.sum
  rank_lt := by
    intro c z h
    obtain ⟨i, y, hy, _, rfl⟩ := (options carry c z).mp h
    exact token_drop _ i hy
  start := b

/-- **Least set-bit weight with infinity for zero.**
For a natural number $x$, take the least $2^j$ over the indices $j$ of ones in its binary
expansion. The empty minimum for $x=0$ is $\infty$. The weight is a power of two, not the
index of a bit.

Source: Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, definition before Theorem 22, p. 12. -/
def smallest (x : ℕ) : WithTop ℕ := x.bitIndices.toFinset.inf fun j => ((2 ^ j : ℕ) : WithTop ℕ)

/-- **Nim-sum of the heap list.**
For a finite list of natural heaps, combine their sizes by bitwise xor; an empty list has
nim-sum zero.

Source: Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, Theorem 22, p. 12. -/
def nimSum (l : List ℕ) := l.foldl Nat.xor 0

private theorem fold_acc (l : List ℕ) (v : ℕ) : l.foldl Nat.xor v = v ^^^ nimSum l := by
  let : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
  have h := List.foldl_assoc (op := Nat.xor) (l := l) (a₁ := v) (a₂ := 0)
  rw [show Nat.xor v 0 = v from Nat.xor_zero v] at h; exact h

private theorem xor_cons (x : ℕ) (l : List ℕ) : nimSum (x :: l) = x ^^^ nimSum l := by
  change l.foldl Nat.xor (Nat.xor 0 x) = _
  rw [show Nat.xor 0 x = x from Nat.zero_xor x]; exact fold_acc l x

-- Replacing one heap changes precisely the bits on which its old and new sizes disagree.
private theorem same_bit (l : List ℕ) (i : Fin l.length) (y j : ℕ) :
    ((nimSum (l.set i.val y)).testBit j = (nimSum l).testBit j) ↔
      y.testBit j = (l.get i).testBit j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x l ih =>
    cases i using Fin.cases with
    | zero => simp [xor_cons, Nat.testBit_xor]
    | succ z => simpa [xor_cons, Nat.testBit_xor] using ih z

private theorem heap_bit (l : List ℕ) (j : ℕ) (h : (nimSum l).testBit j = true) :
    ∃ i : Fin l.length, (l.get i).testBit j = true := by
  induction l with
  | nil => simp [nimSum] at h
  | cons x l ih =>
    by_cases hx : x.testBit j = true
    · exact ⟨0, hx⟩
    · rw [xor_cons, Nat.testBit_xor, Bool.eq_false_iff.mpr hx, Bool.false_xor] at h
      obtain ⟨i, hi⟩ := ih h
      exact ⟨i.succ, hi⟩

private abbrev Quiet (b : Board) :=
  ∀ j, (nimSum b.1).testBit j = true → ¬ ((2 ^ j : ℕ) : WithTop ℕ) ≤ b.2

private theorem breaks {b c : Board} (hb : Quiet b) (hm : c ∈ moves true b) : ¬ Quiet c := by
  obtain ⟨i, y, hy, hcap, rfl⟩ := (options true b c).mp hm
  let d := b.1.get i - y
  have hd : 0 < d := Nat.sub_pos_of_lt hy
  obtain ⟨j, m, ho, hm⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hp : 0 < m := by obtain ⟨z, rfl⟩ := ho; omega
  have hle : 2 ^ j ≤ d := hm ▸ Nat.le_mul_of_pos_right _ hp
  have hold : (nimSum b.1).testBit j = false := Bool.eq_false_iff.mpr fun h =>
    hb j h ((WithTop.coe_le_coe.mpr hle).trans hcap)
  have hx : b.1.get i = 2 ^ j * m + y := by rw [← hm]; exact (Nat.sub_add_cancel hy.le).symm
  have hne : y.testBit j ≠ (b.1.get i).testBit j := by
    rw [hx, Nat.testBit_mul_two_pow_add_eq, Nat.odd_iff.mp ho]; cases y.testBit j <;> decide
  have hflip := mt (same_bit b.1 i y j).mp hne
  rw [hold] at hflip
  exact fun H => H j (Bool.eq_true_of_not_eq_false hflip) (WithTop.coe_le_coe.mpr hle)

private theorem winning {b : Board} (hb : ¬ Quiet b) :
    ∃ c ∈ moves true b, c.2 = smallest (nimSum b.1) ∧ Quiet c := by
  unfold Quiet at hb
  push Not at hb
  obtain ⟨j₀, hj₀, hcap⟩ := hb
  have hex : ∃ a, (nimSum b.1).testBit a = true := ⟨j₀, hj₀⟩
  let j := Nat.find hex
  have hj : (nimSum b.1).testBit j = true := Nat.find_spec hex
  have hjle : j ≤ j₀ := Nat.find_le hj₀
  have hlow (a : ℕ) (ha : a < j) : (nimSum b.1).testBit a = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hex ha)
  let d := 2 ^ j
  have hd : 0 < d := by dsimp [d]; positivity
  have hlegal : (d : WithTop ℕ) ≤ b.2 :=
    (WithTop.coe_le_coe.mpr (Nat.pow_le_pow_right (by decide) hjle)).trans hcap
  obtain ⟨i, hi⟩ := heap_bit b.1 j hj
  have hxi := Nat.ge_two_pow_of_testBit hi
  let y := b.1.get i - d
  have hxy : d + y = b.1.get i := Nat.add_sub_of_le hxi
  have hy : y < b.1.get i := by omega
  have hdiff : b.1.get i - y = d := by omega
  refine ⟨(b.1.set i.val y, d),
    (options ..).mpr ⟨i, y, hy, hdiff ▸ hlegal, by rw [hdiff]; rfl⟩, ?_, ?_⟩
  · apply le_antisymm
    · apply Finset.le_inf; intro a ha
      have hbit := Nat.mem_bitIndices.mp (List.mem_toFinset.mp ha)
      exact WithTop.coe_le_coe.mpr (Nat.pow_le_pow_right (by decide) (Nat.find_le hbit))
    · exact Finset.inf_le (List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr hj))
  · intro a ha hsmall
    have hale : a ≤ j :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (WithTop.coe_le_coe.mp hsmall)
    rcases lt_or_eq_of_le hale with h | rfl
    · have hs := (same_bit b.1 i y a).mpr (by
        rw [← hxy]; exact (Nat.testBit_two_pow_add_gt h y).symm)
      change (nimSum (b.1.set i.val y)).testBit a = true at ha
      rw [hs, hlow a h] at ha; contradiction
    · have hflip := mt (same_bit b.1 i y j).mp (show y.testBit j ≠ (b.1.get i).testBit j by
        rw [← hxy, Nat.testBit_two_pow_add_eq]; cases y.testBit j <;> decide)
      exact hflip (ha.trans hj.symm)

private theorem outcome (b : Board) : IsP (game true b) b ↔ Quiet b := by
  induction b using (measure fun b : Board => b.1.sum).wf.induction with
  | h b ih =>
    refine (isP_iff (game true b) b).trans ⟨?_, ?_⟩
    · intro H; by_contra hn
      obtain ⟨c, hm, _, hc⟩ := winning hn
      exact H _ hm ((ih c (game true b |>.rank_lt b c hm)).2 hc)
    · intro hb c hm hP
      exact breaks hb hm ((ih c (game true b |>.rank_lt b c hm)).1 hP)

/-- **Finite-cap outcome by the least nonzero bit of the nim-sum.**
Let the heaps be any finite list of natural sizes, possibly empty, and let the current shared
cap be a natural $r$. On each normal-play turn remove a positive amount from one heap, at most
the current cap. The amount removed is the next cap for every heap. A position loses for the
player to move exactly when $r$ is strictly smaller than the weight of the least set bit of
the heap xor. Zero xor has infinite least-bit weight, so loses at every finite cap. A zero cap
admits no move; equality with a finite least-bit weight permits a winning move.

Source: Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, Theorem 22, p. 12. -/
theorem isP_finite_iff (l : List ℕ) (r : ℕ) :
    IsP (game true (l, r)) (l, r) ↔ (r : WithTop ℕ) < smallest (nimSum l) := by
  rw [outcome, smallest, Finset.lt_inf_iff (WithTop.coe_lt_top r)]
  simp [Quiet, Nat.mem_bitIndices, not_le]

/-- **Removing the least set-bit weight gives a winning move.**
For any finite list of natural heaps and a common cap in the naturals extended by infinity,
suppose the position is not losing for the next player in global power-of-two Nim. Some legal
one-heap removal leaves the opponent a losing position with new cap equal to the weight of
the least set bit of the old xor. The new cap is exactly the amount taken, applies to every
heap, and is finite even when the opening cap was infinite.

Source: Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, proof of Theorem 22, p. 12. -/
theorem least_bit_winning_move (b : Board) (hw : ¬ IsP (game true b) b) :
    ∃ c ∈ moves true b, c.2 = smallest (nimSum b.1) ∧ IsP (game true c) c := by
  obtain ⟨c, hm, he, hc⟩ := winning (mt (outcome b).mpr hw)
  exact ⟨c, hm, he, (outcome c).mpr hc⟩

private theorem top_iff (l : List ℕ) : IsP (game true (l, ⊤)) (l, ⊤) ↔ nimSum l = 0 := by
  rw [outcome]; constructor
  · intro hc; by_contra hn
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hn
    exact hc j hj le_top
  · rintro hz j hj; simp [hz] at hj

private theorem ordinary_iff (l : List ℕ) : IsP (game false (l, ⊤)) (l, ⊤) ↔ nimSum l = 0 := by
  induction l using (measure List.sum).wf.induction with
  | h l ih =>
    refine (isP_iff (game false (l, ⊤)) (l, ⊤)).trans ⟨?_, ?_⟩
    · intro H; by_contra hn
      obtain ⟨i, y, hy, hz⟩ := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions l).2 hn
      have hm := (options false (l, ⊤) (l.set i.val y, ⊤)).mpr ⟨i, y, hy, le_top, rfl⟩
      exact H _ hm ((ih _ (token_drop l i hy)).2 hz)
    · intro hz c hm hc
      obtain ⟨i, y, hy, _, rfl⟩ := (options false (l, ⊤) c).mp hm
      exact (MetaMathlibExt.BoutonNim.bouton_nim_p_positions l).1 hz i y hy
        ((ih _ (token_drop l i hy)).1 hc)

/-- **An unrestricted opening has the ordinary Nim outcome.**
For any finite list of natural heaps, allow an arbitrarily large positive removal from one
heap on the first turn, still bounded by that heap's contents. Thereafter the removal amount
becomes the global cap. The opening is losing if and only if its xor is zero, equivalently if
and only if the same list is losing in ordinary normal-play Nim, where every turn is free of
a shared cap. This does not compare the two games' nimbers or their sets of winning moves.

Source: Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1),
28 September 2015, §8, Corollary 23, p. 12. -/
theorem unrestricted_outcome (l : List ℕ) :
    (IsP (game true (l, ⊤)) (l, ⊤) ↔ nimSum l = 0) ∧
    (IsP (game true (l, ⊤)) (l, ⊤) ↔ IsP (game false (l, ⊤)) (l, ⊤)) :=
  ⟨top_iff l, (top_iff l).trans (ordinary_iff l).symm⟩

end MathlibExt.GameTheory.PowerOfTwoNim
