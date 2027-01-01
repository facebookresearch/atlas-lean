/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB10B0b10b10b01b0
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B10B0b0B0000
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredPrefix
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredSuffix
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC3
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC38
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC45
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FactorialSuccessor
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FirstBarCount
public import MathlibExt.Combinatorics.Enumerative.SignedClassThirtyTwo
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FirstBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2Harmonic
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2LastBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2MarkingWilf
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SuffixBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2TwoFactorial
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndCountB0b0B000b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B010b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB0b1B0b0B010b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B000b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b1B0b0B00
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b00b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b0B0001
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B01
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0000
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b10b100
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0001
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B0101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b100
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0b000
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B00B010b01b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B010b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B000b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b0B00B0101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0100

/-!
# Signed Wilf classes of sets of three to twelve patterns

This module proves the signed Wilf-class counts for sets of three to twelve length-2 patterns.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 1 (not read; unverified).

## Main results

* `MetaMathlibExt.signedWilfClassCount_three_to_twelve`: the numbers of Wilf-equivalence classes
  among the sets of `k` length-2 signed patterns for `3 ≤ k ≤ 12`, exact except for `k = 5`, where
  the number is `239` or `240`.

## Proof outline

A set of patterns is stored as a number below `2 ^ 12`. A signed inversion sequence is built letter
by letter, and the letters that may still be added are recorded by a word over `{0, 1, 2, 3}`: one
letter for each magnitude, whose two bits say which bars are allowed.

* Lower bounds: for each `k` there is a list of pattern sets in strictly increasing lexicographic
  order of their counts, which is checked by computing the counts at small lengths.
* Upper bounds: equal counts come from certificates, that is, finite systems of linear relations
  between the counts of words, each verified by induction on the length; from the earlier theorems
  on single pairs of pattern sets; and from recurrences solved by hand, the last of them by the
  kernel method. Reversing all bars and adding patterns that are avoided automatically keeps the
  counts. Together these relations connect every set of `k` patterns to a listed one.
-/

namespace MetaMathlibExt

section

open Finset

/-- The bars still allowed at one magnitude: bit `0` for unbarred and bit `1` for barred. -/
private abbrev Slot := ℕ

private def Slot.has (x : Slot) (b : Bool) : Bool := x.testBit b.toNat

private def code (p : SignedPattern2) : ℕ :=
  4 * (match p.ord with | .lt => 0 | .eq => 1 | .gt => 2) + 2 * p.bar₁.toNat + p.bar₂.toNat

private def bad (m : ℕ) (o : Ordering) (a b : Bool) : Bool := m.testBit (code ⟨o, a, b⟩)

/-- The set of patterns whose bits are set in `m`. -/
private def patternsOf (m : ℕ) : Finset SignedPattern2 :=
  univ.filter fun p => m.testBit (code p) = true

private def kill (m : ℕ) (o : Ordering) (a : Bool) (x : Slot) : Slot :=
  x &&& (3 ^^^ ((m >>> code ⟨o, a, false⟩) &&& 3))

private lemma has_kill (m : ℕ) (o : Ordering) (a b : Bool) (x : Slot) :
    (kill m o a x).has b = (x.has b && !bad m o a b) := by
  have hb : code ⟨o, a, false⟩ + b.toNat = code ⟨o, a, b⟩ := by cases b <;> simp [code]
  have h₃ : Nat.testBit 3 b.toNat = true := by cases b <;> decide
  rw [Slot.has, kill, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    hb, h₃, Bool.and_true, Bool.true_xor]
  rfl

/-- The slots after choosing magnitude `i` with bar `a`; one new magnitude becomes available. -/
private def next (m : ℕ) (a : Bool) (w : List Slot) (t : Slot) (i : ℕ) : List Slot :=
  (w.take i).map (kill m .gt a) ++ kill m .eq a (w.getD i 0) ::
    ((w.drop (i + 1)).map (kill m .lt a) ++ [kill m .lt a t])

private lemma next_eq (m : ℕ) (a : Bool) (w : List Slot) (t : Slot) {i : ℕ} (hi : i < w.length) :
    next m a w t i =
      (List.range (w.length + 1)).map fun y => kill m (compare i y) a (w.getD y t) := by
  have hl : (w.take i).length = i := by simp [hi.le]
  apply List.ext_getElem?
  intro y
  rcases lt_trichotomy y i with hy | rfl | hy
  · have hw : y < w.length := hy.trans hi
    rw [next, List.getElem?_append_left (by simpa [hi.le] using hy)]
    simp [hy, hw, hw.trans (Nat.lt_succ_self _), compare_gt_iff_gt.mpr hy]
  · rw [next, List.getElem?_append_right (by simp)]
    simp [hi.le, hi, hi.trans (Nat.lt_succ_self _)]
  · obtain ⟨d, rfl⟩ : ∃ d, y = i + 1 + d := ⟨y - (i + 1), by omega⟩
    have hc : compare i (i + 1 + d) = .lt := compare_lt_iff_lt.mpr hy
    rw [next, List.getElem?_append_right (by simp; omega)]
    have he : i + 1 + d - ((w.take i).map (kill m .gt a)).length = d + 1 := by simp [hi.le]; omega
    rw [he, List.getElem?_cons_succ]
    rcases lt_trichotomy (i + 1 + d) w.length with hw | hw | hw
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [hc, hw, hw.trans (Nat.lt_succ_self _)]
    · have hc' : compare i w.length = .lt := hw ▸ hc
      have hd : d - (w.length - (i + 1)) = 0 := by omega
      rw [List.getElem?_append_right (by simp; omega)]
      simp [hw, hc', hd]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private def total (m : ℕ) : ℕ → List Slot → Slot → ℕ
  | 0, _, _ => 1
  | n + 1, w, t =>
    let part (i : ℕ) (a : Bool) : ℕ :=
      bif (w.getD i t).has a then total m n (next m a w t i) (kill m .lt a t) else 0
    ((List.range w.length).map fun i => part i false + part i true).sum

private lemma has_next (m : ℕ) (a b : Bool) (w : List Slot) (t : Slot) {i : ℕ}
    (hi : i < w.length) (y : ℕ) :
    ((next m a w t i).getD y (kill m .lt a t)).has b =
      ((w.getD y t).has b && !bad m (compare i y) a b) := by
  rw [← has_kill, next_eq m a w t hi]
  congr 1
  by_cases hy : y < w.length + 1
  · simp [List.getD_eq_getElem?_getD, hy]
  · have h₁ : compare i y = .lt := compare_lt_iff_lt.mpr (by omega)
    have h₂ : w.getD y t = t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [h₁, h₂, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
      Option.getD_none]

private def Good (m : ℕ) (w : List Slot) (t : Slot) {n : ℕ} (e : Fin n → ℕ × Bool) : Prop :=
  (∀ i : Fin n, (e i).1 < w.length + i ∧ (w.getD (e i).1 t).has (e i).2 = true) ∧
    ∀ i j, i < j → bad m (compare (e i).1 (e j).1) (e i).2 (e j).2 = false

private lemma good_cons (m : ℕ) (w : List Slot) (t : Slot) {n : ℕ} (x : ℕ × Bool)
    (e : Fin n → ℕ × Bool) :
    Good m w t (Fin.cons x e : Fin (n + 1) → ℕ × Bool) ↔
      (x.1 < w.length ∧ (w.getD x.1 t).has x.2 = true) ∧
        Good m (next m x.2 w t x.1) (kill m .lt x.2 t) e := by
  by_cases hx : x.1 < w.length
  · have hl : (next m x.2 w t x.1).length = w.length + 1 := by simp [next_eq m _ w t hx]
    simp only [Good, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, add_zero,
      Fin.val_succ, Fin.not_lt_zero, Fin.succ_lt_succ_iff, false_implies, true_and, hl,
      has_next m x.2 _ w t hx, Bool.and_eq_true, Bool.not_eq_true', Fin.succ_pos, true_implies,
      hx, forall_and]
    simp only [show ∀ i : Fin n, w.length + (i.val + 1) = w.length + 1 + i.val from
      fun i => by omega]
    tauto
  · constructor
    · intro h
      exact absurd (by simpa using (h.1 0).1) hx
    · intro h
      exact absurd h.1.1 hx

private instance instFiniteGood (m : ℕ) (w : List Slot) (t : Slot) (n : ℕ) :
    Finite {e : Fin n → ℕ × Bool // Good m w t e} :=
  Finite.of_injective
    (fun e i => ((⟨(e.1 i).1, by have := (e.2.1 i).1; omega⟩, (e.1 i).2) :
      Fin (w.length + n) × Bool)) fun e f h => Subtype.ext <| funext fun i => by
        have := congrFun h i
        simp only [Prod.mk.injEq, Fin.mk.injEq] at this
        exact Prod.ext this.1 this.2

private lemma card_good (m n : ℕ) (w : List Slot) (t : Slot) :
    Nat.card {e : Fin n → ℕ × Bool // Good m w t e} = total m n w t := by
  induction n generalizing w t with
  | zero =>
    rw [total, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun e f => Subtype.ext (funext fun i => i.elim0)⟩,
      ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩
  | succ n ih =>
    let f : {e : Fin (n + 1) → ℕ × Bool // Good m w t e} ≃
        Σ x : Fin w.length × Bool, {e : Fin n → ℕ × Bool //
          (w.getD x.1 t).has x.2 = true ∧ Good m (next m x.2 w t x.1) (kill m .lt x.2 t) e} :=
      { toFun := fun e =>
          have h := (good_cons m w t (e.1 0) (Fin.tail e.1)).mp (by simpa using e.2)
          ⟨(⟨(e.1 0).1, h.1.1⟩, (e.1 0).2), Fin.tail e.1, h.1.2, h.2⟩
        invFun := fun z => ⟨Fin.cons (z.1.1.1, z.1.2) z.2.1,
          (good_cons m w t _ _).mpr ⟨⟨z.1.1.2, z.2.2.1⟩, z.2.2.2⟩⟩
        left_inv := fun e => Subtype.ext (Fin.cons_self_tail e.1)
        right_inv := fun _ => rfl }
    have hfib (x : Fin w.length × Bool) : Nat.card {e : Fin n → ℕ × Bool //
        (w.getD x.1 t).has x.2 = true ∧ Good m (next m x.2 w t x.1) (kill m .lt x.2 t) e} =
        bif (w.getD x.1 t).has x.2 then
          total m n (next m x.2 w t x.1) (kill m .lt x.2 t) else 0 := by
      cases h : (w.getD x.1 t).has x.2
      · simp
      · simp only [true_and, Bool.cond_true]
        exact ih _ _
    have hfin (x : Fin w.length × Bool) : Finite {e : Fin n → ℕ × Bool //
        (w.getD x.1 t).has x.2 = true ∧ Good m (next m x.2 w t x.1) (kill m .lt x.2 t) e} :=
      Finite.of_injective (fun e => (⟨e.1, e.2.2⟩ :
        {e : Fin n → ℕ × Bool // Good m (next m x.2 w t x.1) (kill m .lt x.2 t) e}))
        fun e f h => Subtype.ext (Subtype.mk.inj h)
    rw [Nat.card_congr f, Nat.card_sigma, Fintype.sum_congr _ _ hfib, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [total, Fin.sum_univ_eq_sum_range (fun i =>
      (bif (w.getD i t).has true then total m n (next m true w t i) (kill m .lt true t) else 0) +
      bif (w.getD i t).has false then total m n (next m false w t i) (kill m .lt false t) else 0)]
    simp only [add_comm]
    rfl

private def count (m n : ℕ) : ℕ := total m n [3] 3

private lemma count_eq (m n : ℕ) : signedInvAvoidCount (patternsOf m) n = count m n := by
  rw [count, ← card_good, signedInvAvoidCount_eq_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
  have hslot (x : ℕ × Bool) : (([3] : List Slot).getD x.1 3).has x.2 := by
    have h₃ : ([3] : List Slot).getD x.1 3 = 3 := by rcases x with ⟨_ | x, b⟩ <;> simp
    rw [h₃]
    cases x.2 <;> decide
  simp only [Good, hslot, and_true, List.length_singleton]
  refine and_congr (forall_congr' fun i => by omega) ⟨fun h i j hij => ?_, ?_⟩
  · by_contra hb
    exact h ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩
      (by simpa [patternsOf, bad] using hb) ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h ⟨o, a, b⟩ hp ⟨i, j, hij, ho, ha, hb⟩
    have h₁ := h i j hij
    dsimp only at ho ha hb
    rw [ho, ha, hb] at h₁
    simp only [patternsOf, mem_filter, mem_univ, true_and] at hp
    exact absurd hp (by simpa [bad] using h₁)

/-- The bars left at one magnitude after a letter with bar `c`; `o` is `0`, `1` or `2` for a
magnitude above, equal to or below that letter. -/
private def kl (m o c x : ℕ) : ℕ := x &&& (3 ^^^ ((m >>> (4 * o + 2 * c)) &&& 3))

private lemma kl_lt (m o c x : ℕ) (hx : x < 4) : kl m o c x < 4 :=
  lt_of_le_of_lt Nat.and_le_left hx

private lemma kl_zero (m o c : ℕ) : kl m o c 0 = 0 := by simp [kl]

/-- The word after a letter with bar `c` is placed on `x`, with `L` below and `R` above. -/
private def nx (m c : ℕ) (L : List ℕ) (x : ℕ) (R : List ℕ) (t : ℕ) : List ℕ :=
  L.map (kl m 2 c) ++ kl m 1 c x :: (R.map (kl m 0 c) ++ [kl m 0 c t])

private def walk (f : List ℕ → ℕ → List ℕ → ℤ) : List ℕ → List ℕ → ℤ
  | _, [] => 0
  | L, x :: R => f L x R + walk f (L ++ [x]) R

/-- The number of ways to add `n` letters to a prefix whose usable bars are `w`, then `t`. -/
private def F (m : ℕ) : ℕ → List ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | n + 1, w, t => walk (fun L x R =>
      (if x.testBit 0 then F m n (nx m 0 L x R t) (kl m 0 0 t) else 0) +
      (if x.testBit 1 then F m n (nx m 1 L x R t) (kl m 0 1 t) else 0)) [] w

private lemma walk_eq (f : List ℕ → ℕ → List ℕ → ℤ) (L R : List ℕ) :
    walk f L R = ((List.range R.length).map fun i =>
      f (L ++ R.take i) (R.getD i 0) (R.drop (i + 1))).sum := by
  induction R generalizing L with
  | nil => simp [walk]
  | cons x R ih =>
    rw [walk, ih, List.length_cons, List.range_succ_eq_map]
    simp [Function.comp_def]

private lemma F_eq_total (m n : ℕ) (w : List ℕ) (t : ℕ) : F m n w t = total m n w t := by
  induction n generalizing w t with
  | zero => simp [F, total]
  | succ n ih =>
    rw [F, walk_eq, total, Nat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' : i < w.length := List.mem_range.mp hi
    have hg : w.getD i t = w.getD i 0 := by simp [List.getD_eq_getElem?_getD, hi']
    simp only [ih, Function.comp_apply, Nat.cast_add, List.nil_append, hg]
    have hb (x : ℕ) (b : Bool) (A B : ℕ) (h : A = B) : (if x.testBit b.toNat then (A : ℤ) else 0) =
        ((bif Slot.has x b then B else 0 : ℕ) : ℤ) := by
      rw [h, Slot.has]
      cases x.testBit b.toNat <;> rfl
    exact congrArg₂ (· + ·) (hb _ false _ _ rfl) (hb _ true _ _ rfl)

private abbrev filt (l : List ℕ) : List ℕ := l.filter (· != 0)

private lemma filt_map (m o c : ℕ) (l : List ℕ) :
    filt ((filt l).map (kl m o c)) = filt (l.map (kl m o c)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x = 0
    · subst hx
      simpa [filt, kl_zero] using ih
    · simp only [filt, List.map_cons] at ih ⊢
      rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.filter_cons,
        List.filter_cons, ih]

private lemma filt_nx (m c : ℕ) (L : List ℕ) (x : ℕ) (R : List ℕ) (t : ℕ) :
    filt (nx m c (filt L) x (filt R) t) = filt (nx m c L x R t) := by
  have h₁ := filt_map m 2 c L
  have h₂ := filt_map m 0 c R
  simp only [filt] at h₁ h₂
  simp only [filt, nx, List.filter_append, List.filter_cons, h₁, h₂]

private lemma walk_filt (f : List ℕ → ℕ → List ℕ → ℤ) (h₀ : ∀ L R, f L 0 R = 0)
    (h : ∀ L x R, f (filt L) x (filt R) = f L x R) (L R : List ℕ) :
    walk f (filt L) (filt R) = walk f L R := by
  induction R generalizing L with
  | nil => rfl
  | cons x R ih =>
    by_cases hx : x = 0
    · subst hx
      have := ih (L ++ [0])
      simp only [filt, List.filter_append] at this ⊢
      simpa [walk, h₀] using this
    · have := ih (L ++ [x])
      have hx' : (x != 0) = true := by simpa using hx
      simp only [filt, List.filter_append, List.filter_cons, hx', ite_true,
        List.filter_nil] at this ⊢
      rw [walk, walk, this]
      congr 1
      exact h L x R

private lemma F_filt (m n : ℕ) (w : List ℕ) (t : ℕ) : F m n (filt w) t = F m n w t := by
  induction n generalizing w t with
  | zero => simp [F]
  | succ n ih =>
    rw [F, F]
    refine walk_filt _ (fun L R => by simp) (fun L x R => ?_) [] w
    have hx (c : ℕ) : F m n (nx m c (filt L) x (filt R) t) (kl m 0 c t) =
        F m n (nx m c L x R t) (kl m 0 c t) := by
      rw [← ih, filt_nx, ih]
    simp only [hx]

private lemma walk_append (f : List ℕ → ℕ → List ℕ → ℤ) (L A B : List ℕ) :
    walk f L (A ++ B) = walk (fun L x R => f L x (R ++ B)) L A + walk f (L ++ A) B := by
  induction A generalizing L with
  | nil => simp [walk]
  | cons x A ih => simp [walk, ih, add_assoc]

private lemma walk_replicate (f : List ℕ → ℕ → List ℕ → ℤ) (L : List ℕ) (k x : ℕ) :
    walk f L (List.replicate k x) = ∑ p ∈ range k,
      f (L ++ List.replicate p x) x (List.replicate (k - 1 - p) x) := by
  induction k generalizing L with
  | zero => simp [walk]
  | succ k ih =>
    rw [List.replicate_succ, walk, ih, sum_range_succ', add_comm]
    congr 1
    · refine sum_congr rfl fun p hp => ?_
      have : k + 1 - 1 - (p + 1) = k - 1 - p := by omega
      rw [this, List.append_assoc, ← List.singleton_append, List.replicate_succ]
      rfl
    · simp

/-- Two sets of forbidden patterns with the same counts at every length. -/
private def Same (a b : ℕ) : Prop := ∀ n, count a n = count b n

/-! ### Words with symbolic exponents

An atom `a` stands for `ρ (a / 4)` copies of the letter `a % 4`. The exponent `0` is always one,
`1` and `2` are the numbers of copies below and above a chosen copy, and `3, 4, …` are free. -/

private abbrev Tm := ℕ × ℕ × List ℕ

private abbrev Lc := List (ℤ × Tm)

private def wd (ρ : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  l.flatMap fun a => List.replicate (ρ (a / 4)) (a % 4)

private lemma wd_append (ρ : ℕ → ℕ) (l r : List ℕ) : wd ρ (l ++ r) = wd ρ l ++ wd ρ r := by
  simp [wd]

private lemma wd_cons (ρ : ℕ → ℕ) (a : ℕ) (l : List ℕ) :
    wd ρ (a :: l) = List.replicate (ρ (a / 4)) (a % 4) ++ wd ρ l := by
  simp [wd]

private def vl (n : ℕ) (ρ : ℕ → ℕ) (t : Tm) : ℤ := F t.1 n (wd ρ t.2.2) t.2.1

private def ev (n : ℕ) (ρ : ℕ → ℕ) (L : Lc) : ℤ := (L.map fun e => e.1 * vl n ρ e.2).sum

private lemma ev_append (n : ℕ) (ρ : ℕ → ℕ) (L M : Lc) : ev n ρ (L ++ M) = ev n ρ L + ev n ρ M := by
  simp [ev]

private lemma ev_cons (n : ℕ) (ρ : ℕ → ℕ) (e : ℤ × Tm) (L : Lc) :
    ev n ρ (e :: L) = e.1 * vl n ρ e.2 + ev n ρ L := by
  simp [ev]

/-- Replace each exponent `k` by the sum of the exponents in `σ k`. -/
private def sub (σ : ℕ → List ℕ) (l : List ℕ) : List ℕ :=
  l.flatMap fun a => (σ (a / 4)).map fun k => 4 * k + a % 4

private def pull (ρ : ℕ → ℕ) (σ : ℕ → List ℕ) (k : ℕ) : ℕ := ((σ k).map ρ).sum

private lemma wd_sub (ρ : ℕ → ℕ) (σ : ℕ → List ℕ) (l : List ℕ) :
    wd ρ (sub σ l) = wd (pull ρ σ) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h (s : List ℕ) : wd ρ (s.map fun k => 4 * k + a % 4) =
        List.replicate (s.map ρ).sum (a % 4) := by
      induction s with
      | nil => rfl
      | cons k s hs =>
        rw [List.map_cons, wd_cons, hs, List.map_cons, List.sum_cons, List.replicate_add]
        congr 2
        · congr 1
          omega
        · omega
    have hs : sub σ (a :: l) = ((σ (a / 4)).map fun k => 4 * k + a % 4) ++ sub σ l := by simp [sub]
    rw [hs, wd_append, ih, h, wd_cons]
    rfl

private def subT (σ : ℕ → List ℕ) (t : Tm) : Tm := (t.1, t.2.1, sub σ t.2.2)

private lemma vl_subT (n : ℕ) (ρ : ℕ → ℕ) (σ : ℕ → List ℕ) (t : Tm) :
    vl n ρ (subT σ t) = vl n (pull ρ σ) t := by
  simp [vl, subT, wd_sub]

/-! ### Normal forms -/

private def ins (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => bif (b % 4).beq (a % 4) && b.blt a then b :: ins a l else a :: b :: l

private def nm : List ℕ → List ℕ
  | [] => []
  | a :: l => bif (a % 4).beq 0 then nm l else ins a (nm l)

private lemma wd_ins (ρ : ℕ → ℕ) (a : ℕ) (l : List ℕ) : wd ρ (ins a l) = wd ρ (a :: l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [ins]
    cases h : (b % 4).beq (a % 4) && b.blt a
    · rfl
    · have hb : b % 4 = a % 4 := Nat.eq_of_beq_eq_true (by simp_all)
      rw [Bool.cond_true, wd_cons, ih, wd_cons, wd_cons, wd_cons, hb, ← List.append_assoc,
        ← List.append_assoc, List.replicate_append_replicate, List.replicate_append_replicate,
        add_comm]

private lemma filt_nm (ρ : ℕ → ℕ) (l : List ℕ) : filt (wd ρ (nm l)) = filt (wd ρ l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [nm]
    cases h : (a % 4).beq 0
    · rw [Bool.cond_false, wd_ins, wd_cons, wd_cons]
      simp only [filt, List.filter_append] at ih ⊢
      rw [ih]
    · have ha : a % 4 = 0 := Nat.eq_of_beq_eq_true h
      rw [Bool.cond_true, ih, wd_cons, ha]
      simp [filt, List.filter_append]

private def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: r => a.beq b && eqL l r
  | _, _ => false

private lemma eq_of_eqL : ∀ l r : List ℕ, eqL l r = true → l = r
  | [], [], _ => rfl
  | a :: l, b :: r, h => by
    simp only [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eq_of_eqL l r h.2]
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h

private def eqT (s t : Tm) : Bool := s.1.beq t.1 && (s.2.1.beq t.2.1 && eqL s.2.2 t.2.2)

private lemma eq_of_eqT {s t : Tm} (h : eqT s t = true) : s = t := by
  simp only [eqT, Bool.and_eq_true] at h
  exact Prod.ext (Nat.eq_of_beq_eq_true h.1)
    (Prod.ext (Nat.eq_of_beq_eq_true h.2.1) (eq_of_eqL _ _ h.2.2))

private def addT (c : ℤ) (t : Tm) : Lc → Lc
  | [] => [(c, t)]
  | e :: L => bif eqT t e.2 then (c + e.1, e.2) :: L else e :: addT c t L

private lemma ev_addT (n : ℕ) (ρ : ℕ → ℕ) (c : ℤ) (t : Tm) (L : Lc) :
    ev n ρ (addT c t L) = c * vl n ρ t + ev n ρ L := by
  induction L with
  | nil => simp [addT, ev]
  | cons e L ih =>
    rw [addT]
    cases h : eqT t e.2
    · rw [Bool.cond_false, ev_cons, ih, ev_cons]
      ring
    · rw [Bool.cond_true, ev_cons, ev_cons, eq_of_eqT h]
      ring

private def coll : Lc → Lc
  | [] => []
  | e :: L => addT e.1 (e.2.1, e.2.2.1, nm e.2.2.2) (coll L)

private lemma ev_coll (n : ℕ) (ρ : ℕ → ℕ) (L : Lc) : ev n ρ (coll L) = ev n ρ L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [coll, ev_addT, ih, ev_cons]
    congr 2
    rw [vl, ← F_filt, filt_nm, F_filt]
    rfl

/-- Whether a combination cancels term by term after normalization. -/
private def isZ (L : Lc) : Bool := (coll L).all fun e => e.1 == 0

private lemma ev_of_isZ {L : Lc} (h : isZ L = true) (n : ℕ) (ρ : ℕ → ℕ) : ev n ρ L = 0 := by
  rw [← ev_coll, ev]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  have : e.1 = 0 := by simpa using List.all_eq_true.mp h e he
  simp [this]

/-! ### One letter more, symbolically -/

/-- The exponents after splitting `k` copies into `p` below, one chosen, and `r` above. -/
private def ex (ρ : ℕ → ℕ) (p r : ℕ) (j : ℕ) : ℕ :=
  bif j.beq 1 then p else bif j.beq 2 then r else ρ j

private def split (k j : ℕ) : List ℕ := bif j.beq k then [1, 2, 0] else [j]

private def ka (m o c a : ℕ) : ℕ := 4 * (a / 4) + kl m o c (a % 4)

private def body (m c t : ℕ) (L : List ℕ) (a : ℕ) (R : List ℕ) : List ℕ :=
  bif (a / 4).beq 0 then L.map (ka m 2 c) ++ ka m 1 c a :: (R.map (ka m 0 c) ++ [kl m 0 c t])
  else (sub (split (a / 4)) L).map (ka m 2 c) ++
    (4 + kl m 2 c (a % 4)) :: kl m 1 c (a % 4) :: (8 + kl m 0 c (a % 4)) ::
      ((sub (split (a / 4)) R).map (ka m 0 c) ++ [kl m 0 c t])

private def one (m c t : ℕ) (L : List ℕ) (a : ℕ) (R : List ℕ) : List (ℕ × Tm) :=
  bif (a % 4).testBit c then [(a / 4, m, kl m 0 c t, body m c t L a R)] else []

private def stp (m t : ℕ) : List ℕ → List ℕ → List (ℕ × Tm)
  | _, [] => []
  | L, a :: R => one m 0 t L a R ++ (one m 1 t L a R ++ stp m t (L ++ [a]) R)

/-- The value of a tagged term: a tag `k ≠ 0` sums over the `ρ k` positions of the choice. -/
private def ct (n : ℕ) (ρ : ℕ → ℕ) (e : ℕ × Tm) : ℤ :=
  if e.1 = 0 then vl n ρ e.2 else ∑ p ∈ range (ρ e.1), vl n (ex ρ p (ρ e.1 - 1 - p)) e.2

/-- No atom uses the reserved exponents `1` and `2`. -/
private def okA (l : List ℕ) : Bool := l.all fun a => !(a / 4).beq 1 && !(a / 4).beq 2

private lemma wd_map (ρ : ℕ → ℕ) (m o c : ℕ) (l : List ℕ) :
    wd ρ (l.map (ka m o c)) = (wd ρ l).map (kl m o c) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : kl m o c (a % 4) < 4 := kl_lt _ _ _ _ (Nat.mod_lt _ (by decide))
    have h₁ : ka m o c a / 4 = a / 4 := by rw [ka]; omega
    have h₂ : ka m o c a % 4 = kl m o c (a % 4) := by rw [ka]; omega
    rw [List.map_cons, wd_cons, ih, wd_cons, List.map_append, List.map_replicate, h₁, h₂]

private lemma wd_congr {ρ τ : ℕ → ℕ} {l : List ℕ} (h : ∀ a ∈ l, ρ (a / 4) = τ (a / 4)) :
    wd ρ l = wd τ l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [wd_cons, wd_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]

private lemma beq_false_iff {a b : ℕ} : a.beq b = false ↔ a ≠ b := by
  refine ⟨Nat.ne_of_beq_eq_false, fun h => ?_⟩
  cases e : a.beq b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

private lemma okA_iff {l : List ℕ} : okA l = true ↔ ∀ a ∈ l, a / 4 ≠ 1 ∧ a / 4 ≠ 2 := by
  simp [okA, List.all_eq_true, beq_false_iff]

private lemma ex_of_ne (ρ : ℕ → ℕ) (p r : ℕ) {j : ℕ} (h₁ : j ≠ 1) (h₂ : j ≠ 2) :
    ex ρ p r j = ρ j := by
  have e₁ : j.beq 1 = false := beq_false_iff.mpr h₁
  have e₂ : j.beq 2 = false := beq_false_iff.mpr h₂
  simp [ex, e₁, e₂]

private lemma wd_split (ρ : ℕ → ℕ) (h₀ : ρ 0 = 1) {l : List ℕ} (hl : okA l = true) (k p : ℕ)
    (hp : p < ρ k) : wd (ex ρ p (ρ k - 1 - p)) (sub (split k) l) = wd ρ l := by
  rw [wd_sub]
  refine wd_congr fun a ha => ?_
  obtain ⟨h₁, h₂⟩ := okA_iff.mp hl a ha
  rw [pull, split]
  cases h : (a / 4).beq k
  · simp [ex_of_ne ρ _ _ h₁ h₂]
  · have hk : a / 4 = k := Nat.eq_of_beq_eq_true h
    simp only [Bool.cond_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ex,
      h₀, hk]
    simp only [show Nat.beq 1 1 = true from rfl, show Nat.beq 2 1 = false from rfl,
      show Nat.beq 2 2 = true from rfl, show Nat.beq 0 1 = false from rfl,
      show Nat.beq 0 2 = false from rfl, Bool.cond_true, Bool.cond_false]
    omega

private lemma wd_body (ρ : ℕ → ℕ) (h₀ : ρ 0 = 1) (m c t : ℕ) (ht : t < 4) {L R : List ℕ} (a : ℕ)
    (hL : okA L = true) (hR : okA R = true) (p : ℕ) (hp : p < ρ (a / 4)) :
    wd (if a / 4 = 0 then ρ else ex ρ p (ρ (a / 4) - 1 - p)) (body m c t L a R) =
      nx m c (wd ρ L ++ List.replicate p (a % 4)) (a % 4)
        (List.replicate (ρ (a / 4) - 1 - p) (a % 4) ++ wd ρ R) t := by
  have hx (o : ℕ) : kl m o c (a % 4) < 4 := kl_lt _ _ _ _ (Nat.mod_lt _ (by decide))
  have ht' : kl m 0 c t < 4 := kl_lt _ _ _ _ ht
  have hone (τ : ℕ → ℕ) (hτ : τ 0 = 1) (y : ℕ) (hy : y < 4) : wd τ [y] = [y] := by
    have h₁ : y / 4 = 0 := by omega
    have h₂ : y % 4 = y := by omega
    simp [wd, h₁, h₂, hτ]
  by_cases ha : a / 4 = 0
  · have hp' : p = 0 := by rw [ha, h₀] at hp; omega
    have hb : (a / 4).beq 0 = true := by rw [ha]; rfl
    have hka : ka m 1 c a = kl m 1 c (a % 4) := by rw [ka, ha]; simp
    rw [ite_eq_left ha, body, hb, Bool.cond_true, wd_append, ← List.singleton_append, wd_append,
      wd_append, wd_map, wd_map, hka, hone ρ h₀ _ (hx 1), hone ρ h₀ _ ht', hp', ha, h₀]
    simp [nx]
  · have hb : (a / 4).beq 0 = false := by
      rw [← Bool.not_eq_true]
      exact fun h => ha (Nat.eq_of_beq_eq_true h)
    have he : ex ρ p (ρ (a / 4) - 1 - p) 0 = 1 := by rw [ex_of_ne _ _ _ (by simp) (by simp), h₀]
    have e₁ (y : ℕ) (hy : y < 4) : (4 + y) / 4 = 1 ∧ (4 + y) % 4 = y := by omega
    have e₂ (y : ℕ) (hy : y < 4) : (8 + y) / 4 = 2 ∧ (8 + y) % 4 = y := by omega
    have e₃ (y : ℕ) (hy : y < 4) : y / 4 = 0 ∧ y % 4 = y := by omega
    have x₁ : ex ρ p (ρ (a / 4) - 1 - p) 1 = p := rfl
    have x₂ : ex ρ p (ρ (a / 4) - 1 - p) 2 = ρ (a / 4) - 1 - p := rfl
    rw [ite_eq_right ha, body, hb, Bool.cond_false, wd_append, wd_cons, wd_cons, wd_cons, wd_append,
      wd_map, wd_map, wd_split ρ h₀ hL _ _ hp, wd_split ρ h₀ hR _ _ hp, hone _ he _ ht',
      (e₁ _ (hx 2)).1, (e₁ _ (hx 2)).2, (e₂ _ (hx 0)).1, (e₂ _ (hx 0)).2, (e₃ _ (hx 1)).1,
      (e₃ _ (hx 1)).2, x₁, x₂, he]
    simp [nx]

private lemma one_sum (n : ℕ) (ρ : ℕ → ℕ) (h₀ : ρ 0 = 1) (m c t : ℕ) (ht : t < 4)
    {L R : List ℕ} (a : ℕ) (hL : okA L = true) (hR : okA R = true) :
    ((one m c t L a R).map (ct n ρ)).sum = ∑ p ∈ range (ρ (a / 4)),
      if (a % 4).testBit c then F m n (nx m c (wd ρ L ++ List.replicate p (a % 4)) (a % 4)
        (List.replicate (ρ (a / 4) - 1 - p) (a % 4) ++ wd ρ R) t) (kl m 0 c t) else 0 := by
  rw [one]
  cases h : (a % 4).testBit c
  · simp
  · simp only [Bool.cond_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ite_true]
    rw [ct]
    by_cases ha : a / 4 = 0
    · have hp : 0 < ρ (a / 4) := by rw [ha, h₀]; exact Nat.one_pos
      have := wd_body ρ h₀ m c t ht a hL hR 0 hp
      rw [ite_eq_left ha] at this
      have hr : ρ (a / 4) = 1 := by rw [ha, h₀]
      rw [ite_eq_left ha, hr, sum_range_one, vl]
      dsimp only
      rw [this, hr]
    · rw [ite_eq_right ha]
      refine sum_congr rfl fun p hp => ?_
      have := wd_body ρ h₀ m c t ht a hL hR p (mem_range.mp hp)
      rw [ite_eq_right ha] at this
      rw [vl]
      dsimp only
      rw [this]

private lemma okA_append {l r : List ℕ} : okA (l ++ r) = true ↔ okA l = true ∧ okA r = true := by
  simp [okA, List.all_append]

private lemma stp_sum (n : ℕ) (ρ : ℕ → ℕ) (h₀ : ρ 0 = 1) (m t : ℕ) (ht : t < 4) (L R : List ℕ)
    (hL : okA L = true) (hR : okA R = true) :
    ((stp m t L R).map (ct n ρ)).sum = walk (fun L x R =>
      (if x.testBit 0 then F m n (nx m 0 L x R t) (kl m 0 0 t) else 0) +
      (if x.testBit 1 then F m n (nx m 1 L x R t) (kl m 0 1 t) else 0)) (wd ρ L) (wd ρ R) := by
  induction R generalizing L with
  | nil => rfl
  | cons a R ih =>
    obtain ⟨ha, hR'⟩ := okA_append.mp (show okA ([a] ++ R) = true from hR)
    rw [stp, wd_cons, walk_append, walk_replicate, List.map_append, List.map_append,
      List.sum_append, List.sum_append, one_sum n ρ h₀ m 0 t ht a hL hR',
      one_sum n ρ h₀ m 1 t ht a hL hR', ih (L ++ [a]) (okA_append.mpr ⟨hL, ha⟩) hR', wd_append,
      wd_cons, ← add_assoc, ← sum_add_distrib]
    simp [wd]

private lemma vl_succ (n : ℕ) (ρ : ℕ → ℕ) (h₀ : ρ 0 = 1) (t : Tm) (ht : t.2.1 < 4)
    (hl : okA t.2.2 = true) :
    vl (n + 1) ρ t = ((stp t.1 t.2.1 [] t.2.2).map (ct n ρ)).sum := by
  rw [stp_sum n ρ h₀ _ _ ht _ _ rfl hl, vl, F]
  rfl

/-! ### Certificates -/

/-- An instance of the relation with index `j`: a coefficient, `j`, and the exponents put in. -/
private abbrev Inst := ℤ × ℕ × List (List ℕ)

private def inst (s : List (List ℕ)) : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | i + 3 => s.getD i []

private def mulL (d : ℤ) (σ : ℕ → List ℕ) (L : Lc) : Lc := L.map fun e => (d * e.1, subT σ e.2)

private def insts (G : List Lc) (I : List Inst) : Lc :=
  I.flatMap fun i => mulL (-i.1) (inst i.2.2) (G.getD i.2.1 [])

private lemma ev_mulL (n : ℕ) (ρ : ℕ → ℕ) (d : ℤ) (σ : ℕ → List ℕ) (L : Lc) :
    ev n ρ (mulL d σ L) = d * ev n (pull ρ σ) L := by
  induction L with
  | nil => simp [mulL, ev]
  | cons e L ih =>
    have : mulL d σ (e :: L) = (d * e.1, subT σ e.2) :: mulL d σ L := rfl
    rw [this, ev_cons, ih, ev_cons, vl_subT]
    ring

private def Valid (G : List Lc) (n : ℕ) : Prop := ∀ g ∈ G, ∀ ρ : ℕ → ℕ, ρ 0 = 1 → ev n ρ g = 0

private lemma ev_insts {G : List Lc} {n : ℕ} (hG : Valid G n) (ρ : ℕ → ℕ) (h₀ : ρ 0 = 1)
    (I : List Inst) : ev n ρ (insts G I) = 0 := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have : insts G (i :: I) = mulL (-i.1) (inst i.2.2) (G.getD i.2.1 []) ++ insts G I := by
      simp [insts]
    rw [this, ev_append, ih, ev_mulL, add_zero]
    by_cases hj : i.2.1 < G.length
    · have hg : G.getD i.2.1 [] ∈ G := by simp [List.getD_eq_getElem?_getD, hj]
      rw [hG _ hg _ (by simpa [pull, inst] using h₀), mul_zero]
    · have hg : G.getD i.2.1 [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj)]
      rw [hg]
      simp [ev]

/-- What settles the sum over one exponent: telescoping terms `W (p + 1, r) - W (p, r + 1)`,
exchanges `W (r, p) - W (p, r)`, and instances of the relations. -/
private abbrev VCert := Lc × Lc × List Inst

private def upP (j : ℕ) : List ℕ := bif j.beq 1 then [1, 0] else [j]
private def upR (j : ℕ) : List ℕ := bif j.beq 2 then [2, 0] else [j]
private def swp (j : ℕ) : List ℕ := bif j.beq 1 then [2] else bif j.beq 2 then [1] else [j]
private def toP (k j : ℕ) : List ℕ := bif j.beq 1 then [k] else bif j.beq 2 then [] else [j]
private def toR (k j : ℕ) : List ℕ := bif j.beq 1 then [] else bif j.beq 2 then [k] else [j]

private def pointwise (v : VCert) : Lc :=
  mulL 1 upP v.1 ++ (mulL (-1) upR v.1 ++ (mulL 1 swp v.2.1 ++ mulL (-1) (fun j => [j]) v.2.1))

private def bdry (k : ℕ) (v : VCert) : Lc := mulL (-1) (toP k) v.1 ++ mulL 1 (toR k) v.1

private def part (k : ℕ) (E : List (ℕ × ℤ × Tm)) : Lc :=
  (E.filter fun e => e.1.beq k).map Prod.snd

private def go (G : List Lc) (I : List Inst) : ℕ → List (ℕ × ℤ × Tm) → Lc → List VCert → Bool
  | _, E, B, [] => E.all (fun e => e.1.beq 0) && isZ (E.map Prod.snd ++ (B ++ insts G I))
  | k, E, B, v :: vs => isZ (part k E ++ (pointwise v ++ insts G v.2.2)) &&
      go G I (k + 1) (E.filter fun e => !e.1.beq k) (bdry k v ++ B) vs

private def ents (g : Lc) : List (ℕ × ℤ × Tm) :=
  g.flatMap fun e => (stp e.2.1 e.2.2.1 [] e.2.2.2).map fun s => (s.1, e.1, s.2)

private def okR (G : List Lc) (g : Lc) (vs : List VCert) (I : List Inst) : Bool :=
  g.all (fun e => e.2.2.1.blt 4 && okA e.2.2.2) && ((g.map Prod.fst).sum == 0 &&
    go G I 3 (ents g) [] vs)

private abbrev Cert := List (Lc × List VCert × List Inst)

private def check (C : Cert) : Bool :=
  C.all fun e => okR (C.map Prod.fst) e.1 e.2.1 e.2.2

private lemma ex_pull (ρ : ℕ → ℕ) (p r : ℕ) (h₀ : ρ 0 = 1) :
    pull (ex ρ p r) upP = ex ρ (p + 1) r ∧ pull (ex ρ p r) upR = ex ρ p (r + 1) ∧
      pull (ex ρ p r) swp = ex ρ r p ∧ pull (ex ρ p r) (fun j => [j]) = ex ρ p r := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;>
    rcases j with _ | _ | _ | j <;>
    simp [pull, upP, upR, swp, ex, h₀, Nat.beq]

private lemma ex_ends (ρ : ℕ → ℕ) (k : ℕ) :
    pull ρ (toP k) = ex ρ (ρ k) 0 ∧ pull ρ (toR k) = ex ρ 0 (ρ k) := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩ <;>
    rcases j with _ | _ | _ | j <;> simp [pull, toP, toR, ex, Nat.beq]

private lemma sum_tele (w : ℕ → ℕ → ℤ) (N : ℕ) :
    ∑ p ∈ range N, (w (p + 1) (N - 1 - p) - w p (N - 1 - p + 1)) = w N 0 - w 0 N := by
  have h : ∀ p ∈ range N, w (p + 1) (N - 1 - p) - w p (N - 1 - p + 1) =
      w (p + 1) (N - (p + 1)) - w p (N - p) := fun p hp => by
    have := mem_range.mp hp
    rw [show N - 1 - p = N - (p + 1) by omega, show N - (p + 1) + 1 = N - p by omega]
  rw [sum_congr rfl h, sum_range_sub (fun p => w p (N - p))]
  simp

private lemma sum_part {G : List Lc} {n : ℕ} (hG : Valid G n) (ρ : ℕ → ℕ) (h₀ : ρ 0 = 1) (k : ℕ)
    (L : Lc) (v : VCert) (h : isZ (L ++ (pointwise v ++ insts G v.2.2)) = true) :
    ∑ p ∈ range (ρ k), ev n (ex ρ p (ρ k - 1 - p)) L = ev n ρ (bdry k v) := by
  have hz (p : ℕ) : ev n (ex ρ p (ρ k - 1 - p)) L =
      (ev n (ex ρ p (ρ k - 1 - p + 1)) v.1 - ev n (ex ρ (p + 1) (ρ k - 1 - p)) v.1) +
      (ev n (ex ρ p (ρ k - 1 - p)) v.2.1 - ev n (ex ρ (ρ k - 1 - p) p) v.2.1) := by
    have h₁ := ev_of_isZ h n (ex ρ p (ρ k - 1 - p))
    obtain ⟨e₁, e₂, e₃, e₄⟩ := ex_pull ρ p (ρ k - 1 - p) h₀
    rw [ev_append, ev_append, ev_insts hG _ (by rw [ex_of_ne _ _ _ (by simp) (by simp), h₀]),
      pointwise, ev_append, ev_append, ev_append, ev_mulL, ev_mulL, ev_mulL, ev_mulL, e₁, e₂, e₃,
      e₄] at h₁
    linarith
  have ht := sum_tele (fun p r => ev n (ex ρ p r) v.1) (ρ k)
  have hs : ∑ p ∈ range (ρ k), ev n (ex ρ (ρ k - 1 - p) p) v.2.1 =
      ∑ p ∈ range (ρ k), ev n (ex ρ p (ρ k - 1 - p)) v.2.1 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun p hp => ?_
    have := mem_range.mp hp
    rw [show ρ k - 1 - (ρ k - 1 - p) = p by omega]
  rw [sum_sub_distrib] at ht
  rw [sum_congr rfl fun p _ => hz p, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hs, bdry,
    ev_append, ev_mulL, ev_mulL, (ex_ends ρ k).1, (ex_ends ρ k).2]
  linarith

private def tot (n : ℕ) (ρ : ℕ → ℕ) (E : List (ℕ × ℤ × Tm)) : ℤ :=
  (E.map fun e => e.2.1 * ct n ρ (e.1, e.2.2)).sum

private lemma tot_split (n : ℕ) (ρ : ℕ → ℕ) (k : ℕ) (E : List (ℕ × ℤ × Tm)) :
    tot n ρ E = tot n ρ (E.filter fun e => e.1.beq k) + tot n ρ (E.filter fun e => !e.1.beq k) := by
  induction E with
  | nil => simp [tot]
  | cons e E ih =>
    simp only [tot] at ih ⊢
    cases h : e.1.beq k <;> simp [h, ih] <;> ring

private lemma tot_part (n : ℕ) (ρ : ℕ → ℕ) {k : ℕ} (hk : k ≠ 0) (E : List (ℕ × ℤ × Tm)) :
    tot n ρ (E.filter fun e => e.1.beq k) =
      ∑ p ∈ range (ρ k), ev n (ex ρ p (ρ k - 1 - p)) (part k E) := by
  induction E with
  | nil => simp [tot, part, ev]
  | cons e E ih =>
    simp only [tot, part] at ih ⊢
    cases h : e.1.beq k
    · simpa [h] using ih
    · have he : e.1 = k := Nat.eq_of_beq_eq_true h
      simp only [h, List.filter_cons_of_pos, List.map_cons, List.sum_cons, ih, ev_cons]
      rw [sum_add_distrib, ← mul_sum, ct, he, ite_eq_right hk]

private lemma tot_zero (n : ℕ) (ρ : ℕ → ℕ) {E : List (ℕ × ℤ × Tm)}
    (h : (E.all fun e => e.1.beq 0) = true) : tot n ρ E = ev n ρ (E.map Prod.snd) := by
  rw [tot, ev, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have : e.1 = 0 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp h e he)
  simp [ct, this]

private lemma go_sound {G : List Lc} {n : ℕ} (hG : Valid G n) (ρ : ℕ → ℕ) (h₀ : ρ 0 = 1)
    (I : List Inst) (vs : List VCert) (k : ℕ) (hk : k ≠ 0) (E : List (ℕ × ℤ × Tm)) (B : Lc)
    (h : go G I k E B vs = true) : tot n ρ E + ev n ρ B = 0 := by
  induction vs generalizing k E B with
  | nil =>
    simp only [go, Bool.and_eq_true] at h
    have := ev_of_isZ h.2 n ρ
    rw [ev_append, ev_append, ev_insts hG ρ h₀] at this
    rw [tot_zero n ρ h.1]
    linarith
  | cons v vs ih =>
    simp only [go, Bool.and_eq_true] at h
    have h₁ := ih (k + 1) (by omega) _ _ h.2
    have h₂ := sum_part hG ρ h₀ k _ v h.1
    rw [ev_append] at h₁
    rw [tot_split n ρ k, tot_part n ρ hk, h₂]
    linarith

private lemma valid_of_check {C : Cert} (h : check C = true) (n : ℕ) :
    Valid (C.map Prod.fst) n := by
  have hC (g : Lc) (hg : g ∈ C.map Prod.fst) : ∃ vs I, okR (C.map Prod.fst) g vs I = true := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact ⟨e.2.1, e.2.2, List.all_eq_true.mp h e he⟩
  induction n with
  | zero =>
    intro g hg ρ _
    obtain ⟨vs, I, h⟩ := hC g hg
    simp only [okR, Bool.and_eq_true] at h
    simpa [ev, vl, F] using h.2.1
  | succ n ih =>
    intro g hg ρ h₀
    obtain ⟨vs, I, h⟩ := hC g hg
    simp only [okR, Bool.and_eq_true] at h
    have h₁ := go_sound ih ρ h₀ I vs 3 (by decide) _ _ h.2.2
    have h₂ : ev (n + 1) ρ g = tot n ρ (ents g) := by
      have hall := List.all_eq_true.mp h.1
      clear h h₁ hg
      induction g with
      | nil => rfl
      | cons e g ihg =>
        have he := hall e (by simp)
        simp only [Bool.and_eq_true] at he
        have hs : ents (e :: g) = ((stp e.2.1 e.2.2.1 [] e.2.2.2).map fun s => (s.1, e.1, s.2)) ++
          ents g := by simp [ents]
        rw [ev_cons, ihg fun x hx => hall x (by simp [hx]), hs,
          vl_succ n ρ h₀ e.2 (by simpa [Nat.blt_eq] using he.1) he.2]
        simp only [tot, List.map_append, List.sum_append, List.map_map]
        rw [← List.sum_map_mul_left]
        rfl
    rw [h₂]
    simpa [ev] using h₁

private def start (a : ℕ) : Tm := (a, 3, [3])

private def joins (a b : ℕ) (C : Cert) : Bool :=
  check C && (isZ ((1, start a) :: (-1, start b) :: insts (C.map Prod.fst) [(1, 0, [])]) ||
    isZ ((1, start a) :: (-1, start b) :: insts (C.map Prod.fst) [(-1, 0, [])]))

private lemma same_of_joins {a b : ℕ} {C : Cert} (h : joins a b C = true) : Same a b := by
  intro n
  simp only [joins, Bool.and_eq_true, Bool.or_eq_true] at h
  have hG := valid_of_check h.1 n
  have hv (m : ℕ) : vl n (fun _ => 1) (start m) = count m n := by
    rw [vl, count, ← F_eq_total]
    rfl
  have key (i : Inst) (hz : isZ ((1, start a) :: (-1, start b) ::
      insts (C.map Prod.fst) [i]) = true) : count a n = count b n := by
    have := ev_of_isZ hz n fun _ => 1
    rw [ev_cons, ev_cons, ev_insts hG _ rfl, hv, hv] at this
    have h' : (count a n : ℤ) = count b n := by linarith
    exact_mod_cast h'
  exact h.2.elim (key _) (key _)

/-! ### Packed certificates

The certificates are stored as base-`32` digits, `72` digits to a numeral, below a leading digit
`1`. The parsers pass what they read to a continuation. -/

private def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => bif n.beq 1 then [] else n % 32 :: digits k (n / 32)

private abbrev Parser (α : Type) := List ℕ → (α → List ℕ → Bool) → Bool

private def digit : Parser ℕ
  | [], _ => false
  | d :: s, k => k d s

private def many {α : Type} (p : Parser α) : ℕ → Parser (List α)
  | 0, s, k => k [] s
  | n + 1, s, k => p s fun x s => many p n s fun l s => k (x :: l) s

private def listOf {α : Type} (p : Parser α) : Parser (List α) := fun s k =>
  digit s fun n s => many p n s k

private def coef : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => 2
  | 3 => -2
  | 4 => 3
  | 5 => -3
  | 6 => 4
  | _ => -4

/-- One term: the coefficient and the top slot, then the length of the word and the choice between
the masks `a` and `b`, then the word. -/
private def term (a b : ℕ) : Parser (ℤ × Tm) := fun s k =>
  digit s fun c s => digit s fun l s => many digit (l / 2) s fun w s =>
    k (coef (c % 8), (bif (l % 2).beq 1 then b else a), c / 8, w) s

private def relInst : Parser Inst := fun s k =>
  digit s fun c s => digit s fun j s => many (listOf digit) (c / 8) s fun e s =>
    k (coef (c % 8), j, e) s

private def vcert (a b : ℕ) : Parser VCert := fun s k =>
  listOf (term a b) s fun t s => listOf (term a b) s fun u s => listOf relInst s fun i s =>
    k (t, u, i) s

private def entry (a b : ℕ) : Parser (Lc × List VCert × List Inst) := fun s k =>
  listOf (term a b) s fun g s => listOf (vcert a b) s fun v s => listOf relInst s fun i s =>
    k (g, v, i) s

/-- Read one certificate for each pair and check it. -/
private def checkAll : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | e :: l, s => listOf (entry e.1 e.2) s fun C s => joins e.1 e.2 C && checkAll l s

private def Sound {α : Type} (p : Parser α) : Prop :=
  ∀ s k, p s k = true → ∃ x s', k x s' = true

private lemma sound_digit : Sound digit := fun s k h => by
  cases s with
  | nil => simp [digit] at h
  | cons d s => exact ⟨d, s, h⟩

private lemma sound_many {α : Type} {p : Parser α} (hp : Sound p) (n : ℕ) : Sound (many p n) := by
  induction n with
  | zero => exact fun s k h => ⟨[], s, h⟩
  | succ n ih =>
    intro s k h
    obtain ⟨x, s₁, h₁⟩ := hp _ _ h
    obtain ⟨l, s₂, h₂⟩ := ih _ _ h₁
    exact ⟨_, _, h₂⟩

private lemma sound_listOf {α : Type} {p : Parser α} (hp : Sound p) : Sound (listOf p) :=
  fun s k h => by
    obtain ⟨n, s₁, h₁⟩ := sound_digit _ _ h
    exact sound_many hp n _ _ h₁

private lemma sound_term (a b : ℕ) : Sound (term a b) := fun s k h => by
  obtain ⟨c, s₁, h₁⟩ := sound_digit _ _ h
  obtain ⟨l, s₂, h₂⟩ := sound_digit _ _ h₁
  obtain ⟨w, s₃, h₃⟩ := sound_many sound_digit _ _ _ h₂
  exact ⟨_, _, h₃⟩

private lemma sound_relInst : Sound relInst := fun s k h => by
  obtain ⟨c, s₁, h₁⟩ := sound_digit _ _ h
  obtain ⟨j, s₂, h₂⟩ := sound_digit _ _ h₁
  obtain ⟨e, s₃, h₃⟩ := sound_many (sound_listOf sound_digit) _ _ _ h₂
  exact ⟨_, _, h₃⟩

private lemma sound_vcert (a b : ℕ) : Sound (vcert a b) := fun s k h => by
  obtain ⟨t, s₁, h₁⟩ := sound_listOf (sound_term a b) _ _ h
  obtain ⟨u, s₂, h₂⟩ := sound_listOf (sound_term a b) _ _ h₁
  obtain ⟨i, s₃, h₃⟩ := sound_listOf sound_relInst _ _ h₂
  exact ⟨_, _, h₃⟩

private lemma sound_entry (a b : ℕ) : Sound (entry a b) := fun s k h => by
  obtain ⟨g, s₁, h₁⟩ := sound_listOf (sound_term a b) _ _ h
  obtain ⟨v, s₂, h₂⟩ := sound_listOf (sound_vcert a b) _ _ h₁
  obtain ⟨i, s₃, h₃⟩ := sound_listOf sound_relInst _ _ h₂
  exact ⟨_, _, h₃⟩

private lemma same_of_checkAll {l : List (ℕ × ℕ)} {s : List ℕ} (h : checkAll l s = true) :
    ∀ e ∈ l, Same e.1 e.2 := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    obtain ⟨C, s', hC⟩ := sound_listOf (sound_entry e.1 e.2) _ _ h
    simp only [Bool.and_eq_true] at hC
    exact List.forall_mem_cons.mpr ⟨same_of_joins hC.1, ih hC.2⟩

/-- Certificate and pair tables: in `rules`, a pair `(S, P)` means avoiding `S` implies avoiding
`P` (with packed certificates in `ruleCode`); `certPairsA`–`D` (with `certCodeA`–`D`),
`publicPairs`, and `handPairs` record mask pairs with equal avoidance counts. -/
private structure WilfTables where
  rules : List (ℕ × ℕ)
  ruleCode : List ℕ
  certPairsA : List (ℕ × ℕ)
  certCodeA : List ℕ
  certPairsB : List (ℕ × ℕ)
  certCodeB : List ℕ
  certPairsC : List (ℕ × ℕ)
  certCodeC : List ℕ
  certPairsD : List (ℕ × ℕ)
  certCodeD : List ℕ
  publicPairs : List (ℕ × ℕ)
  handPairs : List (ℕ × ℕ)

private def wilfTables : WilfTables where
  rules :=
  [
    (7, 768), (11, 3072), (13, 768), (14, 3072), (21, 768), (22, 256), (25, 1024), (26, 3072), (28,
    1280), (37, 768), (38, 512), (42, 3072), (52, 768), (56, 3072), (69, 768), (70, 1024), (74,
    3072), (84, 1280), (88, 1024), (131, 2560), (133, 768), (134, 2048), (137, 512), (138, 3072),
    (145, 512), (146, 2048), (148, 256), (152, 1024), (161, 512), (162, 2560), (184, 512), (193,
    768), (194, 3072), (209, 1024), (240, 3840), (261, 512), (266, 3072), (280, 1024), (385, 512),
    (386, 2048), (517, 256), (522, 3072), (532, 256), (536, 1024), (642, 2048), (1029, 768), (1034,
    2048), (1044, 256), (1153, 512), (1154, 2048), (2053, 768), (2058, 1024), (2068, 256), (2072,
    1024), (2177, 512)]
  ruleCode :=
  [
    0x18880310d0100841100900800170cb070c91100021a820100432c043244411040318062088400804018f0316445,
    0x10046540464488400804018f031644601063012810080208c03112010000220c011120100042149c35c0429386a,
    0x10b46503464088031110200801115010002d1950d19122188401002328023204421040318062088001110300803,
    0x10080219402190221082018c03104400088818040180432c043244420040200c7818b2230c25408020044540400,
    0x1191221002010063c0c59114612a040100222a020005c3281c3204401888810040088a80800170cb070c9110c42,
    0x1804001043168d680862d1a92200c43408021044024020005a32a1a32244210403180620880010d420080119501,
    0x1144400086a000031204010cb010c91100021202010063c0c591180418c04a08020082300c44804000088300444,
    0x10088300444804001085272602149c88880310d0000c6240841100b00800170cb070c9110041100900800170e0e,
    0x10168020c60092020082300c45804000088300445804001085270d7010a4e1aa2201063012410082300c4480400,
    0x10b8658386488860080430084110c020080111501111220004450c020086580864888400804018f031644601063,
    0x118b2240083180b41804010460188b00800011060088b00800210a4e1ae02149c35444018888180420880580400,
    0x100c0200c60188221802010c021044000446404000b87070a22000454100300c011950119122000424040200c78,
    0x118b2228c2740c02084e80800168ca068c8110001119010002e181c20880311503008213a020005a32a1a322444,
    0x11a02010463404000b445434444880011100008681006008ca808c89100021a020100222a022224420040200c78,
    0x100c41100022a08018060188b81889910801008031e062c89001888800c434080208c880800168ca868c8910062,
    0x10384110c27400622a040088c8080011b8b81b899100023208018060188a01888110c0100860108221804010063,
    0x18880010d410082580824888400804018f0316447184e800c4640801119010002371403710220002232020005c3,
    0x111100188681082201a010002e1960e1922200c4340441100b008001704b070491100022280010d020086580864,
    0x111a0100042149c35c0429386a8880418c05a040208c03116010000220c011160100042149c15c0429382a88803,
    0x1689220004450c0200865808648880010901008031e062c88e020c603500418c058080208c0311a010000220c01,
    0x111601000410c5a9404316a12200c4440c021044034020005c32c1c32444300401180220880208805804000b468,
    0x101a830080208c0311a010000220c0111a0100042149c35c0429386a8880418c059040208c03116010000220c01,
    0x1005a32a1a3224401044024020005a343449100021a80000c48100232a02322440008480804018f031644601063,
    0x18b46a4880418c049040208c03112010000220c0111201000410c5a9404316a12200c434000318902104402c020,
    0x119602192220800010063c0c591180418c05a0083180248080208c03116010000220c0111601000410c5a35a021,
    0x11ae02149c354440104402c020005c383851100621a003109021044024020005c32c1c324440008680004250802,
    0x10000220c011160100042149c98085272222010630160020c602504010460188900800011060088900800210a4e,
    0x10082312020005a343449100021a0001090100c0119501191220800010063c0c591100418c059040208c0311601,
    0x18880010d4000062408021960219222000424040200c7818b22300621a00310902008231a020005a32a1a322440,
    0x111060088900800210a4e4c04293911100621a00018c4810822016010002e1960e1922200822012010002e1c1c2,
    0x12d00418c012404010460188b00800011060088b00800210a4e1ae02149c35444020c6024820104601889008000,
    0x12244300402180420880208805804000b87070a220004450c0200465404644880010901008031e062c88e020c60,
    0x14880418c059040208c03116010000220c011160100042149c9808527222200c4440c021044034020005a32a1a3,
    0x10044540444488400804018f03164470106301a830080208c0311a010000220c0111a01000410c5a35a0218b46a,
    0x11082201a010002d1950d1912200c4340441100b008001688a868889100022280010d0200465404644880010d41,
    0x10c5a35a0218b46a4880418c05a040208c03116010000220c0111601000410c5a25a0218b44a488031110018868,
    0x11894200c45c0c44c880010901008031e062c88a020c603500418c058080208c0311a010000220c0111a0100041,
    0x11085272602149c88880310d0000c624080208c048040008dc5c0dc4c880208804804000b87070a220004340000,
    0x100045400022200010d0300c45c0c44c88400804018f031644701063012410082300c4480400008830044480400,
    0x12a0031110200040088d0080011b8b81b899100621a02010463404000b445434444880010d02008011150111122,
    0x110063c0c59120001046309a0100004100223402000a2e2a22e224430950100040088d0080010b8a80b88910062,
    0x1693222002008c0110440008c8200601806128061204440080200c6018822000454100300c03097030932210020,
    0x1c88a309d00188c810022320200046d2806d2044000446404000b46068822184e800c4540801119010002369703,
    0x10804118d010002e0960e0922200044400021a040180432c043244400086808040104b01049110801008031e062,
    0x1195011912218020100412c041244420040200c7818b22300622200310d020082322020005c32c1c32444018868,
    0x100445804001043168d680862d1a92200c4440c02104402c020005a32a1a3224430040118022088001114300801,
    0x1005a343449100022a0801806010cb010c91100021202010063c0c591200418c05a0c020082300c458040000883,
    0x1088c80800168c0d10440188a82004109d010002e1960e192222002008c011044400c0200c60188220002232020,
    0x168d0d124400086a000031204008ca808c89100021202010063c0c59118613a08010427404000b8650386408800,
    0x180400008830044480400104316a5010c5a84880310d0000c6240841100b00800168ca868c89100411009008001,
    0x1010630168020c60092020082300c45804000088300445804001043168d680862d1a92201063012410082300c44,
    0x10046d2e06d264400082312020005c383851100022200010d0000848180612e06126440008480804018f0316446,
    0x12c02000082084b008002934b093491100621202010464404000b825838248880010c25800621a040008212c020,
    0x10002d1a1a24880011504000021a060184b818499100021a020100222a022224420040200c7818b224000208c61,
    0x14a0218b50910c27400622a042088068040008da5c0da4c8880000031a00010d03004413a022099220004118d01,
    0x1c0c59120613a00018c681082201a0100021134e8089a648883100d20804118c268040000883084d0080020862d,
    0x119500008a818060104478082234440008a810040104b010491100022a0001110300c0311703113221002010063,
    0x118426804001085272602149c88880010465404000b87070a22184e800c4440841100d0080011b8b81b89910000,
    0x1c880010901008031e062c88c309d0000c6540841100d008001105c78082e34444188069040208c613402000044,
    0x1184b000c4340800104258040008dc5c0dc4c880010462404000b4686892200044400021a0001090300c45c0c44,
    0x10804018f03164470004118c2580400010410960100051715117112200c424040208c8808001688a86888910002,
    0x1100621a02010463404000b825838248880011500008880004340c0309703093220004340402008258082488840,
    0x13402000a4d2c24d244430950100040088d008001134b013491100622a0031110200040088d0080011b4b81b499,
    0x1100900800168d0d12440008680000312840184b818499100021202010063c0c59114001046309a010000410022,
    0x11046018890080001106008890080020862d4a0218b509100621a00018c481004118090080011b4b81b49910041,
    0x1404030086580864888200004018f031644400041185010002d1a1a24880010500008031e062c884020c6024820,
    0x110400008031e062c88c0008231a020005c383851100621a003109020082312020005c32c1c3244400086800042,
    0x16a12200c43400621204208805804000b465434644880208804804000b4686892200043500021204008ca808c89,
    0x10000220c0111601000410c5a35a0218b46a4880418c049040208c03112010000220c0111201000410c5a940431,
    0x10082018f031644100041185010002e1c1c28880010500008031e062c884020c602d00418c048080208c0311601,
    0x10800210a4e1ae02149c3544401884a0882200e010002e1960e19222000426040219602192220882018f0316444,
    0x10b445434444880010d4000848100232a02322441104031e062c888020c601d8201046018870080001106008870,
    0x118f031644c00c435040008c4808429125010a4484880168ca868c8910062120200046240421489280852242440,
    0x10006441001188e808c4648800119000088800488180232a02322440008a80004440c0300c45c0c44c884008040,
    0x1100224c0200046e2e06e26440188880802222021488e80a44648801688a8688891000200049800024200011d00,
    0x14052212122005a311d0d188c9100623200311102004444042911d01488c91002d1950d191221854800c4540800,
    0x100051715117112218508080020044980400085c5405c448803100024c00311d0000c6440c01100024c02148849,
    0x118570000401893000c4840c0000c0112601000211b8e808dc648800088614c0214b8e80a5c6488002080112601,
    0x1c0c591180410c2b8008200c4980801100624c021489c9405227212200004180224c02000a2371d111b8c910002,
    0x110463404000b8258382488800115000086808060184b818499100022200010d0100c0219602192221002010063,
    0x100c7818b22400622a020100021a0200046d2e06d264401888800c434080208c880800170cb070c91100621a020,
    0x1489091002d1150d1112200046400001950100c030970309322000032a0001110000868180232a0232244200402,
    0x10b46868922000632a00311102000231a0210a4494042912122005a32a1a322440188a80800118d01085224a021,
    0x1004210b5280842d42440188c80804109d01084294a0210a5091002369703693220000119501085274042932440,
    0x1100021302010cb010c911044100c7818b2220000010a8000032a00011503000233a021084214b501084214b122,
    0x10106300ec10082300c43804000088300443804001085270d7010a4e1aa2200c4250441100700800170cb070c91,
    0x100823012010002d1950d1912200822012010002d1a1a24880010d40000624080119501191220882018f0316445,
    0x1c0c44c88400804018f031644a01063012410082300c4480400008830044480400104316a5010c5a84880310d41,
    0x170a22000465000001088000032206010c478086234440008aa000032204010cb010c9110000191030040300c45,
    0x100c6440c41101300800170c478386234440188a8000632204208808804000b865838648880208807804000b870,
    0x1149c35c0429386a8880418c079040208c0311e010000220c0111e0100042149c9808527222200c403c00311900,
    0x10088300449804001085270c4d8085270c4c8880418c08a0083180278080208c03122010000220c011220100042,
    0x1100022206008060188b81889910801008031e062c892020c604d00418c0011e0020c6009e030082300c4980400,
    0x108001688a868889100023a0001190000064400022208008c474046232440008c800045400022206008ca808c89,
    0x10b4623a1a31192200041199010002d1a1a248803115001888810822022010002d1950d1912200c444040208cc8,
    0x1c8984188089040208c6144020000441842880400104316a5010c5a84880311d0000c6440062220620880880400,
    0x13c020005a32a1a322440008c82800000c88180612e0612644000064500021a04008ca808c8910801008031e062,
    0x1080011b4b81b499100024a0000008460801184e808c264880208808804000b46868922000632200310d0210440,
    0x1404316a1220106301e810082300c4780400008830044780400104218b568084316a9221854800c4640841100f0,
    0x16992200c4940c203c840104603c020005a309d0d184c91106201e4100823184f0080001106109e01000410c5a9,
    0x15c0831011010822184f008002208213c02000a2369d111b4c91000218570184079080208c07804000846d3a023,
    0x10b87070a2200c4250441100900800170cb070c911000018d000084a100432c04324441104031e062c88c020861,
    0x11085272602149c88880418c04a040208c03112010000220c01112010004210a4e5c042149ca888020880580400,
    0x11c020005a32a1a3224400084c080232a02322441104031e062c8884188049040208c6124020000441842480400,
    0x11002010063c0c591300418c03b040208c0310e010000220c0110e01000410c5a35a0218b46a488031094110440,
    0x1100023a0000008560802188f010c46888001190000065508021960219222000032a0001110300c031170311322,
    0x1000632a04208808804000b86583864888020880a804000b87070a221852800c444084110110080011b8b81b899,
    0x1122010000220c01122010004210a4e5c042149ca8886102240188e810041181100800170c478386234440188c8,
    0x120c2144020008429393010a4e44440008615c061022420082302201000221b8f010dc68880418c08a040208c03,
    0x1c0c591240410c2b8106202a02104430a2010004410428804001486e3c24371a2220c4044820104630a20100002,
    0x10004118d010002e1c1c2888c0000444080300c25c0c24c880011500008880004340c0219602192221002010063,
    0x1008682004309e02184d1100622a00311102104403c020005c32c1c324440188880804118d010002e0960e09222,
    0x10b8613c1c309a2220c403c8201046309e010000220c213c020008429393010a4e4444000908000032200011100,
    0x100c25c0c24c880000c88000435080119501191221002010063c0c59128031210000c6440062220620880780400,
    0x1004613a023099220082201e010002d1a1a24880018c8800c4340841100d00800168ca868c89114000006440803,
    0x11802780083180d4100411806234020000441802234020008218b46b4043168d491000242800000844000019103,
    0x140c41101300800168c27434613244020c603c82010460188f00800011060088f0080020862d4a0218b50910083,
    0x100047800831802780c0208c03126010000220c0112601000410c5a30b5010c5a30b12200c484006201e0000c64,
    0x118901109414c042505111002e0960e0922200043500021204010cb010c911044100c7818b22200831813401063,
    0x11098100465404644882208063c0c591100310d410002312022128298084a0a222005c32c1c3244401884808001,
    0x11807608041180621c02000044180221c020008218b46b4043168d49100621282208803804000b4654346448800,
    0x17132200046400022a00000c88180432c0432444000064400021a040180622e062264420040200c7818b2240083,
    0x1005c12c1c1244400002322022128f0109468880170e0e14440188681004109d011084a4c042129111002371703,
    0x144440188c8000632204000465404425053010941444400b865838648880311101000232a022128298084a0a222,
    0x1264420040200c7818b223000001088000032200011103000233a0221084253602108425322200442139301084e,
    0x17132200c434040208c6808001688a868889100022a00010d0200c01195011912200044400021a040180622e062,
    0x180864888400804018f031644d00c45400621a04010465404000b4654346448803111020080010d010002371703,
    0x1344400b825838248880011103008020960209222000474180000888180612e06126440008a80004440c0300865,
    0x12004309e02184d1100622a00311102004444044a09e02504d11002e1960e1922200c4440401111011282780941,
    0x10a222005c309e0e184d110c2b400623a0400080112a01000236970369322000400095000049400024200000c88,
    0x1696126922218528080020044a80400089a5809a48880310002540031210000c6440c0110002540225042980941,
    0x1000401895000c4940c0000c0112a01000221b4f010da6888000886154022534f0129a6888002080112a0100052,
    0x40410c2c8008200c4a808011006254022505a9809416a22200004180225402000a4369e121b4d11000218590]
  certPairsA :=
  [
    (4024, 2965), (1869, 909), (2994, 909), (2004, 909), (2861, 909), (2893, 909), (3930, 909),
    (3960, 909), (945, 909), (1641, 909), (2995, 4081), (2965, 4017), (3883, 1369), (3885, 1369),
    (4018, 1369), (4021, 3871), (3887, 1885), (3964, 1885), (3899, 1885), (3961, 1885), (3931,
    1885), (4081, 2983), (4082, 2983), (1876, 820), (787, 803), (1363, 819), (1379, 819), (547,
    818), (3928, 3896), (4017, 1884), (1369, 2957), (2963, 3897), (3869, 3870), (3880, 3876), (2962,
    2857), (3884, 3892), (3875, 2854), (3859, 2854)]
  certCodeA :=
  [
    0x1088011202010062c0c7911000088480852440945888016890e1c44000c78104b110001000021206018b031e443,
    0x100c5818f2220c2340402084680804620021109c6038650880310901008211a020005c3241c32c4410040210023,
    0x1084214a10130ca1084216990e1942200c424040208468084293202008da4c38658882008022404611002240402,
    0x100c0500c03113031ec2300c04484031e8432c42308c200804280461104030080300c5818f22300680804008868,
    0x100c7a10cb108c231002010062c0c7911ca20112200844908658846118062220200002213869809c33cdc328062,
    0x120063c88800802200461100621a0200002213869809c33cdc3280640002640805004450082480c4018f6300d21,
    0x119621184610040210023088201804018062c0c7911c20280031190300001138268382488c7908c042882010041,
    0x1100401048018f2200c44404000044270d30138679b86500c013206028042080a010c9018f61180602242018f42,
    0x11e8432c42308c01220601002222063c88221004018b031e447100a000c4640c000044e19a0e192231e423010a2,
    0x14a10130ca1084216990e1942200c4440c02084a80842932020085a2321c32c4430040112023088013240540803,
    0x1c88400002018062c0c7911c03119030952300c212a0210a4c8080216910270cf070cb3180a818040088a808421,
    0x140c02084a80842932020085a2321c32c44300401120230880132405408031e8432c42308c01220601002222063,
    0x10952300c212a0210a4c8080216910270cf070cb3180a818040088a8084214a10130ca1084216990e1942200c44,
    0x119403300a2080601849818f61180602242018f4219621184610040214023088201804018062c0c791240311903,
    0x1085181089708c83380201006109b02112a1188651008910042248432c42308c031110100001109c34c04e19e6e,
    0x122063c8822180011206018b031e449100031210500c00004610b5181b49918f611888508800009083002028061,
    0x1321c32c44400401100230880142407408031e8432c42308c031090100446404000b82483444488012a08010022,
    0x12cc6309d04008213a02009480084216980e194220002232020005c203441100622a080104274040129001085a2,
    0x1c0024004480804018f021c061264012040100c7818b2218062420613a480184274040129001085a4009c33c1c3,
    0x11002e1c1c288820000424002240c03097021c0422444124481004031e062c8860188480800008870185a6c8da4,
    0x1180820040110043088611a042108010002d19101100422c5a22a4800850100c5818f222000110901128b012891,
    0x10800170490688a91100300803100422c440089010080316063c88c0188681084200400085a33202d11d2211422,
    0x126022409c588445490010a02018b031e44628020108021844400c0200c40108a110c010044010c2200c42404a0,
    0x13a1a22a4800087010c22000221202149101005a24386110c000a0012240112080004624042149901118a10846d,
    0x114043088400804018b031e44400c4540022408000042122021689290b4474086120c254840000462c0c24c85a2,
    0x1180201006200845888200802200861108010080316063c8883004020084480c6110c0100802092031844100402,
    0x118f2228c010080316042284430040200c58108b1104010084010c221002010062c0c7911060080401880211422,
    0x168cc868c8910c21010000002110c00008881006008466400421142218c82004011910000845888612040100c58,
    0x10004228443090600804200861110010044440845888600804280861108010080316063c88c3000622204000021,
    0x111102116220802010802184420040200c5818f22300622a02000021688c86888900043090001150400801088c8,
    0x116063c8864000622a04000021688c86888910c21010000002111000008a8180600844640002114221848300401,
    0x118f22400031e0412c4410040112023088001002018062c0c7910c0018f02096220802010a01184400080100c03,
    0x100022138d213867889c588c0010464404000b85070e22080001092008d4300c44c084480c7910cb12040100c58,
    0x1004458040010842149cc908429386d8884293971180031890100823320200044e2404e2c4401886a0882201601,
    0x10004210852732021085273622000632282208807804000884e3404271e2201063016c10082300c458040000883,
    0x1804020002f1e1e2c88200802300841100021202010063c0c591100418c07b040208c0311e010000220c0111e01,
    0x10042808062c0c7910c0418c03904420082300c43804020000220c0110e010080010c737a7031cde8c880208803,
    0x10084008c628040001040104628040014dc4c38409bcb908480188280800200823140200046e261c200de5c8424,
    0x18040010e6213958089c600c639bd7908480188280882108a010002f113011006f2e421200214040316063c8860,
    0x120502094a80802f1e5e2c0801120001050200c7918b021800418c500104308a420084008c62804000104010462,
    0x11acb90a4a93002f1130d1110f1e5a32a4800850100c5818f222000110901094a80802d1a5a2008000884800041,
    0x11114d1952d1a4600044240429220292a4400b44868d2200c43404011050008848105223206b11b014910148ce9,
    0x118440008681002018061260622e4410040214043088400804018b031e44400c4340401109410a48a0a4ab1002d,
    0x11002008c021044308d02108400800170cb008c021122d111240042808063c0c591100008868089448040170a0e,
    0x11a04010801000221c1a32a06d26442090010a02018f031644400c4340842100200044e19e01688c91088110804,
    0x1888011a0201006300c41100224040200c7818b22280621a040108010002d195021806d26442090000800110062,
    0x11a06008c8810cb1108010080316063c8904004011a0420880008d010002e181c2088800802340400085c5409c4,
    0x1005a3221c32c440000231a0210a4c810947888016890e1c440008c81002018061260612e440008a80004440002,
    0x118c690004340c213a021085284084a3c442118f10842d221c12c440188a800c444080008c68084293204251e22,
    0x110021085a8408427262200c46404011190008888105233206b09b0250cf11ac27c900178498784b9100622a000,
    0x11849913827838258900158089009401a08018b031e44c004e801d00008681800119d01084210a58810842129b1,
    0x10000118b430932168cea08ca968cab28c294200200001088880b4674b4654046120062320a1004e91800008c58,
    0x12012800449004cc0048800c465a0060000108888138279882583825904632802b48022600234006252003109a5,
    0x1691031e041284a0188c808000089c13c1c12c4412842301002500680056009d05000893006126063c882508460,
    0x168d290b46740461220010044808c22029601a40312d002200651401085284042932441094c90846169b0369361,
    0x13242118b430b4d8184991b49b0b48808926185280800008444404490b4674b4654100312508008000042122021,
    0x190c61364620844128801008031e0432c061264620902008063c0c59118013a40311d02004214a1010a4c910425,
    0x11bc26c3c24c8c41300621a0201084a4cc4251e42108c79042e196027166e1c0600086b10801220601086780845,
    0x108888000232a4421084a5c0421293018c6b0ab231ac28c0d61364a2108c9808463c441109c34c04e2c06378519,
    0x10850100c5818f223800318d0100842129731084a4c842108c99042270cf0109c7989c580c40000434806222060,
    0x12888028423400221204318d68c084a0a6210852948c2129d233932129507160a34942379301101c32c42d2a480,
    0x1c0c635a3231acd8084214ad6108529404293a4c008c6f3606f265e2c0440085a7585a543469380620a061124c0,
    0x10b621084295a0210a52908527418011bc9878b22138298842d3a02d2a5a341801120a030060004624046318d6a,
    0x118c9818b21095611a023014a0080220046110000c052200d0608048004682000118d0118c6b4606359b221084a,
    0x1109414c4210a529184253a467264252a0e2c14692846f2604203865885a5490010a02018b031e4473000112040,
    0x14a02149d260046379b037932f160420042d3ac2d2a1a349c03105030892600025510050846800442408631ad18,
    0x17930f1644270531085a7405a54b468300224002541803000231202318c6b560631ad1918d66c04210a56b08429,
    0x168c22000180a4401a0c10090008d04000231a02318d68c0c6b36442109416c4210852b404214a5210a4e830023,
    0x98000890200c64c0c59084ab08d01180a0004454044a20029284400b840]
  certPairsB :=
  [
    (3898, 917), (1937, 1308), (1940, 1308), (1577, 1308), (1321, 1308), (3932, 1821), (3989, 1821),
    (3867, 1821), (1881, 1821), (3871, 4026), (1885, 4026), (2983, 4026), (803, 550), (1831, 1366),
    (1815, 1366), (819, 1877), (1941, 969), (3933, 2998), (4028, 2998), (3901, 2998), (4019, 2998),
    (3902, 2998), (3934, 2998), (3935, 2999), (4085, 2999), (3903, 2999), (4083, 2999), (3965,
    2999), (3951, 2999), (3966, 2999), (4086, 2999), (1879, 1847), (1910, 1847), (1895, 1847),
    (1837, 681), (1969, 681), (1972, 681), (2005, 941), (1901, 941), (1001, 941), (3962, 941), (949,
    941), (4087, 3967), (3987, 2454), (4022, 2967), (2009, 1949), (4027, 3999), (4089, 3999), (4029,
    3999), (1989, 1492), (1997, 1500), (4030, 4023), (4091, 4031), (521, 265)]
  certCodeB :=
  [
    0x10842d1990d1916169103004681084008c8808902116630004118501000227160e09622100010a04018b031e444,
    0x13806e28443080a8009600916131403093021120311723184810040316063c88c0188680802922c21499420948b,
    0x130062220611204000023138f81b8bb138a11b8a070c0518404504c111003093831fc430844418448080000884e,
    0x1100601889810490188b918c240802018b031e44800c4540c226080000462139381b8bf189c7009c508dc503862,
    0x100c44c0844b88223404311062004ca004e90152400844b084490c423e46308c4508865308010085010c2218080,
    0x171c02714237140e188c0188c8184a81000008c4e3e06e2ec4e2846e281c3014612a02000022138e01b8a111001,
    0x10004448028400a8180403804124023220622e4630902008062c0c791280311d0309582000011884e4e06e2fc62,
    0x1184a8100224a0200042169803714220002222020005c20344110c010084010c22100200880218440008e9004cc,
    0x13a001220400046440402310010b824934644b841180623200311102004444040129001089c1341a32244018928,
    0x108928080016880e1844018908184a800c4948884000234b00112522008c52842d1918169023138f91b8a120062,
    0x1000221a020005c203861108010044010c22200a0300011a0402804124023220622e4630902008062c0c7913c00,
    0x110c03580401002119901110a2188600a5c00a1c00a1403a001524c730ce0088860888218847c8c61188a110ca6,
    0x1121020044348400089c1341c124dc300c613a02000022138e01b8a1100021a000121061002341002104d008883,
    0x100023109c9c0dc5f8c4e3804e2846e281c3118031250309d0200443604000b824a0dc5c89c50b861200621a003,
    0x118f6218c20234250000272040200210846a404443844408866230020080108468404443886418062520613b040,
    0x118b031e44568403139003a8014a801430c5300000842168d4868c8918f6218020280ea0052a0050c3148008884,
    0x11002118062c0c7911480080420086110c0100c60108a11080410803113021006318c61080422c0630884008440,
    0x1000222202251201005c28386110024408020082480c6110024408020084480c611000222440100422c06308860,
    0x109080080420086110c0100c60108a1100254080400c01191021006318c61080422c063088400844018b031e446,
    0x10888100046414030084480c61110210084580c6110c020042300c5818f22400622a0200002168cc868c8900043,
    0x100021688c8688890004309000088c8080017080e18445004021004308880080630084508860004e81002222063,
    0x168d0e10440008480042810063c0c5910c4008040084a8188220802008d02104420040200c7818b22180623a020,
    0x1085a543824888200802340441100224040200c7818b2218001105010a4a80802d1a1c288800088280852540401,
    0x15a4801882818042088028040008de4c044070cb10b4a9200214040316063c88810040110901085274094134440,
    0x11e44418020088011844020c6015060100411806214020000441802214020008631cdeac044010a4e1ae210862d,
    0x100883004428040010842939501085272e2200c4140c021044014020005c324022009c588445490010a02018b03,
    0x11082200a010002e192021004e2c4222a4800850100c5818f2220c010044010c220106300a810082300c4280400,
    0x108c68080017080e1844020c60150201046018850080001106008850080021085272a0210a4e5c4401882800468,
    0x110a010000220c0110a0100042149c990c737a32008c0208802804000b87278b2008c001050100c7818b2218002,
    0x10085008c2200023404611088121420224602804224041240432c4234902008062c0c791180418c029040208c03,
    0x1488400804018b031e444110242840448c8500824a0865884650808018888080000884e1a60270cf370ca018c01,
    0x18852548c0178b01101c12c5a3490010a02018b031e44318020108420962108c6008042240412c4410040210023,
    0x108042004691100200803100412c4430040214023488400804018b031e445000000844200401105011ac9812827,
    0x116063c888300402096011ac201880100c24c00411b46300400008258046b188010880316063c88800000108860,
    0x11a4420040200c5818f22280000042218040100620082588800088280852440525488016890d1a4420002140803,
    0x10804210825884230802018b031e44220020108420962108c600802240841110030080111102096220802010801,
    0x100c5818f221880100803100412c44000001088400804018b031e4430802010a420962108c2008062c0c7910820,
    0x100c5818f221880100842104b10846000850108221002010062c0c7910c400804018b0209622000000844200402,
    0x1c886200402108412c4211840100448108221002010062c0c7910c4008022108258842308020108011044200402,
    0x11005008001138901080e19621090010a02018b031e44310020089420962108c200804280449108010080316063,
    0x1090010a02018b031e4430106300a810082300c428040000883004428040010842939501085272e2200c4140441,
    0x100a810082300c428040000883004428040010842939501085272e2200c41404411005008001138900890e19621,
    0x11282010463404000884e3404271e2200c414040208c4808001138900880e19621090010a02018b031e44501063,
    0x1188900800011060088900800210842149ce8084210a4e7c44000c626044110090080011084e440421393110062,
    0x11884808425404000b8248382588880180401880109522004480804018b031e44601063012c020c602404010460,
    0x110a0209621095240802018b031e447184a80842540400089c40382508880180401880109422180200880118440,
    0x111040008c9004a8180422484209e211846200c0200c24c08448842508460208010085008c22180801086018498,
    0x109621095240802018b031e44700c4640c25488212a0200044e09e0e0966d1806309501084a8080010b4a0704a1,
    0x1008c9004a8180422484209e21184630080200c581089110490084a1208010085008c22180801006018b0209202,
    0x1088400804018b031e44400c4640c25488212a0200044e09e0e0966d1806309501084a8080010b4a0704a111040,
    0x100461100224040200c5818f22200621a0200002213829809c13cdc1280621006910042240412c4410040214023,
    0x140461100224040200c5818f2228c23404211a0200044e201c1284401884808423404000b824838258882008042,
    0x110062c0c791106122021091010002e0900e094221802008801184401884808424404000b824838258886008022,
    0x1404211a0210a4c8084a4484216910e0942200c42404211a02149101005a2221c12c44100401120230880112020,
    0x1280600992510802092031ec23104240112100c7a104b108c61010200804280461108030040300c5818f2238c23,
    0x10040200c5818f221800208cc8080011389070491114402244010890104b110062220200002213829809c13cdc1,
    0x169e014b8e9100211a4291814308802934b08b8a910022400200862200c5818f22288010085010c220000008442,
    0x100021100211a02a181230880170c0d1844410401109011ac26c05223ac400bc24c0840688ab1800110c218044a,
    0x1280211202910143088016880e184400a021089014880a18440089a480448104b170c240042808062c0c7910c00,
    0x12002122020005c203861100000042200424404000b85070e2200c010002d121a308800109000850200c5818f22,
    0x10086008c22180400846018b031e445000000844310401091000046318000005c303461108000852200c5818f22,
    0x10b44068c22000000b86068c2200468004480042918062c0c791100000021110010085008c22200200890118440,
    0x1804000b86480dc5c880010461404000b85070e22004480042810062c0c791100012020005c2834611000240400,
    0x14040200c5818f222906200e410082318470080001106108e0100042149c8808527262200c42400620a04208803,
    0x1404000b84070c22184880842440400089c4009c50880310901008211a02030c210b86480dc5c88000002110022,
    0x100021108010080316063c88630040112043888000002110c02008011202200825884240802018b031e44400424,
    0x100c4018c22000474180300c021920219622280801806008c8808ca9108010080316063c8981004011202308800,
    0x1888c21804010c8010ca110029400025200012165110430180108cc8084800846748c612104100c60088a110c41,
    0x1000211082168d2868ca918c6400c4841022000010880168ce868ca918c2400c4740c020044b404000b86483865,
    0x1089680800170c8070ca110028400625208118480004a40042168cc868c8b0b480088011950318cc01892820c40,
    0x11856818040]
  certPairsC :=
  [
    (3920, 3888), (3936, 3888), (1353, 913), (3896, 913), (2345, 913), (291, 275), (3868, 1305),
    (2956, 1868), (3890, 1868), (3922, 1868), (2978, 1868), (3882, 1868), (3861, 1868), (3877,
    1868), (1884, 4020), (2957, 4020), (2979, 4020), (3886, 2982), (3879, 2982), (3863, 2982),
    (3017, 2985), (3947, 2989), (3021, 2989), (3049, 2989), (2997, 2989), (3041, 2855), (3956,
    2855), (3939, 2981), (3925, 2981), (3891, 2981), (3923, 2981), (3942, 2981), (3893, 2981),
    (3941, 2981), (3927, 3045), (3943, 3045), (3958, 3045), (3895, 3045), (3985, 1820), (3986,
    1820), (3881, 1820), (3937, 3889), (3938, 3889)]
  certCodeC :=
  [
    0x11100310501004415046b11bc318d69c8c6b3ec6b2e48319cf819cb8105e22686f2e5e3c8c010a02018b031e442,
    0x109b4318d69c8c6b3ec6b2e4a319cf819cb8105e12686f2e5e3c8c0010d0100c44c0c24c88011202010062c0c79,
    0x1241a22206d2e4422c4800850100c5818f22280621a0200002f1130f0932200c4240401109400886a10d623686b,
    0x1108236976400c4340400118800844e19a0e19262710031082008880108b110062224031058008d031002000443,
    0x16910300c610048909801120a018b011910309722116240802018b031e44500c4150023408420800110c906888a,
    0x169f0309723697240880122c011206008c88089231e8612ec80188480802922c21499420948b0842d1990d19161,
    0x110584098010a0011a441180011049068c881b4b9108b1200214040316063c89201888800489080600002316061,
    0x1188681a0010002e09201110011046d2e4803a00010d20008c8180232202220c2200c012b0011b403119603ac03,
    0x100c4640c8040040005a32202220463c0da5c910000c4540900080011382680da5c888208022200412044402000,
    0x108800109010080316063c88a810402090021162200c474200408d0008001109c1440222042200da5c9040004c9,
    0x11000218e6f460639bd3910c234040208c68080010b880138a11004110090084681000178b0f1e4410040110043,
    0x100c40108b1108010080316063c88c020c602480418c6820c4340c0208c03112011886810000110600889008468,
    0x118040000231002d19d2d195021848400c0200c40108a110c010084010c22100012a06018062260232a44400c02,
    0x1400220a0431acd818d67c880178b0f1e4400044140429200200b44070c2200042400214080316063c8860188a8,
    0x14086359b01491031acf91802f161e3c88000882808524404016890e18440008480042810062c0c7910c0000462,
    0x112043588d80a4464052440c635a72418ce7c042f1130d111037972e184800850100c5818f221800008c4800441,
    0x112c0010d0300c24c042440c65c88612040100c5818f2220001109010a4880802d121c308803105010044140022,
    0x13e06319cf819cb91046d2606f2e5e3c3861200621202008429420210852a48821095080846d260216992208801,
    0x10004340c01191010910319722184810040316063c88a01240000c4340c0110d0008849104214a10318d69c8c6b,
    0x138f261806168c881bcb978f0e184801884808021499010842952441084a8404253204168c88085a6488220044b,
    0x12e4430902008062c0c79114000e02110c23400621a061124812042340422488214990318d69c8c6b3e06319cf8,
    0x11e1c309003109010084a340421094a8884211910108c68082e19202138d1104400896000868180432404224063,
    0x140001c04221846800c4340c224902408468084491084a340631ad3918d67c0c6339f071e4c300c2e192037972f,
    0x17972f1e1c309000115041080211202104d018cb910c240004340842008648082480c65c88612040100c5818f22,
    0x110802108d01089018cb910c24184a800c4341c23084c80884a340631ad3918d67c0c6339f071e4c300c2e19203,
    0x11848200025480622a060088c8088425220318d69c8c6b3e06319cf819cb91044e09a037972f1e1c30900011904,
    0x1104800040200c7818b2220001c04222002000466404421094a80c635a7231acf8188c508422138d01bcb978f0e,
    0x18844120001008031e062c8880004434044a2c0200b870708221002010e02104400086810040104b018b0311322,
    0x10002010063c0c591100310d0200800004422c04e19a2e1920110482004021c022088011a040100412c062c0864,
    0x100c5818f22200621a040100000884580c2d3646d2602209040080438044110023408020082580c581849908824,
    0x14040316063c88830040110023088000046240421499010a4e91002d121a3488600804018802096220004240402,
    0x1084214ad220044271a010b4e9100620a060104224044251a01085294882129d010b86480440104b10b4a920021,
    0x14882129d010b86480840104b10b4a9200214040316063c8883004011002308801120024080008c480884212950,
    0x168c22004480090200023120221084a540210852b48801109c68042d3a4401882800468104224044251a0108529,
    0x10b44068c221846808022504000b86483448704b10b4a9200214040316063c8880004434044a20029284400b840,
    0x1404000b44068c22004480042810062c0c7910c0310d000890200448080011386680002704f108c240002240400,
    0x1184401882808022404000b8648000e09621184800850100c5818f221806212020085010002d1110e0962200021,
    0x108000208011402000a4d2424d2c44000468080016890d1844008022800214080316063c888000448080016880d,
    0x110490108278846120c010082480825888200804280461108010080316063c88e000468080016880d1844018468,
    0x110493109c14c1c12c42318446184c90800008c5810491138278382588461080c31000222c41004a8080a010890,
    0x11049010cb108c240802018b031e44500c4640402000011089010a2213829889c13c080188c9184c91000008c5a,
    0x100c4340402128298084250571108460a6010b865809c13c4410002340803160412c442080244044008d0400c58,
    0x12840008d02080622208008888000231a00110d2310941440421282b8884609e01089c13404e19e2e1960e09624,
    0x130530085c32c04e09e22080011a04018b020962210401220220046820062c084480865884612040100c5818f22,
    0x148c421094a80842505711084232222304f01044271a0270cf170cb0704b1200621a020109414c0421282b88842,
    0x1105011ac46c09413cc400bc44c0440704b3180214040316063c8841000234082018888200222200008c6800443,
    0x108062c0c791080310501004414044212910128278884231a21089c483825888010a82018b031e44200c4140401,
    0x110062260420082598c2008062c0c7910c031050100441404631ad18128279886339b2108de4c000e0966300428,
    0x1005c28344910022500020a04018b031e44300c4240401109011ac46c09413cc400bc44c0840704b31800212020,
    0x10850100c5818f22180621202008848084214a102504f110425324210b488704b11000008c280884a3402149922,
    0x1004424044212910128278884231a21089c4838258880310501004425044251a42504f31002e1920e141c12cc60,
    0x17120e0922200c4140401105011084a4404a09e22108c6884227120e09622004490042a10062c0c7910c0310901,
    0x18884231a21089c483825888200804200871100224040200c5818f2218062120201084a4404251a22108c688422,
    0x1809413c442118d10844e241c12c4410040110043888011202010062c0c7910c031090100442404421291012827,
    0x11084a4404a09e22108c6884227120e0962208020089021c440089010080316063c886018848080221202210948,
    0x13404e09e2200c414042112022128d0128278880170c90000438b825890010a02018b031e44300c424040110901,
    0x111722180201004224063088400804018b031e44500c424004810022120221084a540425053110842322210884e,
    0x121400091020044440c61108030040300c5818f223900100c62188a110c231802010a02184411100200c0309303,
    0x11002122063088000888808524404016890e1844200c050040400c24c0c7918c2218086004031e0622e46300861,
    0x11172318043090012a820100822004124863c8c61180234880100c0316063c892600403188622844308ca000488,
    0x100c45408000044e09a0e09223184430108008042008611006242027004000b8248346448c6010c243002018f03,
    0x10a02018b031e44300c48500621a447004000b824834644844118c0438020108011044600403188622844308c80,
    0x1105010044140001189021ac46c09413404251a0318d69c884a3cca319cf8118b0105e2261c12406f2e5c389001,
    0x188c673e0462c061788980b4881bcb970e240042808062c0c7910c00004624044251a02128f11002e141c388803,
    0x1888010b488138b1100620a00310920089030044140001189021ac46c0429320210a50818c6b4e44251e65108c7,
    0x80224040008c48084214a10210949]
  certPairsD :=
  [
    (3921, 3889), (3897, 3929), (3870, 3929), (4025, 3995), (3957, 2871), (2996, 2993), (1878,
    1846), (2025, 1965), (1893, 1845), (3874, 3857), (3873, 3857), (3876, 3857), (3851, 1865),
    (2857, 1865), (2889, 1865), (801, 785), (1862, 1830), (2961, 2964), (1944, 2964), (3892, 3924),
    (2854, 3924), (3926, 3894), (1545, 2313), (1347, 1299), (1377, 1329), (2825, 1801), (1827,
    1811), (2952, 1864), (1891, 1875), (3842, 3841), (3872, 3856)]
  certCodeD :=
  [
    0x111b02128d01084a440631ad39109479944231e2319cf8118b0185e22604e2406f2e5c3890010a02018b031e443,
    0x11e062c88a00890100023120221094880842526220044e2404e2c4401882800c424802240c0110500004624086b,
    0x10002d11502181a32240120c01008601082200020004401888808c0200800089c5834454385168c892002140403,
    0x11802010c021044500026408030044540c4111001180200044e2c02e2244200021408031e062c88e01888808801,
    0x10b85070c2200042400214080316063c8885000623204000021688e8688a9108200100008001110010086008922,
    0x1312030884e3404e241c2889c33c48000201088024040200c5818f22200000042200c010002d121a34880300400,
    0x171a027120e144427053120068080031090300443404421094a8084252202128d11084a0ae24108464444231a22,
    0x110490184b910e240802018b031e44400d0008d0100c0008c6808842129501084a4404251a221084a0b62400442,
    0x110d0008d2100c0000462c0c2d3e0612e46d2e480004424044a2404a2c4400b85070e2200469088001090300c58,
    0x1488010b4880b4a910c24404411007008448105244052548801138906888870cb168d240042808062c0c7911403,
    0x13c421200831807408041180621c02000044180221c02000842149ca80842939711004808022120210a4c808527,
    0x12c44000468080016890d1844008022800214080316063c88a018888184038080208c03804000884e34042009c3,
    0x1200214040316063c886008488080017080e1844000468080016880d184400848808000208011402000a4d2424d,
    0x100c42804000088300442804001085272202149c988803105010082300a020880280800089c483824838658b871,
    0x13c4800bc5878f220000118501085264084a3c4400b44870e2200042400020a04018b031e4430106300a4100823,
    0x180c6b3e44251e24005e2c3c7910022400020a04018b031e4440000118900004614086359b010a4c818d67c884a,
    0x1005c2838711006212020004634044251a02109498884231e010b824809c58880008848000230a0431acd812826,
    0x14cca70936319cf819cba118b2205e1261c32406f2e44e2c4800850100c5818f222800008c680884a3404251e22,
    0x1109c7809c5890611280311100188280096408468004414002212c211208250cd01ac26c084a340631ad391084a,
    0x1138b120022404011050008849000231206250cd01ac26c0c635a7221084a5c0421293328ce136021784981bcb9,
    0x100468180220a001109200046340c4a19a03584d81084252a0318d69c88425266519c26c042f09302138d01bcb9,
    0x11086588461184020080316063c88e01888808422484234084251a02109498884231e010b824809c58880248068,
    0x122020008c50042270cf070cb3138a018c010086008c2228000119020046440c41088a908c04004890886118062,
    0x11049068c8810cb1688a9200214040316063c8900188c8094010002d19103105a22a423010a0080220046110062,
    0x1989c500c82004a910041208432c44308c600802200861108010044008c22004c800c4741040095230144008001,
    0x1000220920d191020906d11522180a0188c808000089c1341c12444120443010031150100046280211386783865,
    0x10044008c22300e02806010c9010cb1100022206010022220222a4420040200c5818f2268026400623a06018801,
    0x119a02090a218866100024244010486108678884508863214010084010c2200c44404600800168888688a910c01,
    0x110865888611a82000968380a02004210d101048710c8300c4840400118a00844e19e0e1966271403480a010042,
    0x13080012124000011084e1aa0270cd1104821086788845094616202000022138688386488865888602180100824,
    0x10002e09202716220082200e0008848109413404251e22005e2c3c7910022400020a04018b031e4455040018d68,
    0x180842129711000408c0480044180221c042109520b2021084a93622008639bd1818e6f4e440188480882201201,
    0x124020000441802224020008429382a80842939711008318072000424002240c01100900082300c43808421282a,
    0x11c021120410a4c8084294a441094e80844e241a3221c32c42d2a4800850100c5818f2228083180940804118062,
    0x100842149ca808429397110022400481000118901084214a901084295a4400842d3202169d2200c414100210440,
    0x1717020960309322712240042808063c0c59110800804200461100831807408041180621c02000044180221c020,
    0x10b4d91b49810a2400022120225160251222005c38385110021400234000212060004624044251e02128d110023,
    0x1180011890110947804293244008dc5c082580c44c85a4490010a02018f031644500c4340002120400002209603,
    0x12c0412c02109921124840040209601088c9084880892400022120225160149122005c383449100021206000428,
    0x110949809433446b2644251a26108c68842f117027160f165c3244800850100c7818b2221000008480044818042,
    0x1120200046240442129301084a44440089c5809c48880310d201884800448180220a00008c481084a3c06b11f02,
    0x120060100622e04324440008480804018f031644700c4340402109489884a34842118d2085c32404e24dc280c01,
    0x111503008423c0422c04219a2110484000022a060180622e04209a2200001189011094780429324400b87068922,
    0x109a020884e3c04e19a2e1920e0922400c4540402128288084250551108460a2010b864809c134440008c820800,
    0x10a0011a46018b031e446004a8004c92000311904004464000119500088a918842129701084a0aa22108464c446,
    0x18884231e010b865809c5884690808501002004444046b08060000230a022128d0109478880170a0e1c44200002,
    0x1005c3241a32244301000089000852400c7818b22594010044808d2220020108011a440188680804251e0210949,
    0x116462284422002848c000850300c5808c8b1888110c801884809807088000b865834654880310501000232a020,
    0x1188216904538820088a01882230820104a018822000222a020005c2034411002a5100302447100214980119543,
    0x120062520e010000085a33a1a32a462084402244100c601882200c4840c2008503000252082118b0168cca68c8f,
    0x1004631a00210023186001082310a0300004100411860100053713337170200468004010c00100a0300c5918f02,
    0x1080017082e18040188680104308a020004671c031acce5e0402080208c5008002138801b881989c7c8e6e3e080,
    0x1138b1100620a0201080110e0010462508031acc9c842f1130e092037972e1c4800850100c5818f223000208c68,
    0x10082300c45808031acce5e4202080208c7008002989c6c49c48c82e3407371f2400c424040208c880800113890,
    0x10044580400149c4849c58880018c4a08002180011960100022138d0109c78880410c2381062120401080118c70,
    0x1005080052a3008010c9010cb1100022a0801806008c8808ca9108010080316063c89400082300c458040000883,
    0x170c911882218086104020900318440188a820043004000b46443465488820806200c6110c010044008c22004e8,
    0x1909c5088613002740062420c018002314010886480c431386783865989c50086031026000623a0600002270cd0,
    0x11000178b0f1e441004011004308800109010080316063c88801892800528100023142108c4213867888658b865,
    0x10082810062c0c791100120c43804020004308c4380402000041004118e01000439b8d81cdc7c8800108211c020,
    0x100e010004008870084214a1010042d2202e2a4400084008870000230a0431acd818d67c880178b0f1e44008900,
    0x118440080228040200c5818f221800008c0380421499010a4e910004100221c0210a628404028b4888b8a910002,
    0x1161e3c880100450000414080316063c88600084008c6280402000041004118a010005371313717220802008802,
    0x15a1014c46840a435a62254869890028bc8893cb11000110022800011850218d66c05233206359f2250cf12002f,
    0x12002f161e3c880100450000414080316063c88600002300a01085264084a3c4400104008850010230045010623,
    0x13e480010400885008e614a30398949c88029b4989b8b91000110022800011850218d66c0d613606359f23588f9,
    0x200044008a00004614086359b03584d818d67c8d62]
  publicPairs :=
  [
    (240, 210), (210, 15), (2602, 3296), (1170, 1037), (141, 92), (15, 184), (60, 30), (102, 106),
    (3296, 2722), (1037, 2061), (2181, 2132), (1122, 2152), (13, 73), (92, 154), (184, 154), (76,
    140), (138, 74), (42, 74), (142, 78), (226, 78), (3280, 3098), (30, 139), (194, 70), (46, 166),
    (202, 170), (106, 170), (2104, 2136), (197, 165), (108, 172), (2722, 2698), (3268, 1674), (1217,
    2194), (2061, 2200), (2241, 2055), (2116, 2180), (1097, 2121), (2248, 2216), (2152, 2216),
    (2148, 2212), (2076, 1155), (1096, 1160), (1128, 1192), (1074, 1106), (3136, 3200), (3168,
    3232), (3180, 3244), (2592, 2688), (2600, 2696), (2628, 2692), (2636, 2700), (2656, 2752),
    (2660, 2724), (3812, 3788)]
  handPairs :=
  [
    (3304, 3274), (2764, 3274), (4016, 2978), (780, 3845), (1909, 823), (2120, 2184), (2058, 2184),
    (1092, 2184), (2088, 2184), (1090, 2184), (1058, 2184), (816, 2184), (355, 339), (3845, 3857),
    (865, 849), (1289, 2313), (3012, 2914)]


private lemma same_rules : ∀ e ∈ wilfTables.rules.map fun r => (r.1, r.1 ||| r.2), Same e.1 e.2 :=
  same_of_checkAll (s := wilfTables.ruleCode.flatMap (digits 80)) (by decide +kernel)

private lemma same_certPairsA : ∀ e ∈ wilfTables.certPairsA, Same e.1 e.2 :=
  same_of_checkAll (s := wilfTables.certCodeA.flatMap (digits 80)) (by decide +kernel)

private lemma same_certPairsB : ∀ e ∈ wilfTables.certPairsB, Same e.1 e.2 :=
  same_of_checkAll (s := wilfTables.certCodeB.flatMap (digits 80)) (by decide +kernel)

private lemma same_certPairsC : ∀ e ∈ wilfTables.certPairsC, Same e.1 e.2 :=
  same_of_checkAll (s := wilfTables.certCodeC.flatMap (digits 80)) (by decide +kernel)

private lemma same_certPairsD : ∀ e ∈ wilfTables.certPairsD, Same e.1 e.2 :=
  same_of_checkAll (s := wilfTables.certCodeD.flatMap (digits 80)) (by decide +kernel)

/-! ### Implied patterns and reversed bars -/

private lemma good_mono {a b n : ℕ} {e : Fin n → ℕ × Bool}
    (h : ∀ i, a.testBit i = true → b.testBit i = true) (hb : Good b [3] 3 e) :
    Good a [3] 3 e := by
  refine ⟨hb.1, fun i j hij => Bool.eq_false_iff.mpr fun ha => ?_⟩
  exact Bool.eq_false_iff.mp (hb.2 i j hij) (h _ ha)

private lemma good_or (m P : ℕ) {n : ℕ} (e : Fin n → ℕ × Bool) :
    Good (m ||| P) [3] 3 e ↔ Good m [3] 3 e ∧ Good P [3] 3 e := by
  simp only [Good, bad, Nat.testBit_or, Bool.or_eq_false_iff]
  grind

private lemma good_of_same {S P : ℕ} (h : Same S (S ||| P)) {n : ℕ} {e : Fin n → ℕ × Bool}
    (he : Good S [3] 3 e) : Good P [3] 3 e := by
  have hfin : {e : Fin n → ℕ × Bool | Good S [3] 3 e}.Finite :=
    Set.finite_coe_iff.mp (instFiniteGood S [3] 3 n)
  have hcard (a : ℕ) : {e : Fin n → ℕ × Bool | Good a [3] 3 e}.ncard = count a n := by
    rw [count, ← card_good, ← Nat.card_coe_set_eq]
    rfl
  have heq : {e : Fin n → ℕ × Bool | Good (S ||| P) [3] 3 e} = {e | Good S [3] 3 e} :=
    Set.eq_of_subset_of_ncard_le (fun e he => ((good_or S P e).mp he).1)
      (by rw [hcard, hcard, h n]) hfin
  exact ((good_or S P e).mp (heq.symm ▸ he : e ∈ {e | Good (S ||| P) [3] 3 e})).2

/-- When avoiding `S` forces avoiding `P`, one pattern of `P` may be added to any `m ⊇ S`. -/
private lemma same_add {S P m p : ℕ} (h : Same S (S ||| P)) (hp : P.testBit p = true)
    (hm : ∀ i, S.testBit i = true → m.testBit i = true) : Same m (m ||| 2 ^ p) := by
  intro n
  rw [count, count, ← card_good, ← card_good]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
  rw [good_or]
  refine ⟨fun he => ⟨he, good_mono (fun i hi => ?_) (good_of_same h (good_mono hm he))⟩,
    fun he => he.1⟩
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
  exact hi ▸ hp

/-- Reverse both bars of every pattern. -/
private def flip (m : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.shiftLeft (Nat.land m 273) 3) (Nat.shiftLeft (Nat.land m 546) 1))
    (Nat.lor (Nat.land (Nat.shiftRight m 1) 546) (Nat.land (Nat.shiftRight m 3) 273))

private lemma bad_flip (m : ℕ) (o : Ordering) (a b : Bool) :
    bad (flip m) o (!a) (!b) = bad m o a b := by
  have h : flip m = ((m &&& 273) <<< 3 ||| (m &&& 546) <<< 1) |||
    ((m >>> 1 &&& 546) ||| (m >>> 3 &&& 273)) := rfl
  rw [bad, bad, h]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  cases o <;> cases a <;> cases b <;> simp [code, Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma same_flip (m : ℕ) : Same m (flip m) := by
  intro n
  rw [count, count, ← card_good, ← card_good]
  let f : (Fin n → ℕ × Bool) ≃ (Fin n → ℕ × Bool) :=
    Function.Involutive.toPerm (fun e i => ((e i).1, !(e i).2)) fun e => by simp
  refine Nat.card_congr (f.subtypeEquiv fun e => ?_)
  have hs (x b) : (([3] : List Slot).getD x 3).has b = true := by
    have h₃ : ([3] : List Slot).getD x 3 = 3 := by rcases x with _ | x <;> simp
    rw [h₃]
    cases b <;> decide
  have hf (i : Fin n) : f e i = ((e i).1, !(e i).2) := rfl
  simp only [Good, hs, hf, bad_flip]

private lemma Same.trans {a b c : ℕ} (h : Same a b) (h' : Same b c) : Same a c := fun n =>
  (h n).trans (h' n)

private lemma Same.symm {a b : ℕ} (h : Same a b) : Same b a := fun n => (h n).symm

/-! ### Words written as runs

For the remaining pairs the words that occur consist of a few blocks of equal letters, and the
counts are found by induction from their one-letter recurrences. -/

/-- The word with `r.1` copies of `r.2` for each `r` in `l`. -/
private def run (l : List (ℕ × ℕ)) : List ℕ := l.flatMap fun r => List.replicate r.1 r.2

private lemma run_cons (r : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    run (r :: l) = List.replicate r.1 r.2 ++ run l := by simp [run]

private lemma run_append (l r : List (ℕ × ℕ)) : run (l ++ r) = run l ++ run r := by simp [run]

/-- Drop the runs of `0` and join adjacent runs of the same letter. -/
private def tidy : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (k, x) :: l => if x = 0 then tidy l else
    match tidy l with
    | [] => [(k, x)]
    | (j, y) :: r => if x = y then (k + j, x) :: r else (k, x) :: (j, y) :: r

private lemma filt_tidy (l : List (ℕ × ℕ)) : filt (run (tidy l)) = filt (run l) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨k, x⟩ := r
    rw [tidy, run_cons]
    split_ifs with hx
    · rw [ih, hx]
      simp [filt, List.filter_append]
    · simp only [filt, List.filter_append] at ih ⊢
      rw [← ih]
      split
      · rename_i h
        simp [h, run]
      · split_ifs with hxy
        · rename_i j y r h
          rw [h, run_cons, run_cons, hxy, ← List.filter_append, ← List.append_assoc,
            List.replicate_append_replicate]
        · rename_i j y r h
          rw [h, run_cons (k, x), List.filter_append]

private def kr (m o c : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.map fun r => (r.1, kl m o c r.2)

private lemma run_kr (m o c : ℕ) (l : List (ℕ × ℕ)) :
    run (kr m o c l) = (run l).map (kl m o c) := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [run_cons, List.map_append, ← ih, List.map_replicate, kr, List.map_cons,
      run_cons, kr]

private lemma kr_nil (m o c : ℕ) : kr m o c [] = [] := rfl

private lemma kr_cons (m o c k x : ℕ) (l : List (ℕ × ℕ)) :
    kr m o c ((k, x) :: l) = (k, kl m o c x) :: kr m o c l := rfl

/-- The count after a letter with bar `c` on `x`, or `0` when that bar is not allowed there. -/
private def put (m n t c : ℕ) (L : List (ℕ × ℕ)) (x : ℕ) (R : List (ℕ × ℕ)) : ℤ :=
  if x.testBit c then
    F m n (run (tidy (kr m 2 c L ++ (1, kl m 1 c x) :: (kr m 0 c R ++ [(1, kl m 0 c t)]))))
      (kl m 0 c t) else 0

private def sumRuns (f : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℤ) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → ℤ
  | _, [] => 0
  | L, (k, x) :: R => (∑ p ∈ range k, f (L ++ [(p, x)]) x ((k - 1 - p, x) :: R)) +
      sumRuns f (L ++ [(k, x)]) R

private lemma F_run_succ (m n t : ℕ) (l : List (ℕ × ℕ)) :
    F m (n + 1) (run l) t = sumRuns (fun L x R => put m n t 0 L x R + put m n t 1 L x R) [] l := by
  have key (L R : List (ℕ × ℕ)) : walk (fun L x R =>
      (if x.testBit 0 then F m n (nx m 0 L x R t) (kl m 0 0 t) else 0) +
      (if x.testBit 1 then F m n (nx m 1 L x R t) (kl m 0 1 t) else 0)) (run L) (run R) =
      sumRuns (fun L x R => put m n t 0 L x R + put m n t 1 L x R) L R := by
    induction R generalizing L with
    | nil => rfl
    | cons r R ih =>
      obtain ⟨k, x⟩ := r
      have hp (c : ℕ) (L' R' : List (ℕ × ℕ)) : put m n t c L' x R' =
          if x.testBit c then F m n (nx m c (run L') x (run R') t) (kl m 0 c t) else 0 := by
        rw [put, ← F_filt, filt_tidy, F_filt, run_append, run_cons, run_append, run_kr, run_kr]
        rfl
      have hr (L : List (ℕ × ℕ)) (j : ℕ) : run (L ++ [(j, x)]) = run L ++ List.replicate j x := by
        rw [run_append, run_cons]
        simp [run]
      rw [run_cons, walk_append, walk_replicate, sumRuns, ← ih, hr]
      simp only [hp, hr, run_cons]
  exact key [] l

private lemma F_zero (m : ℕ) (w : List ℕ) (t : ℕ) : F m 0 w t = 1 := rfl

private lemma sum_flip (k : ℕ) (f : ℕ → ℤ) : ∑ p ∈ range k, f (k - 1 - p) = ∑ p ∈ range k, f p :=
  sum_range_reflect f k

private lemma same_of_run {a b : ℕ} (h : ∀ n, F a n (run [(1, 3)]) 3 = F b n (run [(1, 3)]) 3) :
    Same a b := fun n => by
  have := h n
  rw [show run [(1, 3)] = [3] from rfl, F_eq_total, F_eq_total] at this
  exact_mod_cast this

private lemma bits : Nat.testBit 1 0 = true ∧ Nat.testBit 1 1 = false ∧ Nat.testBit 2 0 = false ∧
    Nat.testBit 2 1 = true ∧ Nat.testBit 3 0 = true ∧ Nat.testBit 3 1 = true := by decide

private lemma run_zero (x : ℕ) (l : List (ℕ × ℕ)) : run ((0, x) :: l) = run l := by
  simp [run_cons]

private lemma run_zero' (r : ℕ × ℕ) (x : ℕ) : run [r, (0, x)] = run [r] := by simp [run]

private lemma sum_to {k : ℕ} {f g : ℕ → ℤ} (h : ∀ p < k, f p = g (k - 1 - p)) :
    ∑ p ∈ range k, f p = ∑ p ∈ range k, g p := by
  rw [← sum_flip k g]
  exact sum_congr rfl fun p hp => h p (mem_range.mp hp)

/-- Expand one letter of `F` on a word written as runs with explicit letters. -/
local macro "expand" : tactic => `(tactic|
  (rw [F_run_succ]; simp [sumRuns, put, kr_nil, kr_cons, tidy, kl, bits, run_zero, run_zero']))

/-! #### Ballot numbers -/

private def bal : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => ∑ i ∈ range k, bal n (i + 2)

private lemma bal_succ (n k : ℕ) : bal (n + 1) (k + 1) = bal (n + 1) k + bal n (k + 2) := by
  simp [bal, sum_range_succ]

private lemma F_bal {m x : ℕ} (h : ∀ n k, F m (n + 1) (run [(k, x)]) x =
    ∑ p ∈ range k, F m n (run [(1 + (k - 1 - p + 1), x)]) x) (n k : ℕ) :
    F m n (run [(k, x)]) x = bal n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [h, bal]
    exact sum_to fun p _ => by rw [ih]; exact congrArg (bal n) (by omega)

private lemma F_2978 (n k : ℕ) : F 2978 n (run [(k, 1), (1, 3)]) 3 = bal n (k + 2) := by
  have hb := F_bal (m := 2978) (x := 1) fun n k => by expand
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h₁ : bal (n + 1) (k + 2) =
        ∑ p ∈ range k, bal n (k - 1 - p + 3) + bal n 2 + bal n (k + 3) := by
      rw [bal_succ, bal, sum_range_succ', sum_flip k fun i => bal n (i + 3)]
    rw [h₁]
    expand
    simp only [hb, ih]
    rw [← add_assoc]
    congr 2
    exact sum_congr rfl fun p _ => congrArg (bal n) (by omega)

private lemma bal_two_mul (n k : ℕ) : bal (n + 1) (2 * k) =
    ∑ i ∈ range k, (bal n (2 * (i + 1)) + bal n (2 * (i + 1) + 1)) := by
  induction k with
  | zero => simp [bal]
  | succ k ih =>
    rw [sum_range_succ, ← ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, bal_succ, bal_succ]
    ring_nf

private lemma F_4016 (n k : ℕ) : F 4016 n (run [(k, 3)]) 3 = bal n (2 * k) ∧
    F 4016 n (run [(1, 1), (k, 3)]) 3 = bal n (2 * k + 1) := by
  induction n generalizing k with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hs : ∑ p ∈ range k, (bal n (2 * (k - 1 - p + 1)) + bal n (2 * (k - 1 - p + 1) + 1)) =
        bal (n + 1) (2 * k) := by
      rw [bal_two_mul, sum_flip k fun i => bal n (2 * (i + 1)) + bal n (2 * (i + 1) + 1)]
    constructor
    · expand
      simp only [(ih _).1, (ih _).2]
      exact hs
    · expand
      simp only [(ih _).1, (ih _).2]
      rw [hs, bal_succ, add_comm]
      rfl

private lemma same_4016 : Same 4016 2978 := same_of_run fun n => by
  rw [(F_4016 n 1).1, ← run_zero 1, F_2978]

private def cb : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, j => 2 * cb n (j + 1) + bal (n + 1) j

private lemma cb_add_bal (n j : ℕ) : cb n (j + 1) + bal n (j + 1) = 2 * cb n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [cb, cb, bal_succ]
    linear_combination 2 * ih (j + 1)

private lemma cb_succ (n j : ℕ) : cb (n + 1) (j + 1) = cb (n + 1) j + cb n (j + 2) := by
  rw [cb, cb, bal_succ]
  linear_combination cb_add_bal n (j + 1)

private lemma F_3845 (n j : ℕ) : F 3845 n (run [(1, 3), (j, 2)]) 2 = cb n j := by
  have hb := F_bal (m := 3845) (x := 2) fun n k => by expand
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [cb, ← hb, F_run_succ (l := [(j, 2)])]
    expand
    simp only [ih]
    ring

private lemma F_3845_start (n : ℕ) : F 3845 n (run [(1, 3)]) 3 = cb n 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    expand
    simp only [F_3845, cb, bal]
    simp [two_mul]

private lemma F_3857 (n k : ℕ) :
    F 3857 n (run [(k + 1, 3)]) 3 = (k + 1) * cb n k - k * bal n (k + 1) := by
  have hb := F_bal (m := 3857) (x := 2) fun n k => by expand
  induction n generalizing k with
  | zero => simp [F_zero, cb, bal]
  | succ n ih =>
    have hs (k : ℕ) : ∑ i ∈ range (k + 1), (bal n (i + 2) + ((i + 1 + 1) * cb n (i + 1) -
        (i + 1) * bal n (i + 2))) = (k + 1) * cb (n + 1) k - k * bal (n + 1) (k + 1) := by
      induction k with
      | zero => simp [cb, bal]
      | succ k ihk =>
        rw [sum_range_succ, ihk, cb_succ, bal_succ n (k + 1)]
        have h : cb (n + 1) k = 2 * cb n (k + 1) + bal (n + 1) k := rfl
        have h' := cb_add_bal n (k + 1)
        have h'' := bal_succ n k
        push_cast
        linear_combination (-1) * h + h' + h''
    rw [← hs]
    expand
    refine sum_to fun p hp => ?_
    rw [hb, show 1 + (k - p + 1) = k + 1 - 1 - p + 1 + 1 by omega, ih]
    push_cast
    rfl

private lemma same_3857 : Same 3857 3845 := same_of_run fun n => by
  rw [F_3845_start, F_3857 n 0]
  simp

private def tw : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => 2 * ∑ i ∈ range k, tw n (i + 1)

private lemma tw_succ (n k : ℕ) : tw (n + 1) (k + 1) = tw (n + 1) k + 2 * tw n (k + 1) := by
  simp [tw, sum_range_succ, mul_add]

private lemma F_780 (n k : ℕ) : F 780 n (run [(k, 3)]) 0 = tw n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    expand
    simp only [ih]
    rw [sum_add_distrib, sum_to (g := fun i => tw n (i + 1)) fun p _ => congrArg (tw n) (by omega),
      tw, two_mul]

private lemma F_780_succ (n k : ℕ) : F 780 (n + 1) (run [(k, 3)]) 3 =
    ∑ i ∈ range k, (F 780 n (run [(i + 2, 3)]) 3 + tw n (i + 1)) := by
  expand
  simp only [F_780]
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  exact sum_to fun p _ => by rw [show 1 + (k - 1 - p + 1) = k - 1 - p + 2 by omega]

private lemma F_780_rec (n k : ℕ) : F 780 (n + 1) (run [(k + 1, 3)]) 3 =
    4 * F 780 n (run [(k + 1, 3)]) 3 + tw (n + 1) k - 2 * bal n (k + 1) := by
  induction n generalizing k with
  | zero =>
    rw [F_780_succ]
    simp [F_zero, tw, bal]
    ring
  | succ n ih =>
    have h₁ : 2 * ∑ i ∈ range (k + 1), tw (n + 1) (i + 1) =
        tw (n + 2) k + 2 * tw (n + 1) (k + 1) := by rw [← tw_succ]; rfl
    have h₂ : tw (n + 1) (k + 1) = 2 * ∑ i ∈ range (k + 1), tw n (i + 1) := rfl
    have h₃ : bal (n + 1) (k + 1) = ∑ i ∈ range (k + 1), bal n (i + 2) := rfl
    rw [F_780_succ, F_780_succ n, sum_congr rfl fun i _ => by rw [ih (i + 1)]]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    linear_combination h₁ + 2 * h₂ + 2 * h₃

private lemma same_780 : Same 780 3845 := same_of_run fun n => by
  rw [F_3845_start]
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := F_780_rec n 0
    rw [zero_add] at h
    have h₁ : tw (n + 1) 0 = 0 := by simp [tw]
    have h₂ : cb (n + 1) 0 = 2 * cb n 1 := by simp [cb, bal]
    rw [h, ih, h₁, h₂]
    linear_combination (-2) * cb_add_bal n 0

/-! #### Powers of two and factorials -/

private def low : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => ∑ i ∈ range k, low n (i + 1)

private lemma low_succ (n k : ℕ) : low (n + 1) (k + 1) = low (n + 1) k + low n (k + 1) := by
  simp [low, sum_range_succ]

private lemma low_one (n : ℕ) : low n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [low, ih]

private lemma F_two_pow {m t : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ n, F m (n + 1) (run l) t = F m n (run l) t + F m n (run l) t) (n : ℕ) :
    F m n (run l) t = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [h, ih]
    ring

private lemma F_line {m x : ℕ} (h : ∀ n k, F m (n + 1) (run [(1, 3), (k, x)]) x =
    F m n (run [(1, 3), (k + 1, x)]) x + (k + 1) * 2 ^ n) (n k : ℕ) :
    F m n (run [(1, 3), (k, x)]) x = (k + 2) * 2 ^ n - n - k - 1 := by
  induction n generalizing k with
  | zero =>
    rw [F_zero]
    push_cast
    ring
  | succ n ih =>
    rw [h, ih]
    push_cast
    ring

private lemma F_1289 (n k : ℕ) : F 1289 (n + 1) (run [(1, 3), (k, 2)]) 2 =
    2 * F 1289 n (run [(1, 3), (k, 2)]) 2 + low (n + 1) k + n := by
  have h₁ := F_two_pow (m := 1289) (t := 0) (l := [(1, 3)]) fun n => by expand
  have h₂ (n k : ℕ) : F 1289 n (run [(k, 2)]) 0 = low n k := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      expand
      simp only [ih, low]
  have h₃ (n k : ℕ) : F 1289 (n + 1) (run [(1, 3), (k, 2)]) 2 =
      F 1289 n (run [(1, 3), (k + 1, 2)]) 2 + 2 ^ n + (low (n + 1) (k + 1) - 1) := by
    have h : low (n + 1) (k + 1) - 1 = ∑ i ∈ range k, low n (i + 2) := by
      rw [low, sum_range_succ', low_one]
      ring
    rw [h]
    expand
    simp only [h₁, h₂]
    congr 1
    exact sum_congr rfl fun p _ => congrArg (low n) (by omega)
  induction n generalizing k with
  | zero =>
    rw [h₃]
    simp [F_zero, low]
  | succ n ih =>
    rw [h₃, ih, h₃ n, low_succ (n + 1) k]
    push_cast
    ring

private lemma same_1289 : Same 1289 2313 := same_of_run fun n => by
  cases n with
  | zero => rfl
  | succ n =>
    have a₁ := F_two_pow (m := 1289) (t := 0) (l := [(1, 3)]) fun n => by expand
    have a₂ := F_two_pow (m := 1289) (t := 0) (l := [(1, 2), (1, 1)]) fun n => by expand
    have a₃ := F_line (m := 1289) (x := 1) fun n k => by
      expand
      rw [a₁, a₂]
      ring
    have b₁ := F_two_pow (m := 2313) (t := 0) (l := [(1, 3)]) fun n => by expand
    have b₂ := F_two_pow (m := 2313) (t := 0) (l := [(1, 2), (1, 1)]) fun n => by expand
    have b₃ := F_two_pow (m := 2313) (t := 0) (l := [(1, 1), (1, 2)]) fun n => by expand
    have b₄ := F_line (m := 2313) (x := 1) fun n k => by
      expand
      rw [b₁, b₂]
      ring
    have b₅ := F_line (m := 2313) (x := 2) fun n k => by
      expand
      rw [b₁, b₃]
      ring
    have h (n : ℕ) : F 1289 n (run [(1, 3), (1, 2)]) 2 = 3 * 2 ^ n - n - 2 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [F_1289, ih, low_one]
        push_cast
        ring
    have e₁ : F 1289 (n + 1) (run [(1, 3)]) 3 = F 1289 n (run [(1, 3), (1, 2)]) 2 +
        F 1289 n (run [(1, 3), (1, 1)]) 1 := by expand
    have e₂ : F 2313 (n + 1) (run [(1, 3)]) 3 = F 2313 n (run [(1, 3), (1, 2)]) 2 +
        F 2313 n (run [(1, 3), (1, 1)]) 1 := by expand
    rw [e₁, e₂, h, a₃, b₄, b₅]
    push_cast
    ring

/-- The rising factorial `a (a + 1) ⋯ (a + n - 1)`. -/
private def rise : ℕ → ℤ → ℤ
  | 0, _ => 1
  | n + 1, a => a * rise n (a + 1)

private lemma rise_succ (n : ℕ) (a : ℤ) : rise (n + 1) a = rise n a * (a + n) := by
  induction n generalizing a with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise, ih, rise]
    push_cast
    ring

private lemma F_rise {m : ℕ} (h : ∀ n k, F m (n + 1) (run [(k, 2)]) 2 =
    k * F m n (run [(k + 1, 2)]) 2) (n k : ℕ) : F m n (run [(k, 2)]) 2 = rise n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [h, ih, rise]
    push_cast
    rfl

private lemma sum_same {k : ℕ} {f : ℕ → ℤ} {c : ℤ} (h : ∀ p < k, f p = c) :
    ∑ p ∈ range k, f p = k * c := by
  rw [sum_congr rfl fun p hp => h p (mem_range.mp hp)]
  simp

private lemma same_823 : Same 823 1909 := same_of_run fun n => by
  have h₀ (n : ℕ) : F 823 n (run []) 0 = if n = 0 then 1 else 0 := by
    cases n <;> simp [run, F, walk]
  have h₁ (n : ℕ) : F 1909 n (run []) 0 = if n = 0 then 1 else 0 := by
    cases n <;> simp [run, F, walk]
  have h₂ := F_rise (m := 1909) fun n k => by
    expand
    exact sum_same fun p _ => by rw [show p + (1 + (k - 1 - p + 1)) = k + 1 by omega]
  have h₃ (n k : ℕ) : F 823 (n + 1) (run [(1, 3), (k, 2)]) 2 =
      (if n = 0 then 1 else 0) + (k + 1) * F 823 n (run [(1, 3), (k + 1, 2)]) 2 := by
    rw [← h₀]
    expand
    rw [sum_same fun p _ => by rw [show p + (1 + (k - 1 - p + 1)) = k + 1 by omega]]
    ring
  have h₄ (n k : ℕ) : F 823 (n + 1) (run [(1, 3), (k, 2)]) 2 = rise n (k + 1) * (k + n + 2) := by
    induction n generalizing k with
    | zero =>
      rw [h₃, F_zero, rise]
      push_cast
      simp
      ring
    | succ n ih =>
      rw [h₃, ih, rise]
      push_cast
      simp
      ring_nf
  cases n with
  | zero => rfl
  | succ n =>
    have e₁ : F 823 (n + 1) (run [(1, 3)]) 3 = F 823 n (run []) 0 +
        F 823 n (run [(1, 3), (1, 2)]) 2 := by expand
    have e₂ : F 1909 (n + 1) (run [(1, 3)]) 3 = F 1909 n (run [(1, 2)]) 2 +
        F 1909 n (run [(2, 2)]) 2 := by expand
    rw [e₁, e₂, h₀, h₂, h₂]
    cases n with
    | zero => rfl
    | succ n =>
      rw [h₄, rise_succ n ((2 : ℕ) : ℤ), rise]
      push_cast
      simp
      ring_nf

private lemma F_816 (n k : ℕ) : F 816 n (run [(k, 3)]) 3 = (n + 1) * rise n k := by
  induction n generalizing k with
  | zero => simp [F_zero, rise]
  | succ n ih =>
    have h (k : ℕ) : ∑ i ∈ range k, F 816 n (run [(i + 1, 3)]) 3 = rise (n + 1) k := by
      induction k with
      | zero => simp [rise]
      | succ k ihk =>
        rw [sum_range_succ, ihk, ih, rise_succ n ((k + 1 : ℕ) : ℤ), rise]
        push_cast
        ring
    expand
    rw [sum_add_distrib, sum_to (g := fun i => F 816 n (run [(i + 1, 3)]) 3) fun p _ => rfl, h,
      sum_same fun p _ => by rw [show p + (1 + (k - 1 - p + 1)) = k + 1 by omega], ih, rise]
    push_cast
    ring

private lemma count_816 (n : ℕ) : count 816 n = Nat.factorial (n + 1) := by
  have hr (n a : ℕ) : rise n (a + 1) * Nat.factorial a = Nat.factorial (a + n) := by
    induction n generalizing a with
    | zero => simp [rise]
    | succ n ih =>
      have := ih (a + 1)
      rw [Nat.factorial_succ, show a + 1 + n = a + (n + 1) by ring] at this
      rw [rise, ← this]
      push_cast
      ring
  have h := F_816 n 1
  rw [show run [(1, 3)] = [3] from rfl, F_eq_total] at h
  have h' : rise n 1 = Nat.factorial n := by simpa using hr n 0
  have : (count 816 n : ℤ) = (Nat.factorial (n + 1) : ℕ) := by
    rw [count, h, Nat.factorial_succ]
    push_cast
    rw [h']
  exact_mod_cast this

/-! #### Words over `2` and `3`

In the next two pairs a barred letter acts in the same way for both masks and keeps the word over
`{2, 3}`, while an unbarred letter leaves counts that depend only on its position. -/

private lemma walk_congr {f g : List ℕ → ℕ → List ℕ → ℤ} (L R : List ℕ)
    (h : ∀ A x B, L ++ R = A ++ x :: B → f A x B = g A x B) : walk f L R = walk g L R := by
  induction R generalizing L with
  | nil => rfl
  | cons x R ih =>
    rw [walk, walk, h L x R rfl, ih (L ++ [x]) fun A y B hy => h A y B (by simpa using hy)]

private abbrev Two (l : List ℕ) : Prop := ∀ y ∈ l, y = 2 ∨ y = 3

private lemma map_two {f : ℕ → ℕ} (h₂ : f 2 = 2) (h₃ : f 3 = 2) {l : List ℕ} (hl : Two l) :
    l.map f = List.replicate l.length 2 := by
  refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  rcases hl z hz with rfl | rfl <;> assumption

private lemma map_dead {f : ℕ → ℕ} (h₂ : f 2 = 0) (h₃ : f 3 = 0) {l : List ℕ} (hl : Two l) :
    l.map f = List.replicate l.length 0 := by
  refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  rcases hl z hz with rfl | rfl <;> assumption

/-- If barred letters act alike and unbarred letters leave equal counts, so do all words. -/
private lemma F_two {a b : ℕ} (hk : ∀ o < 3, kl a o 1 = kl b o 1)
    (h₁ : ∀ o < 3, (kl a o 1 2 = 2 ∨ kl a o 1 2 = 3) ∧ (kl a o 1 3 = 2 ∨ kl a o 1 3 = 3))
    (h₀ : ∀ n L R, Two L → Two R →
      F a n (nx a 0 L 3 R 3) (kl a 0 0 3) = F b n (nx b 0 L 3 R 3) (kl b 0 0 3))
    (ht : kl a 0 1 3 = 3) (n : ℕ) (w : List ℕ) (hw : Two w) : F a n w 3 = F b n w 3 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [F, F]
    refine walk_congr _ _ fun L x R hs => ?_
    rw [List.nil_append] at hs
    have hL : Two L := fun y hy => hw y (by simp [hs, hy])
    have hR : Two R := fun y hy => hw y (by simp [hs, hy])
    have hx := hw x (by simp [hs])
    have hn : nx b 1 L x R 3 = nx a 1 L x R 3 := by
      rw [nx, nx, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide)]
    have h₂ (o : ℕ) (ho : o < 3) (z : ℕ) (hz : z = 2 ∨ z = 3) :
        kl a o 1 z = 2 ∨ kl a o 1 z = 3 := by
      rcases hz with rfl | rfl
      · exact (h₁ o ho).1
      · exact (h₁ o ho).2
    have hT : Two (nx a 1 L x R 3) := fun y hy => by
      simp only [nx, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
        or_false] at hy
      rcases hy with ⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩ | rfl
      · exact h₂ 2 (by decide) _ (hL z hz)
      · exact h₂ 1 (by decide) _ hx
      · exact h₂ 0 (by decide) _ (hR z hz)
      · exact h₂ 0 (by decide) _ (Or.inr rfl)
    rw [hn, ← hk 0 (by decide), ht, ih _ hT]
    congr 1
    rcases hx with rfl | rfl
    · rfl
    · simp only [h₀ n L R hL hR]

private lemma same_of_two {a b : ℕ} (hk : ∀ o < 3, kl a o 1 = kl b o 1)
    (h₁ : ∀ o < 3, (kl a o 1 2 = 2 ∨ kl a o 1 2 = 3) ∧ (kl a o 1 3 = 2 ∨ kl a o 1 3 = 3))
    (h₀ : ∀ n L R, Two L → Two R →
      F a n (nx a 0 L 3 R 3) (kl a 0 0 3) = F b n (nx b 0 L 3 R 3) (kl b 0 0 3))
    (ht : kl a 0 1 3 = 3) : Same a b :=
  same_of_run fun n => F_two hk h₁ h₀ ht n _ fun y hy => Or.inr (by simpa [run] using hy)

private lemma F_eq_of_filt {m n t : ℕ} {v w : List ℕ} (h : filt v = filt w) :
    F m n v t = F m n w t := by
  rw [← F_filt, h, F_filt]

private lemma same_849 : Same 849 865 := by
  have h₁ := F_rise (m := 849) fun n k => by
    expand
    exact sum_same fun p _ => by rw [show p + (1 + (k - 1 - p + 1)) = k + 1 by omega]
  have h₂ (n k : ℕ) : F 865 n (run [(1, 1), (k, 2)]) 2 = rise n (k + 1) := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      expand
      rw [sum_same fun p _ => by rw [show p + (1 + (k - 1 - p + 1)) = k + 1 by omega], ih, rise]
      push_cast
      ring
  refine same_of_two (fun o ho => ?_) (by decide) (fun n L R hL hR => ?_) (by decide)
  · rcases o with _ | _ | _ | o
    · rfl
    · rfl
    · rfl
    · omega
  · have e₁ : F 849 n (nx 849 0 L 3 R 3) 2 = F 849 n (run [(R.length + 2, 2)]) 2 := by
      refine F_eq_of_filt ?_
      rw [nx, map_dead (by decide) (by decide) hL, map_two (by decide) (by decide) hR]
      simp [run, kl, filt, List.replicate_succ, ← List.replicate_succ']
    have e₂ : F 865 n (nx 865 0 L 3 R 3) 2 = F 865 n (run [(1, 1), (R.length + 1, 2)]) 2 := by
      refine F_eq_of_filt ?_
      rw [nx, map_dead (by decide) (by decide) hL, map_two (by decide) (by decide) hR]
      simp [run, kl, filt, ← List.replicate_succ']
    change F 849 n (nx 849 0 L 3 R 3) 2 = F 865 n (nx 865 0 L 3 R 3) 2
    rw [e₁, e₂, h₁, h₂]
    push_cast
    ring_nf

private lemma same_339 : Same 339 355 := by
  have h₁ (n k : ℕ) : F 339 n (run [(k, 2)]) 0 = k ^ n := by
    induction n with
    | zero => simp [F_zero]
    | succ n ih =>
      expand
      rw [sum_same fun p hp => by rw [show p + (1 + (k - 1 - p)) = k by omega], ih]
      ring
  have h₂ (n k : ℕ) : F 355 n (run [(k, 2), (1, 1)]) 0 = (k + 1) ^ n := by
    induction n with
    | zero => simp [F_zero]
    | succ n ih =>
      expand
      rw [sum_same fun p hp => by rw [show p + (1 + (k - 1 - p)) = k by omega], ih]
      ring
  refine same_of_two (fun o ho => ?_) (by decide) (fun n L R hL hR => ?_) (by decide)
  · rcases o with _ | _ | _ | o
    · rfl
    · rfl
    · rfl
    · omega
  · have e₁ : F 339 n (nx 339 0 L 3 R 3) 0 = F 339 n (run [(L.length + 1, 2)]) 0 := by
      refine F_eq_of_filt ?_
      rw [nx, map_two (by decide) (by decide) hL, map_dead (by decide) (by decide) hR]
      simp [run, kl, filt, List.replicate_succ']
    have e₂ : F 355 n (nx 355 0 L 3 R 3) 0 = F 355 n (run [(L.length, 2), (1, 1)]) 0 := by
      refine F_eq_of_filt ?_
      rw [nx, map_two (by decide) (by decide) hL, map_dead (by decide) (by decide) hR]
      simp [run, kl, filt]
    change F 339 n (nx 339 0 L 3 R 3) 0 = F 355 n (nx 355 0 L 3 R 3) 0
    rw [e₁, e₂, h₁, h₂]
    push_cast
    rfl

/-! #### Masks `2914` and `3012`

The counts for these two masks are compared by the kernel method. Generating functions of the
words that occur satisfy linear equations over `ℤ⟦X⟧`, and `ker φ` is the value at `X * cat` of
the series with coefficients `φ`, where `cat = 1 + X * cat ^ 2`. -/

section KernelMethod

open PowerSeries

private lemma eq_zero_of_dvd {f : ℤ⟦X⟧} (h : ∀ n, (X : ℤ⟦X⟧) ^ n ∣ f) : f = 0 := by
  ext n
  exact X_pow_dvd_iff.mp (h (n + 1)) n n.lt_succ_self

private lemma mk_sum (k : ℕ) (f : ℕ → ℕ → ℤ) : (PowerSeries.mk fun n => ∑ i ∈ range k, f i n) =
    ∑ i ∈ range k, PowerSeries.mk (f i) := by
  ext n
  simp [map_sum]

private lemma mk_add (f g : ℕ → ℤ) :
    (PowerSeries.mk fun n => f n + g n) = PowerSeries.mk f + PowerSeries.mk g := by
  ext n
  simp

private lemma mk_succ {f b g : ℕ → ℤ} (h₀ : f 0 = b 0) (h : ∀ n, f (n + 1) = b (n + 1) + g n) :
    PowerSeries.mk f = PowerSeries.mk b + X * PowerSeries.mk g := by
  ext n
  cases n with
  | zero => simp [h₀]
  | succ n => simp [h, coeff_succ_X_mul]

private noncomputable def balGF (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => bal n k

private noncomputable def cat : ℤ⟦X⟧ := balGF 1

private lemma balGF_zero : balGF 0 = 1 := by
  ext n
  cases n <;> simp [balGF, bal, coeff_one]

private lemma balGF_succ (k : ℕ) : balGF (k + 1) = balGF k + X * balGF (k + 2) :=
  mk_succ rfl fun n => bal_succ n k

private lemma balGF_eq (k : ℕ) : balGF k = cat ^ k := by
  have h (n k : ℕ) : (X : ℤ⟦X⟧) ^ n ∣ balGF (k + 1) - cat * balGF k := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      induction k with
      | zero => simp [balGF_zero, cat]
      | succ k ihk =>
        have e : balGF (k + 1 + 1) - cat * balGF (k + 1) = balGF (k + 1) - cat * balGF k +
            X * (balGF (k + 2 + 1) - cat * balGF (k + 2)) := by
          linear_combination balGF_succ (k + 1) - cat * balGF_succ k
        rw [e, pow_succ']
        exact dvd_add (by rwa [pow_succ'] at ihk) (mul_dvd_mul_left X (ih _))
  induction k with
  | zero => rw [balGF_zero, pow_zero]
  | succ k ih =>
    rw [pow_succ', ← ih]
    exact sub_eq_zero.mp (eq_zero_of_dvd fun n => h n k)

private lemma cat_eq : cat = 1 + X * cat ^ 2 := by
  rw [← balGF_eq 2, ← balGF_zero]
  exact balGF_succ 0

private lemma cat_ne_zero : cat ≠ 0 := fun h => by
  have := cat_eq
  rw [h] at this
  simp at this

private noncomputable def ker (φ : ℕ → ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => coeff n (∑ i ∈ range (n + 1), φ i * (X * cat) ^ i)

private lemma dvd_ker (φ : ℕ → ℤ⟦X⟧) (N : ℕ) :
    X ^ N ∣ ker φ - ∑ i ∈ range N, φ i * (X * cat) ^ i := by
  rw [X_pow_dvd_iff]
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, N = m + 1 + d := ⟨N - (m + 1), by omega⟩
  clear hm
  rw [map_sub, sub_eq_zero, ker, coeff_mk]
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : (X : ℤ⟦X⟧) ^ (m + 1 + d) ∣ φ (m + 1 + d) * (X * cat) ^ (m + 1 + d) := by
      rw [mul_pow]
      exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
    rw [ih, ← add_assoc, sum_range_succ _ (m + 1 + d), map_add,
      X_pow_dvd_iff.mp h m (by omega), add_zero]

private lemma ker_eq {φ : ℕ → ℤ⟦X⟧} {s : ℤ⟦X⟧}
    (h : ∀ N, X ^ N ∣ s - ∑ i ∈ range N, φ i * (X * cat) ^ i) : ker φ = s := by
  refine sub_eq_zero.mp (eq_zero_of_dvd fun n => ?_)
  simpa using dvd_sub (dvd_ker φ n) (h n)

private lemma ker_step (φ : ℕ → ℤ⟦X⟧) : ker φ = φ 0 + X * cat * ker fun i => φ (i + 1) := by
  refine ker_eq fun N => ?_
  cases N with
  | zero => simp
  | succ N =>
    obtain ⟨g, hg⟩ := dvd_ker (fun i => φ (i + 1)) N
    have hs : ∑ i ∈ range N, φ (i + 1) * (X * cat) ^ (i + 1) =
        X * cat * ∑ i ∈ range N, φ (i + 1) * (X * cat) ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    refine ⟨cat * g, ?_⟩
    rw [sum_range_succ', hs, pow_zero]
    linear_combination X * cat * hg

private lemma ker_lin (a b : ℤ⟦X⟧) (φ ψ : ℕ → ℤ⟦X⟧) :
    (ker fun i => a * φ i + b * ψ i) = a * ker φ + b * ker ψ := by
  refine ker_eq fun N => ?_
  obtain ⟨g, hg⟩ := dvd_ker φ N
  obtain ⟨g', hg'⟩ := dvd_ker ψ N
  have hs : ∑ i ∈ range N, (a * φ i + b * ψ i) * (X * cat) ^ i =
      a * ∑ i ∈ range N, φ i * (X * cat) ^ i + b * ∑ i ∈ range N, ψ i * (X * cat) ^ i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨a * g + b * g', ?_⟩
  rw [hs]
  linear_combination a * hg + b * hg'

private lemma ker_sum (k : ℕ) (φ : ℕ → ℕ → ℤ⟦X⟧) :
    (ker fun i => ∑ j ∈ range k, φ j i) = ∑ j ∈ range k, ker (φ j) := by
  refine ker_eq fun N => ?_
  have h : ∑ j ∈ range k, ker (φ j) - ∑ i ∈ range N, (∑ j ∈ range k, φ j i) * (X * cat) ^ i =
      ∑ j ∈ range k, (ker (φ j) - ∑ i ∈ range N, φ j i * (X * cat) ^ i) := by
    rw [sum_sub_distrib, sum_comm (s := range k)]
    simp only [sum_mul]
  rw [h]
  exact dvd_sum fun j _ => dvd_ker _ _

private lemma ker_one : (ker fun _ => 1) = cat := by
  have h := ker_step fun _ => 1
  linear_combination cat * h - (ker fun _ => 1) * cat_eq

private lemma ker_partial (φ : ℕ → ℤ⟦X⟧) :
    (ker fun i => ∑ j ∈ range i, φ (j + 1)) = cat * (ker φ - φ 0) := by
  have h₁ := ker_step fun i => ∑ j ∈ range i, φ (j + 1)
  have h₂ := ker_step φ
  have h₃ := ker_lin 1 1 (fun i => ∑ j ∈ range i, φ (j + 1)) fun i => φ (i + 1)
  simp only [one_mul, sum_range_succ, range_zero, sum_empty] at h₁ h₃
  rw [h₃] at h₁
  linear_combination cat * h₁ - (ker fun i => ∑ j ∈ range i, φ (j + 1)) * cat_eq - cat * h₂

/-- The kernel method for the two systems of equations. -/
private lemma kernel_method {P R : ℕ → ℕ → ℤ⟦X⟧} {Q : ℕ → ℤ⟦X⟧}
    (hP : ∀ i k, P i k = cat ^ (i + k) + X * (P i (k + 1) + ∑ q ∈ range k, P (i + q) (k - q)))
    (hR : ∀ i k, R i k = 1 + X * (∑ j ∈ range i, R (j + 1) (k + 1) + ∑ j ∈ range k, R i (j + 1)))
    (hQ : ∀ k, Q k = 1 + X * (∑ j ∈ range k, Q (j + 2) + ∑ p ∈ range k, R p (k - p))) :
    Q 1 = 1 + X * (cat ^ 2 + P 0 1) := by
  have hc := cat_eq
  have hR₀ (k : ℕ) : R 0 k = 1 + X * ∑ j ∈ range k, R 0 (j + 1) := by simpa using hR 0 k
  -- The value at the kernel of the words `u ^ i b ^ k` with `i > 0`.
  obtain ⟨H, hH'⟩ : ∃ H : ℕ → ℤ⟦X⟧, ∀ k, H k = (ker fun i => R i k) - R 0 k := ⟨_, fun _ => rfl⟩
  have hH (k : ℕ) : H k = X * cat ^ 2 + X * (cat * H (k + 1) + ∑ j ∈ range k, H (j + 1)) := by
    have e : (fun i => R i k) = fun i => 1 * 1 + X * (1 * ∑ j ∈ range i, R (j + 1) (k + 1) +
        1 * ∑ j ∈ range k, R i (j + 1)) := funext fun i => by rw [hR]; ring
    have h : (ker fun i => R i k) = cat + X * (cat * ((ker fun i => R i (k + 1)) - R 0 (k + 1)) +
        ∑ j ∈ range k, ker fun i => R i (j + 1)) := by
      rw [e, ker_lin 1 X (fun _ => 1), ker_lin 1 1, ker_one, ker_sum k fun j i => R i (j + 1),
        ker_partial fun i => R i (k + 1)]
      ring
    simp only [hH', sum_sub_distrib]
    linear_combination h - hR₀ k + hc
  have hW (i k : ℕ) : X * cat ^ 2 * P i k = cat ^ (i + k) * H k := by
    have h (n i k : ℕ) : X ^ n ∣ X * cat ^ 2 * P i k - cat ^ (i + k) * H k := by
      induction n generalizing i k with
      | zero => simp
      | succ n ih =>
        have e₁ : ∑ q ∈ range k, cat ^ (i + q + (k - q)) * H (k - q) =
            cat ^ (i + k) * ∑ j ∈ range k, H (j + 1) := by
          rw [mul_sum]
          refine (sum_congr rfl fun q hq => ?_).trans
            (sum_range_reflect (fun j => cat ^ (i + k) * H (j + 1)) k)
          have := mem_range.mp hq
          change cat ^ (i + q + (k - q)) * H (k - q) = cat ^ (i + k) * H (k - 1 - q + 1)
          rw [show i + q + (k - q) = i + k by omega, show k - 1 - q + 1 = k - q by omega]
        have e : X * cat ^ 2 * P i k - cat ^ (i + k) * H k =
            X * ((X * cat ^ 2 * P i (k + 1) - cat ^ (i + (k + 1)) * H (k + 1)) +
              ∑ q ∈ range k, (X * cat ^ 2 * P (i + q) (k - q) -
                cat ^ (i + q + (k - q)) * H (k - q))) := by
          rw [sum_sub_distrib, e₁, ← mul_sum]
          linear_combination X * cat ^ 2 * hP i k - cat ^ (i + k) * hH k
        rw [e, pow_succ']
        exact mul_dvd_mul_left X (dvd_add (ih _ _) (dvd_sum fun q _ => ih _ _))
    exact sub_eq_zero.mp (eq_zero_of_dvd fun n => h n i k)
  -- The sums of `R` along the diagonals.
  obtain ⟨D, hD'⟩ : ∃ D : ℕ → ℤ⟦X⟧, ∀ s, D s = ∑ p ∈ range s, R p (s - p) := ⟨_, fun _ => rfl⟩
  have hD (s : ℕ) : D (s + 1) = D s + (1 + X * (D (s + 2) + D (s + 1) - R (s + 1) 1 -
      R 0 (s + 2))) := by
    have hs (s : ℕ) : D s = (s : ℤ⟦X⟧) + X * (∑ p ∈ range s, ∑ j ∈ range p, R (j + 1) (s - p + 1) +
        ∑ p ∈ range s, ∑ j ∈ range (s - p), R p (j + 1)) := by
      rw [hD', sum_congr rfl fun p _ => hR p (s - p), sum_add_distrib, ← mul_sum, sum_add_distrib]
      simp
    have hV : ∑ p ∈ range (s + 1), ∑ j ∈ range (s + 1 - p), R p (j + 1) =
        ∑ p ∈ range s, ∑ j ∈ range (s - p), R p (j + 1) + D (s + 1) := by
      have h : ∀ p ∈ range s, ∑ j ∈ range (s + 1 - p), R p (j + 1) =
          ∑ j ∈ range (s - p), R p (j + 1) + R p (s + 1 - p) := fun p hp => by
        have := mem_range.mp hp
        rw [show s + 1 - p = s - p + 1 by omega, sum_range_succ]
      rw [sum_range_succ, sum_congr rfl h, sum_add_distrib, hD', sum_range_succ]
      simp [add_assoc]
    have hU : ∑ p ∈ range (s + 1), ∑ j ∈ range p, R (j + 1) (s + 1 - p + 1) =
        ∑ p ∈ range s, ∑ j ∈ range p, R (j + 1) (s - p + 1) +
          (D (s + 2) - R (s + 1) 1 - R 0 (s + 2)) := by
      have h : ∑ p ∈ range s, R (p + 1) (s + 2 - (p + 1)) = ∑ p ∈ range s, R (p + 1) (s - p + 1) :=
        sum_congr rfl fun p hp => by
          have := mem_range.mp hp
          rw [show s + 2 - (p + 1) = s - p + 1 by omega]
      rw [sum_range_succ', hD', sum_range_succ, sum_range_succ', h]
      simp only [sum_range_succ, sum_add_distrib, range_zero, sum_empty, Nat.add_sub_add_right,
        show s + 2 - (s + 1) = 1 by omega, Nat.sub_zero]
      ring
    have h := hs (s + 1)
    push_cast at h
    linear_combination h - hs s + X * hU + X * hV
  have h₀ : D 0 = 0 := by simp [hD']
  have h₁ : D 1 = R 0 1 := by simp [hD']
  have hT₀ := ker_step D
  have hT₁ := ker_step fun s => D (s + 1)
  have hG := ker_step fun i => R i 1
  have hr := ker_step fun k => R 0 (k + 1)
  have hT : (ker fun s => D (s + 1)) = ker D + (cat + X * ((ker fun s => D (s + 2)) +
      (ker fun s => D (s + 1)) - (ker fun s => R (s + 1) 1) - ker fun s => R 0 (s + 2))) := by
    have e : (fun s => D (s + 1)) = fun s => 1 * D s + 1 * (1 * 1 + X * (1 * D (s + 2) +
        1 * (1 * D (s + 1) + (-1) * (1 * R (s + 1) 1 + 1 * R 0 (s + 2))))) :=
      funext fun s => by linear_combination hD s
    conv_lhs => rw [e]
    rw [ker_lin 1 1 D, ker_lin 1 X (fun _ => 1), ker_lin 1 1 fun s => D (s + 2),
      ker_lin 1 (-1) fun s => D (s + 1), ker_lin 1 1 fun s => R (s + 1) 1, ker_one]
    ring
  have hr₂ : (ker fun k => R 0 (k + 2)) = (ker fun k => R 0 (k + 1)) +
      X * ker fun k => R 0 (k + 2) := by
    have e : (fun k => R 0 (k + 2)) = fun k => 1 * R 0 (k + 1) + X * R 0 (k + 2) :=
      funext fun k => by
        have h := hR₀ (k + 2)
        rw [sum_range_succ] at h
        linear_combination h - hR₀ (k + 1)
    conv_lhs => rw [e]
    rw [ker_lin, one_mul]
  have hρ : R 0 1 = 1 + X * R 0 1 := by simpa using hR₀ 1
  simp only [zero_add, h₀, h₁, add_assoc, Nat.reduceAdd] at hT₀ hT₁ hG hr
  have hK : (ker fun k => R 0 (k + 1)) = cat ^ 2 := by
    linear_combination cat ^ 2 * ((1 - X) * hr + X * cat * hr₂ + hρ) -
      (ker fun k => R 0 (k + 1)) * (cat + 1) * hc
  have hS : ker D - X * cat * ker D - X * (ker fun s => D (s + 1)) - X * ker D +
      X * ((ker fun i => R i 1) - R 0 1) = 0 := by
    linear_combination X * cat * hT + (1 - X) * hT₀ - X * hT₁ + X * hG + X * hr - X * hK
  have hH₁ : H 1 = ker D := by
    refine mul_left_cancel₀ (mul_ne_zero X_ne_zero cat_ne_zero) ?_
    rw [hH' 1]
    linear_combination cat * hS - ker D * hc - hT₀
  -- The words `X ^ k`.
  have hQ₀ : Q 0 = 1 := by simpa using hQ 0
  have hQ₁ (k : ℕ) : Q (k + 1) = Q k + X * (Q (k + 2) + (D (k + 1) - D k)) := by
    have a := hQ (k + 1)
    have b := hQ k
    rw [← hD', sum_range_succ] at a
    rw [← hD'] at b
    linear_combination a - b
  have k₁ := ker_step Q
  have k₂ := ker_step fun k => Q (k + 1)
  have k₃ : (ker fun k => Q (k + 1)) = ker Q + X * ((ker fun k => Q (k + 2)) +
      ((ker fun k => D (k + 1)) - ker D)) := by
    have e : (fun k => Q (k + 1)) = fun k => 1 * Q k + X * (1 * Q (k + 2) +
        1 * (1 * D (k + 1) + (-1) * D k)) := funext fun k => by rw [hQ₁]; ring
    conv_lhs => rw [e]
    rw [ker_lin 1 X Q, ker_lin 1 1 fun k => Q (k + 2), ker_lin 1 (-1) fun k => D (k + 1)]
    ring
  simp only [zero_add, hQ₀, add_assoc, Nat.reduceAdd] at k₁ k₂
  have t₁ : X * cat * (ker fun k => Q (k + 1)) - X * cat * ker Q - X * (ker fun k => Q (k + 1)) +
      X * Q 1 - X * ker D + X ^ 2 * cat * ker D = 0 := by
    linear_combination X * cat * k₃ - X * k₂ - X * hT₀
  have t₂ : X * cat * Q 1 = X * cat ^ 2 + X * ker D := by
    linear_combination cat * t₁ + (cat - 1) * k₁ + (1 - ker Q + X * ker D) * hc
  have hW₁ : X * cat ^ 2 * P 0 1 = cat * H 1 := by simpa using hW 0 1
  refine mul_left_cancel₀ (mul_ne_zero X_ne_zero (pow_ne_zero 2 cat_ne_zero)) ?_
  linear_combination cat * t₂ + X * cat ^ 2 * hc - X * hW₁ - X * cat * hH₁

private lemma F_2914 (n i k : ℕ) : F 2914 (n + 1) (run [(i, 1), (1, 2), (k, 3)]) 3 =
    bal (n + 1) (i + k) + (F 2914 n (run [(i, 1), (1, 2), (k + 1, 3)]) 3 +
      ∑ q ∈ range k, F 2914 n (run [(i + q, 1), (1, 2), (k - q, 3)]) 3) := by
  have hb := F_bal (m := 2914) (x := 1) fun n k => by expand
  have h₁ : ∑ p ∈ range i, bal n (1 + (i - 1 - p + (k + 1))) = ∑ j ∈ range i, bal n (k + j + 2) :=
    sum_to fun p _ => congrArg (bal n) (by omega)
  have h₂ : ∑ p ∈ range k, bal n (1 + (k - 1 - p + 1)) = ∑ j ∈ range k, bal n (j + 2) :=
    sum_to fun p _ => congrArg (bal n) (by omega)
  have h₃ : ∑ q ∈ range k, F 2914 n (run [(i + q, 1), (1, 2), (k - 1 - q + 1, 3)]) 3 =
      ∑ q ∈ range k, F 2914 n (run [(i + q, 1), (1, 2), (k - q, 3)]) 3 :=
    sum_congr rfl fun q hq => by
      have := mem_range.mp hq
      rw [show k - 1 - q + 1 = k - q by omega]
  rw [add_comm i k, bal, sum_range_add]
  expand
  simp only [hb]
  rw [sum_add_distrib, h₁, h₂, h₃]
  ring

private lemma F_3012 (n i k : ℕ) : F 3012 (n + 1) (run [(i, 1), (k, 2)]) 2 =
    ∑ j ∈ range i, F 3012 n (run [(j + 1, 1), (k + 1, 2)]) 2 +
      ∑ j ∈ range k, F 3012 n (run [(i, 1), (j + 1, 2)]) 2 := by
  expand
  rw [sum_to (g := fun j => F 3012 n (run [(j + 1, 1), (k + 1, 2)]) 2) fun p _ => by
    rw [add_comm 1], sum_to (g := fun j => F 3012 n (run [(i, 1), (j + 1, 2)]) 2) fun p _ => rfl]

private lemma F_3012_run (n k : ℕ) : F 3012 (n + 1) (run [(k, 3)]) 3 =
    ∑ j ∈ range k, F 3012 n (run [(j + 2, 3)]) 3 +
      ∑ p ∈ range k, F 3012 n (run [(p, 1), (k - p, 2)]) 2 := by
  expand
  rw [sum_add_distrib, sum_to (g := fun j => F 3012 n (run [(j + 2, 3)]) 3) fun p _ => by
    rw [show 1 + (k - 1 - p + 1) = k - 1 - p + 2 by omega]]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have := mem_range.mp hp
  rw [show k - 1 - p + 1 = k - p by omega]

private lemma same_3012 : Same 3012 2914 := same_of_run fun n => by
  have h := kernel_method
    (P := fun i k => PowerSeries.mk fun n => F 2914 n (run [(i, 1), (1, 2), (k, 3)]) 3)
    (R := fun i k => PowerSeries.mk fun n => F 3012 n (run [(i, 1), (k, 2)]) 2)
    (Q := fun k => PowerSeries.mk fun n => F 3012 n (run [(k, 3)]) 3)
    (fun i k => by
      have h := mk_succ (f := fun n => F 2914 n (run [(i, 1), (1, 2), (k, 3)]) 3)
        (b := fun n => bal n (i + k))
        (g := fun n => F 2914 n (run [(i, 1), (1, 2), (k + 1, 3)]) 3 +
          ∑ q ∈ range k, F 2914 n (run [(i + q, 1), (1, 2), (k - q, 3)]) 3)
        rfl fun n => F_2914 n i k
      rw [mk_add, mk_sum k fun q n => F 2914 n (run [(i + q, 1), (1, 2), (k - q, 3)]) 3] at h
      exact h.trans (congrArg (· + _) (balGF_eq (i + k))))
    (fun i k => by
      have h := mk_succ (f := fun n => F 3012 n (run [(i, 1), (k, 2)]) 2)
        (b := fun n => bal n 0) rfl fun n => by
          rw [F_3012, show bal (n + 1) 0 = 0 from rfl, zero_add]
      rw [mk_add, mk_sum i fun j n => F 3012 n (run [(j + 1, 1), (k + 1, 2)]) 2,
        mk_sum k fun j n => F 3012 n (run [(i, 1), (j + 1, 2)]) 2] at h
      exact h.trans (congrArg (· + _) balGF_zero))
    (fun k => by
      have h := mk_succ (f := fun n => F 3012 n (run [(k, 3)]) 3)
        (b := fun n => bal n 0) rfl fun n => by
          rw [F_3012_run, show bal (n + 1) 0 = 0 from rfl, zero_add]
      rw [mk_add, mk_sum k fun j n => F 3012 n (run [(j + 2, 3)]) 3,
        mk_sum k fun p n => F 3012 n (run [(p, 1), (k - p, 2)]) 2] at h
      exact h.trans (congrArg (· + _) balGF_zero))
  have hb := F_bal (m := 2914) (x := 1) fun n k => by expand
  have hs : (PowerSeries.mk fun n => F 2914 n (run [(1, 3)]) 3 : ℤ⟦X⟧) =
      1 + X * (cat ^ 2 + PowerSeries.mk fun n => F 2914 n (run [(0, 1), (1, 2), (1, 3)]) 3) := by
    have h := mk_succ (f := fun n => F 2914 n (run [(1, 3)]) 3) (b := fun n => bal n 0)
      (g := fun n => bal n 2 + F 2914 n (run [(0, 1), (1, 2), (1, 3)]) 3) rfl fun n => by
        rw [show bal (n + 1) 0 = 0 from rfl, zero_add, ← hb, run_zero]
        expand
    rw [mk_add] at h
    exact h.trans (by rw [← balGF_eq, ← balGF_zero]; rfl)
  have h' := congrArg (coeff n) (h.trans hs.symm)
  simpa only [coeff_mk] using h'

end KernelMethod

/-! ### Equalities from earlier theorems -/

private lemma same_of_count {a b : ℕ} {S T : Finset SignedPattern2}
    (h : ∀ n, signedInvAvoidCount S n = signedInvAvoidCount T n)
    (ha : patternsOf a = S := by decide +kernel) (hb : patternsOf b = T := by decide +kernel) :
    Same a b := fun n => by
  rw [← count_eq, ← count_eq, ha, hb, h]

private lemma same_of_eq {a b : ℕ} {S T : Finset SignedPattern2}
    (h : signedInvAvoidCount S = signedInvAvoidCount T)
    (ha : patternsOf a = S := by decide +kernel) (hb : patternsOf b = T := by decide +kernel) :
    Same a b := same_of_count (congrFun h) ha hb

private lemma same_publicPairs : ∀ e ∈ wilfTables.publicPairs, Same e.1 e.2 := by
  simp only [wilfTables, List.forall_mem_cons]
  exact ⟨(same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.2.2.1).symm,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.2.1).symm,
    same_of_eq signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.1,
    (same_of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00.2.2.1).symm,
    same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.1,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.1).symm,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01.2.1).symm,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1.2.2.1).symm,
    same_of_eq signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.2.1,
    (same_of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00.2.1).symm,
    same_of_eq signedInvSeq_wilf_b1b0_b0b0_b01_01,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_b00.2.2).symm,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b00_01.1).symm,
    same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.1,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.1).symm,
    (same_of_eq signedInvSeq_wilf_and_count_b0b1_b0b0_b01.1).symm,
    same_of_eq signedInvSeq_wilf_and_count_b0b1_b0b0_0b1.1,
    (same_of_eq signedInvSeq_wilf_and_count_b0b1_b0b0_0b1.2.1).symm,
    same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_0b1.1,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_0b1.2.1).symm,
    same_of_eq signedInvSeq_wilf_b1b0_b10_b0b0_b00_00,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01.1).symm,
    same_of_eq signedInvSeq_wilf_and_count_b0b0_b00_0b1.1,
    same_of_eq signedInvSeq_wilf_b0b1_b01_0b1_0b0,
    same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1.1,
    (same_of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1.2.1).symm,
    (same_of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_00.1).symm,
    same_of_eq signedInvSeq_wilf_and_gf_b0b0_b00_b01_01.1,
    (same_of_eq signedInvSeq_wilf_b0b1_b0b0_b01_0b0).symm,
    same_of_eq signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.2.2.1,
    (same_of_eq signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.2.2.2.2).symm,
    (same_of_eq signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_00.1).symm,
    (same_of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00.1).symm,
    same_of_eq signedInvSeq_wilf_and_gf_b1b0_b0b0_b00_01.1,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b0_b01).symm,
    (same_of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_01.1).symm,
    same_of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_b00.1,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_b00.2.1).symm,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b0_b01_0b0.1).symm,
    same_of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_00.1,
    (same_of_eq signedInvSeq_wilf_b10_b0b1_b0b0).symm,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b0_b01_0b0.2.1).symm,
    (same_of_eq signedInvSeq_wilf_b10_b00_0b1_00).symm,
    (same_of_eq signedInvSeq_wilf_b1b0_b10_b0b0).symm,
    (same_of_eq signedInvSeq_wilf_b1b0_b10_b0b0_0b0).symm,
    same_of_eq signedInvSeq_wilf_b1b0_b10_b0b1_b00_b01_0b0,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b0_1b0).symm,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_1b0.1).symm,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b0_b01_0b0.2.2).symm,
    same_of_eq signedInvSeq_wilf_b1b0_b0b1_b00_b01_1b0,
    (same_of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_1b0.2).symm,
    same_of_eq signedInvSeq_wilf_b1b0_b00_b01_0b0_1b0,
    (same_of_eq signedInvSeq_wilf_b1b0_b10_b0b1_b0b0_b00_b01_1b0).symm,
    by simp⟩

private lemma same_factorial : Same 2120 2184 ∧ Same 2058 2184 ∧ Same 1092 2184 ∧ Same 2088 2184 ∧
    Same 1090 2184 ∧ Same 1058 2184 ∧ Same 816 2184 := by
  have h := signedInvAvoidCount_eq_factorial_succ
  refine ⟨same_of_count fun n => (h n).2.1.trans (h n).1.symm,
    same_of_count fun n => (h n).2.2.1.trans (h n).1.symm,
    same_of_count fun n => (h n).2.2.2.2.1.trans (h n).1.symm,
    same_of_count fun n => (h n).2.2.2.2.2.1.trans (h n).1.symm,
    same_of_count fun n => (h n).2.2.2.2.2.2.1.trans (h n).1.symm,
    same_of_count fun n => (h n).2.2.2.2.2.2.2.trans (h n).1.symm, fun n => ?_⟩
  have h₀ : patternsOf 2184 = {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩} := by
    decide +kernel
  rw [count_816, ← count_eq, h₀, (h n).1]

private lemma same_of_pos {a b : ℕ} {S T : Finset SignedPattern2}
    (h : ∀ n, 1 ≤ n → signedInvAvoidCount S n = signedInvAvoidCount T n)
    (ha : patternsOf a = S := by decide +kernel) (hb : patternsOf b = T := by decide +kernel) :
    Same a b := by
  refine same_of_count (fun n => ?_) ha hb
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [signedInvAvoidCount_zero, signedInvAvoidCount_zero]
  · exact h n hn

private lemma same_double : Same 3304 3274 ∧ Same 2764 3274 := by
  have h := signedInvAvoidCount_eq_two_mul_factorial
  exact ⟨same_of_pos fun n hn => (h n hn).2.1.trans (h n hn).1.symm,
    same_of_pos fun n hn => (h n hn).2.2.trans (h n hn).1.symm⟩

private lemma same_handPairs : ∀ e ∈ wilfTables.handPairs, Same e.1 e.2 := by
  simp only [wilfTables, List.forall_mem_cons]
  exact ⟨same_double.1, same_double.2, same_4016, same_780, same_823.symm, same_factorial.1,
    same_factorial.2.1, same_factorial.2.2.1, same_factorial.2.2.2.1, same_factorial.2.2.2.2.1,
    same_factorial.2.2.2.2.2.1, same_factorial.2.2.2.2.2.2, same_339.symm, same_3857.symm,
    same_849.symm, same_1289, same_3012,
    by simp⟩

/-! ### Counting the classes -/

/-- All the equalities found above. -/
private def links : List (ℕ × ℕ) :=
  wilfTables.publicPairs ++ (wilfTables.handPairs ++ (wilfTables.certPairsA ++
    (wilfTables.certPairsB ++ (wilfTables.certPairsC ++ wilfTables.certPairsD))))

private lemma same_links : ∀ e ∈ links, Same e.1 e.2 := by
  intro e he
  simp only [links, List.mem_append] at he
  rcases he with h | h | h | h | h | h
  · exact same_publicPairs e h
  · exact same_handPairs e h
  · exact same_certPairsA e h
  · exact same_certPairsB e h
  · exact same_certPairsC e h
  · exact same_certPairsD e h

private def size (m : ℕ) : ℕ := ((List.range 12).filter fun i => m.testBit i).length

private lemma code_lt : ∀ p, code p < 12 := by decide

private lemma code_injective : Function.Injective code := fun p q => by
  revert p q
  decide

private lemma code_surjective : ∀ i < 12, ∃ p, code p = i := by decide

private lemma card_patternsOf (m : ℕ) : (patternsOf m).card = size m := by
  have h : (patternsOf m).image code = ((List.range 12).filter fun i => m.testBit i).toFinset := by
    ext i
    simp only [patternsOf, mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨code_lt p, hp⟩
    · rintro ⟨hi, h⟩
      obtain ⟨p, rfl⟩ := code_surjective i hi
      exact ⟨p, h, rfl⟩
  rw [← card_image_of_injective _ code_injective, h,
    List.toFinset_card_of_nodup (List.nodup_range.filter _), size]

private lemma exists_mask (B : Finset SignedPattern2) : ∃ m < 4096, patternsOf m = B := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by decide, by decide⟩
  | insert p B _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    refine ⟨m ||| 2 ^ code p, Nat.or_lt_two_pow (n := 12) hm
      (Nat.pow_lt_pow_right (by decide) (code_lt p)), ?_⟩
    ext q
    have h : code p = code q ↔ q = p := ⟨fun h => (code_injective h).symm, fun h => by rw [h]⟩
    simp [patternsOf, Nat.testBit_or, Nat.testBit_two_pow, h, or_comm]

/-! #### Lower bounds

The witnesses are listed in lexicographic order of their counts, so it is enough to compare
neighbours, up to the first length at which they differ. -/

private def places (f : List ℕ → ℕ → List ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | L, x :: R => Nat.add (f L x R) (places f (L ++ [x]) R)

private lemma places_eq {f : List ℕ → ℕ → List ℕ → ℕ} {g : List ℕ → ℕ → List ℕ → ℤ}
    (h : ∀ L x R, (f L x R : ℤ) = g L x R) (L R : List ℕ) : (places f L R : ℤ) = walk g L R := by
  induction R generalizing L with
  | nil => rfl
  | cons x R ih =>
    rw [places, walk, ← h, ← ih]
    exact Nat.cast_add _ _

/-- The natural number `F m n w t`; the last letter is counted without writing down its word. -/
private def cnt (m : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | 1, w, _ => places (fun _ x _ =>
      Nat.add (bif x.testBit 0 then 1 else 0) (bif x.testBit 1 then 1 else 0)) [] w
  | n + 2, w, t => places (fun L x R => Nat.add
      (bif x.testBit 0 then cnt m (n + 1) (nx m 0 L x R t) (kl m 0 0 t) else 0)
      (bif x.testBit 1 then cnt m (n + 1) (nx m 1 L x R t) (kl m 0 1 t) else 0)) [] w

private lemma cnt_eq (m n : ℕ) (w : List ℕ) (t : ℕ) : (cnt m n w t : ℤ) = F m n w t := by
  induction n generalizing w t with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      rw [cnt, F]
      refine places_eq (fun L x R => ?_) _ _
      cases x.testBit 0 <;> cases x.testBit 1 <;> rfl
    | succ n =>
      rw [cnt, F]
      refine places_eq (fun L x R => ?_) _ _
      rw [← ih, ← ih]
      cases x.testBit 0 <;> cases x.testBit 1 <;> simp

private lemma cnt_eq_count (m n : ℕ) : cnt m n [3] 3 = count m n := by
  have h := cnt_eq m n [3] 3
  rw [F_eq_total] at h
  exact_mod_cast h

/-- Whether the counts for `a` are smaller than those for `b` at the first length from `n` on, of
the next `k` lengths, where they differ. -/
private def smaller (a b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, n => bif (cnt a n [3] 3).beq (cnt b n [3] 3) then smaller a b k (n + 1)
    else (cnt a n [3] 3).blt (cnt b n [3] 3)

private def Less (f g : ℕ → ℕ) : Prop := ∃ n, (∀ j < n, f j = g j) ∧ f n < g n

private lemma less_of_smaller {a b k n : ℕ} (h : smaller a b k n = true)
    (hn : ∀ j < n, count a j = count b j) : Less (count a) (count b) := by
  induction k generalizing n with
  | zero => simp [smaller] at h
  | succ k ih =>
    rw [smaller, cnt_eq_count, cnt_eq_count] at h
    cases he : (count a n).beq (count b n)
    · rw [he, Bool.cond_false] at h
      exact ⟨n, hn, by simpa [Nat.blt_eq] using h⟩
    · rw [he, Bool.cond_true] at h
      refine ih h fun j hj => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hn j hj
      · exact Nat.eq_of_beq_eq_true he

private lemma Less.trans {f g h : ℕ → ℕ} (h₁ : Less f g) (h₂ : Less g h) : Less f h := by
  obtain ⟨n, e₁, l₁⟩ := h₁
  obtain ⟨k, e₂, l₂⟩ := h₂
  rcases lt_trichotomy n k with hk | rfl | hk
  · exact ⟨n, fun j hj => (e₁ j hj).trans (e₂ j (hj.trans hk)), e₂ n hk ▸ l₁⟩
  · exact ⟨n, fun j hj => (e₁ j hj).trans (e₂ j hj), l₁.trans l₂⟩
  · exact ⟨k, fun j hj => (e₁ j (hj.trans hk)).trans (e₂ j hj), (e₁ k hk).symm ▸ l₂⟩

private lemma Less.ne {f g : ℕ → ℕ} (h : Less f g) : f ≠ g := by
  rintro rfl
  obtain ⟨n, -, h⟩ := h
  exact lt_irrefl _ h

private def ascending : List ℕ → Bool
  | a :: b :: l => smaller a b 8 0 && ascending (b :: l)
  | _ => true

private lemma pairwise_of_ascending : ∀ l : List ℕ, ascending l = true →
    l.Pairwise fun a b => Less (count a) (count b)
  | [], _ => .nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: l, h => by
    rw [ascending, Bool.and_eq_true] at h
    have hab := less_of_smaller h.1 (by simp)
    have ht := pairwise_of_ascending (b :: l) h.2
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, ht⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab
    · exact hab.trans ((List.pairwise_cons.mp ht).1 c hc)

/-- One mask of forbidden patterns for each vector of counts, in lexicographic order of these
vectors. -/
private def witnesses : ℕ → List ℕ
  | 3 => [
      137, 131, 134, 73, 152, 148, 193, 14, 161, 133, 194, 67, 208, 162, 138, 140, 164, 224,
      100, 104, 168, 196, 200, 2057, 1153, 2054, 1030, 2068, 2177, 2072, 2051, 1048, 1036,
      1027, 2060, 1044, 1154, 2053, 2113, 1029, 1060, 1156, 2178, 2065, 2066, 2192, 1168,
      1042, 2180, 2084, 2114, 1057, 1064, 1089, 2081, 2082, 2128, 1041, 1160, 1184, 2184,
      2096, 1072, 1120, 1216, 2144, 2240, 1104, 2208, 3073, 3076, 2312, 2308, 2561, 1544,
      2564, 2562, 1540, 2568, 3074, 3080, 2576, 2624, 2432, 3088, 1664, 1600, 3104, 2368,
      3200, 2688, 3328, 3584]
  | 4 => [
      153, 150, 195, 156, 169, 201, 240, 75, 77, 216, 212, 225, 166, 198, 105, 197, 226, 202,
      172, 228, 232, 204, 2185, 1161, 2073, 2076, 1049, 2179, 2070, 1046, 1158, 2196, 2200,
      1169, 2121, 1065, 2193, 1172, 2182, 2089, 2059, 2241, 1185, 1176, 2194, 1157, 1031,
      2181, 2136, 2100, 2115, 2086, 2062, 2118, 1076, 1068, 1062, 2069, 2209, 2117, 1112,
      1200, 2074, 2256, 1061, 1188, 2242, 1091, 2092, 2067, 2083, 2129, 2085, 2130, 2224,
      1232, 2160, 1043, 1164, 1059, 2210, 2188, 1248, 2145, 2098, 2146, 2212, 1124, 1192,
      1106, 2186, 2244, 1121, 1220, 1136, 2272, 2097, 1073, 1224, 1105, 2248, 2569, 3081,
      3201, 2310, 2584, 2566, 3078, 1542, 1665, 2433, 3092, 2580, 2316, 2434, 3077, 2689,
      2563, 3096, 1548, 3084, 2572, 1666, 3137, 2625, 2578, 3108, 1668, 2626, 3204, 2690,
      3202, 2440, 3089, 2436, 3105, 2369, 2372, 2565, 2577, 3090, 1680, 2448, 3216, 2370,
      2640, 3140, 1608, 2692, 1602, 2704, 2570, 1601, 2632, 2376, 2593, 1672, 3106, 2596,
      2594, 3138, 1604, 3112, 3208, 2696, 3120, 2496, 2464, 3152, 1728, 2400, 1696, 2608,
      1632, 3232, 3264, 2752, 2720, 3585, 3329, 3332, 3588, 3336, 3330, 3586, 3592, 3600,
      3456, 3360, 3648, 3344, 3616, 3392, 3712, 3840]
  | 5 => [
      217, 158, 214, 248, 220, 233, 205, 109, 229, 230, 234, 236, 2201, 1177, 1174, 2198,
      1171, 2204, 2243, 2249, 1193, 1225, 2195, 2137, 2257, 1165, 1204, 2105, 2228, 1201,
      2288, 2123, 1249, 1189, 2134, 2102, 1190, 1129, 2225, 2091, 1240, 2245, 2071, 2273,
      2226, 2168, 2214, 2246, 2153, 2213, 2138, 2274, 2101, 2131, 2149, 2147, 2150, 2162,
      1125, 1196, 1132, 1252, 2161, 2250, 1107, 1123, 1256, 2220, 2276, 1138, 2099, 1075,
      1228, 2252, 1137, 2280, 3209, 2441, 2585, 2697, 1673, 3097, 3203, 3094, 2582, 1670,
      3217, 3220, 2712, 3145, 2438, 2694, 3206, 2452, 3265, 1688, 3205, 3113, 2705, 3079,
      2648, 2706, 3233, 3083, 2753, 1697, 2616, 3124, 2586, 2627, 2574, 3110, 2465, 3156,
      3160, 2612, 2768, 2371, 3139, 2642, 2598, 3086, 3142, 2754, 1603, 3116, 1606, 3091,
      2444, 2581, 2721, 2579, 2380, 3107, 2629, 2595, 2641, 1744, 3248, 2512, 3280, 2672,
      1676, 2634, 1612, 3236, 1700, 3266, 2700, 2472, 3153, 2500, 2468, 3169, 3122, 2597,
      2404, 2657, 3154, 2610, 2736, 2658, 3172, 2528, 3184, 1732, 1640, 1760, 3296, 2756,
      3121, 2504, 2609, 2408, 1736, 3170, 2724, 1704, 1636, 3240, 3272, 2760, 2784, 2728,
      3593, 3457, 3334, 3590, 3713, 3608, 3604, 3587, 3352, 3348, 3340, 3331, 3458, 3596,
      3589, 3460, 3602, 3649, 3364, 3716, 3714, 3601, 3617, 3464, 3361, 3346, 3393, 3396,
      3368, 3362, 3728, 3472, 3620, 3652, 3650, 3656, 3338, 3400, 3394, 3664, 3488, 3618,
      3624, 3594, 3720, 3632, 3376, 3520, 3424, 3680, 3776, 3408, 3744, 3848, 3968]
  | 6 => [
      249, 221, 215, 252, 237, 238, 2265, 2233, 1175, 2206, 2262, 1203, 2296, 1257, 1205,
      2281, 2227, 2266, 1253, 2107, 2157, 2155, 2277, 2170, 2165, 2278, 2282, 2163, 1260,
      1139, 2284, 2457, 3225, 1689, 1686, 3222, 2716, 3219, 3273, 2649, 3267, 2761, 1705,
      2617, 2707, 3161, 3281, 2587, 2776, 3129, 3126, 3249, 2740, 1752, 3312, 3147, 2680,
      2650, 3158, 2614, 3238, 2665, 3177, 2737, 3115, 2757, 2583, 3188, 2738, 3192, 3118,
      3270, 2409, 3173, 2643, 2659, 3162, 2674, 3298, 2476, 3155, 2613, 2412, 3171, 2673,
      2661, 2532, 3186, 3174, 2762, 1708, 1644, 3244, 1764, 3300, 3123, 2508, 2611, 3185,
      2536, 1740, 1768, 3304, 2788, 2792, 3465, 3721, 3353, 3609, 3612, 3606, 3732, 3657,
      3350, 3462, 3718, 3729, 3625, 3736, 3777, 3717, 3591, 3672, 3366, 3745, 3384, 3640,
      3668, 3610, 3651, 3372, 3598, 3654, 3603, 3416, 3653, 3468, 3363, 3404, 3504, 3492,
      3792, 3395, 3666, 3522, 3778, 3628, 3724, 3466, 3665, 3681, 3496, 3428, 3760, 3634,
      3370, 3524, 3536, 3696, 3552, 3748, 3658, 3780, 3746, 3633, 3377, 3409, 3528, 3425,
      3410, 3432, 3426, 3402, 3682, 3684, 3440, 3688, 3808, 3784, 3722, 3752, 3849, 3846,
      3969, 3852, 3970, 3972, 3976, 3984, 4032]
  | 7 => [
      253, 254, 2297, 2235, 2263, 2300, 1261, 2285, 2171, 2167, 2286, 3289, 3257, 3223, 3254,
      3286, 3251, 3320, 2681, 2778, 3181, 2739, 3301, 2682, 3131, 2669, 3179, 3190, 3194,
      3189, 3302, 2675, 3306, 3187, 2540, 1772, 3308, 2796, 3481, 3737, 3734, 3478, 3740,
      3731, 3785, 3673, 3779, 3417, 3641, 3796, 3611, 3800, 3738, 3670, 3761, 3544, 3689,
      3824, 3704, 3674, 3655, 3526, 3782, 3433, 3386, 3470, 3700, 3642, 3726, 3685, 3667,
      3683, 3500, 3436, 3556, 3698, 3810, 3635, 3379, 3411, 3532, 3427, 3697, 3530, 3560,
      3434, 3442, 3686, 3786, 3756, 3812, 3441, 3816, 3754, 3977, 3971, 3974, 3992, 3853,
      4033, 3973, 3854, 3910, 4034, 4048, 4040, 4064]
  | 8 => [
      255, 2301, 2302, 3321, 3259, 3287, 3324, 3309, 2683, 2797, 3195, 3191, 3310, 3801, 3769,
      3742, 3798, 3804, 3763, 3832, 3705, 3802, 3693, 3643, 3813, 3706, 3435, 3702, 3701,
      3814, 3699, 3564, 3818, 3443, 3820, 3993, 3990, 3996, 4041, 4035, 4056, 4038, 3945,
      4080, 3982, 4066, 4044, 4068, 4072]
  | 9 => [
      2303, 3325, 3326, 3833, 3771, 3806, 3836, 3821, 3707, 3451, 3703, 3822, 4057, 3998,
      4054, 4060, 4088, 3949, 4069, 4070, 4074, 4076]
  | 10 => [
      3327, 3837, 3838, 4089, 4062, 4092, 4077, 4078]
  | 11 => [
      3839, 4093, 4094]
  | 12 => [
      4095]
  | _ => []

private def lowerCheck (k : ℕ) : Bool :=
  (witnesses k).all (fun m => (size m).beq k) && ascending (witnesses k)

private lemma lower_of_check {k : ℕ} (h : lowerCheck k = true) :
    (witnesses k).length ≤ signedWilfClassCount k := by
  simp only [lowerCheck, Bool.and_eq_true, List.all_eq_true] at h
  have hmap : ((witnesses k).map count).Nodup :=
    (pairwise_of_ascending _ h.2).map count fun _ _ h => h.ne
  have hnd : (witnesses k).Nodup := List.Nodup.of_map _ hmap
  have hinj : Set.InjOn (fun m => signedInvAvoidCount (patternsOf m))
      ((witnesses k).toFinset : Set ℕ) := by
    intro a ha b hb hab
    refine List.inj_on_of_nodup_map hmap (by simpa using ha) (by simpa using hb) ?_
    funext n
    rw [← count_eq, ← count_eq]
    exact congrFun hab n
  have hsub : (fun m => signedInvAvoidCount (patternsOf m)) '' ((witnesses k).toFinset : Set ℕ) ⊆
      (fun B => signedInvAvoidCount B) '' {B : Finset SignedPattern2 | B.card = k} := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨patternsOf m, (card_patternsOf m).trans
      (Nat.eq_of_beq_eq_true (h.1 m (by simpa using hm))), rfl⟩
  have := Set.ncard_le_ncard hsub ((Set.toFinite _).image _)
  rwa [hinj.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd] at this

private lemma lower_three : lowerCheck 3 = true := by decide +kernel

private lemma lower_four : lowerCheck 4 = true := by decide +kernel

private lemma lower_five : lowerCheck 5 = true := by decide +kernel

private lemma lower_six : lowerCheck 6 = true := by decide +kernel

private lemma lower_large : ∀ k ∈ [7, 8, 9, 10, 11, 12], lowerCheck k = true := by decide +kernel

/-! #### Upper bounds

A set of masks is stored as the number whose bits are its members. Starting from `classes k`, the
sets below grow by masks with the same counts as one already present, until every mask with `k`
bits has been reached. -/

/-- The masks below `2 ^ n` whose bit `s < n` is `b`. -/
private def cube (s : ℕ) (b : Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bif n.beq s then
      Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1) (bif b then Nat.pow 2 n else 0)
    else Nat.lor (cube s b n) (Nat.shiftLeft (cube s b n) (Nat.pow 2 n))

private lemma cube_spec {s : ℕ} {b : Bool} {n m : ℕ} (h : (cube s b n).testBit m = true) :
    s < n ∧ m.testBit s = b ∧ m < 2 ^ n := by
  induction n generalizing m with
  | zero => simp [cube] at h
  | succ n ih =>
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    rw [cube] at h
    cases hn : n.beq s
    · rw [hn, Bool.cond_false] at h
      have h' : (cube s b n ||| cube s b n <<< 2 ^ n).testBit m = true := h
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h'
      rcases h' with h' | ⟨hm, h'⟩
      · obtain ⟨h₀, h₁, h₂⟩ := ih h'
        exact ⟨by omega, h₁, by omega⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [Nat.add_sub_cancel_left] at h'
        obtain ⟨h₀, h₁, h₂⟩ := ih h'
        exact ⟨by omega, by rw [Nat.testBit_two_pow_add_gt h₀]; exact h₁, by omega⟩
    · obtain rfl := Nat.eq_of_beq_eq_true hn
      rw [hn, Bool.cond_true] at h
      cases b
      · have h' : (2 ^ 2 ^ n - 1).testBit m = true := by simpa using h
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h'
        exact ⟨n.lt_succ_self, Nat.testBit_lt_two_pow h', by omega⟩
      · have h' : ((2 ^ 2 ^ n - 1) <<< 2 ^ n).testBit m = true := h
        rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq] at h'
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h'.1
        rw [Nat.add_sub_cancel_left] at h'
        refine ⟨n.lt_succ_self, ?_, by omega⟩
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h'.2]
        rfl

/-- The masks below `2 ^ 12` that contain `S` but not the bit `p`. -/
private def above (S p : ℕ) : ℕ :=
  (List.range 12).foldr (fun i s => bif S.testBit i then Nat.land (cube i true 12) s else s)
    (cube p false 12)

private lemma above_spec {S p m : ℕ} (hS : S < 2 ^ 12) (h : (above S p).testBit m = true) :
    m.testBit p = false ∧ ∀ i, S.testBit i = true → m.testBit i = true := by
  have key (l : List ℕ) (h : (l.foldr (fun i s => bif S.testBit i then
      Nat.land (cube i true 12) s else s) (cube p false 12)).testBit m = true) :
      m.testBit p = false ∧ ∀ i ∈ l, S.testBit i = true → m.testBit i = true := by
    induction l with
    | nil => exact ⟨(cube_spec h).2.1, by simp⟩
    | cons a l ih =>
      rw [List.foldr_cons] at h
      cases ha : S.testBit a
      · rw [ha, Bool.cond_false] at h
        obtain ⟨h₁, h₂⟩ := ih h
        refine ⟨h₁, List.forall_mem_cons.mpr ⟨fun h' => ?_, h₂⟩⟩
        rw [ha] at h'
        cases h'
      · rw [ha, Bool.cond_true, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at h
        obtain ⟨h₁, h₂⟩ := ih h.2
        exact ⟨h₁, List.forall_mem_cons.mpr ⟨fun _ => (cube_spec h.1).2.1, h₂⟩⟩
  obtain ⟨h₁, h₂⟩ := key _ h
  refine ⟨h₁, fun i hi => h₂ i (List.mem_range.mpr ?_) hi⟩
  by_contra h12
  rw [Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp h12)))] at hi
  cases hi

/-- The implications of `rules`, with one implied pattern each. -/
private def single : List (ℕ × ℕ) :=
  wilfTables.rules.flatMap fun r =>
    ((List.range 12).filter fun p => r.2.testBit p).map fun p => (r.1, p)

private lemma same_single {e : ℕ × ℕ} (he : e ∈ single) {m : ℕ}
    (hm : (above e.1 e.2).testBit m = true) : Same m (2 ^ e.2 + m) := by
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have hS : ∀ r ∈ wilfTables.rules, r.1 < 2 ^ 12 := by decide +kernel
  obtain ⟨h₁, h₂⟩ := above_spec (hS r hr) hm
  change m.testBit p = false at h₁
  have e : 2 ^ p + m = m ||| 2 ^ p := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    rcases lt_trichotomy i p with hi | rfl | hi
    · rw [Nat.testBit_two_pow_add_gt hi]
      simp [hi.ne']
    · rw [Nat.testBit_two_pow_add_eq, h₁]
      simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
      have hq : m / 2 ^ p % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h₁
        omega
      have hd : (2 ^ p + m) / 2 ^ (p + 1) = m / 2 ^ (p + 1) := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_left _ (Nat.two_pow_pos p)]
        omega
      have h' := congrArg (fun x => x.testBit j) hd
      simp only [Nat.testBit_div_two_pow] at h'
      have hj : ¬ p = j + (p + 1) := by omega
      rw [show p + j + 1 = j + (p + 1) by omega, h']
      simp [hj]
  change Same m (2 ^ p + m)
  rw [e]
  exact same_add (same_rules _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) (List.mem_filter.mp hp).2 h₂

private def Reach (l : List ℕ) (G : ℕ) : Prop := ∀ m, G.testBit m = true → ∃ u ∈ l, Same m u

private def raise (G : ℕ) : ℕ := single.foldl (fun G e =>
  Nat.lor G (Nat.shiftLeft (Nat.land G (above e.1 e.2)) (Nat.pow 2 e.2))) G

private def lower (G : ℕ) : ℕ := single.foldl (fun G e =>
  Nat.lor G (Nat.land (Nat.shiftRight G (Nat.pow 2 e.2)) (above e.1 e.2))) G

private lemma reach_foldl {l : List ℕ} {f : ℕ → ℕ × ℕ → ℕ}
    (hf : ∀ e ∈ single, ∀ G, Reach l G → Reach l (f G e)) {G : ℕ} (hG : Reach l G) :
    Reach l (single.foldl f G) := by
  have key (s : List (ℕ × ℕ)) (hs : ∀ e ∈ s, ∀ G, Reach l G → Reach l (f G e)) (G : ℕ)
      (hG : Reach l G) : Reach l (s.foldl f G) := by
    induction s generalizing G with
    | nil => exact hG
    | cons e s ih => exact ih (fun e he => hs e (by simp [he])) _ (hs e (by simp) G hG)
  exact key _ hf G hG

private lemma reach_raise {l : List ℕ} {G : ℕ} (hG : Reach l G) : Reach l (raise G) := by
  refine reach_foldl (fun e he G hG m hm => ?_) hG
  have h' : (G ||| (G &&& above e.1 e.2) <<< 2 ^ e.2).testBit m = true := hm
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h'
  rcases h' with h' | ⟨h₁, h₂, h₃⟩
  · exact hG m h'
  · obtain ⟨u, hu, h⟩ := hG _ h₂
    have h' := same_single he h₃
    rw [Nat.add_sub_cancel' h₁] at h'
    exact ⟨u, hu, h'.symm.trans h⟩

private lemma reach_lower {l : List ℕ} {G : ℕ} (hG : Reach l G) : Reach l (lower G) := by
  refine reach_foldl (fun e he G hG m hm => ?_) hG
  have h' : (G ||| (G >>> 2 ^ e.2 &&& above e.1 e.2)).testBit m = true := hm
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true,
    Bool.and_eq_true] at h'
  rcases h' with h' | ⟨h₁, h₂⟩
  · exact hG m h'
  · obtain ⟨u, hu, h⟩ := hG _ h₁
    exact ⟨u, hu, (same_single he h₂).trans h⟩

/-- Add a mask and its form with reversed bars. -/
private def put₂ (a G : ℕ) : ℕ := Nat.lor (Nat.lor (Nat.pow 2 a) (Nat.pow 2 (flip a))) G

private lemma reach_put₂ {l : List ℕ} {a u G : ℕ} (hu : u ∈ l) (ha : Same a u) (hG : Reach l G) :
    Reach l (put₂ a G) := by
  intro m hm
  have h' : ((2 ^ a ||| 2 ^ flip a) ||| G).testBit m = true := hm
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h'
  rcases h' with (rfl | rfl) | h'
  · exact ⟨u, hu, ha⟩
  · exact ⟨u, hu, (same_flip a).symm.trans ha⟩
  · exact hG m h'

private def join : List (ℕ × ℕ) → ℕ → ℕ
  | [], G => G
  | e :: s, G => bif G.testBit e.1 || G.testBit e.2 then join s (put₂ e.1 (put₂ e.2 G))
    else join s G

private lemma reach_join {l : List ℕ} {s : List (ℕ × ℕ)} (hs : ∀ e ∈ s, Same e.1 e.2) {G : ℕ}
    (hG : Reach l G) : Reach l (join s G) := by
  induction s generalizing G with
  | nil => exact hG
  | cons e s ih =>
    have he := hs e (by simp)
    have ih' {G : ℕ} := ih (fun e he => hs e (by simp [he])) (G := G)
    rw [join]
    cases h : G.testBit e.1 || G.testBit e.2
    · exact ih' hG
    · rw [Bool.or_eq_true] at h
      obtain ⟨u, hu, h₁, h₂⟩ : ∃ u ∈ l, Same e.1 u ∧ Same e.2 u := by
        rcases h with h | h
        · obtain ⟨u, hu, h'⟩ := hG _ h
          exact ⟨u, hu, h', he.symm.trans h'⟩
        · obtain ⟨u, hu, h'⟩ := hG _ h
          exact ⟨u, hu, he.trans h', h'⟩
      exact ih' (reach_put₂ hu h₁ (reach_put₂ hu h₂ hG))

private def grow (G : ℕ) : ℕ := lower (join links.reverse (join links (raise G)))

private lemma reach_grow {l : List ℕ} {G : ℕ} (hG : Reach l G) : Reach l (grow G) :=
  reach_lower (reach_join (fun e he => same_links e (List.mem_reverse.mp he))
    (reach_join same_links (reach_raise hG)))

private def start₂ (l : List ℕ) : ℕ := l.foldr put₂ 0

private lemma reach_start₂ (l : List ℕ) : Reach l (start₂ l) := by
  have key (s : List ℕ) (hs : ∀ a ∈ s, a ∈ l) : Reach l (start₂ s) := by
    induction s with
    | nil => exact fun m hm => by simp [start₂] at hm
    | cons a s ih =>
      exact reach_put₂ (hs a (by simp)) (fun _ => rfl) (ih fun b hb => hs b (by simp [hb]))
  exact key l fun _ h => h

/-- The masks below `2 ^ n` with exactly `k` bits. -/
private def slice : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => slice n 0
  | n + 1, k + 1 => Nat.lor (slice n (k + 1)) (Nat.shiftLeft (slice n k) (Nat.pow 2 n))

private lemma slice_spec {n m : ℕ} (hm : m < 2 ^ n) :
    (slice n ((List.range n).filter fun i => m.testBit i).length).testBit m = true := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by simpa using hm
    rfl
  | succ n ih =>
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hor (k : ℕ) : slice (n + 1) (k + 1) = slice n (k + 1) ||| slice n k <<< 2 ^ n := rfl
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : m < 2 ^ n
    · have h₁ := ih h
      have h₂ : m.testBit n = false := Nat.testBit_lt_two_pow h
      simp only [List.filter_cons, h₂, Bool.false_eq_true, ite_false, List.filter_nil,
        List.length_nil, add_zero]
      cases hk : ((List.range n).filter fun i => m.testBit i).length with
      | zero => rwa [hk] at h₁
      | succ k =>
        rw [hk] at h₁
        rw [hor, Nat.testBit_or, h₁, Bool.true_or]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      have hr : r < 2 ^ n := by omega
      have h₂ : (2 ^ n + r).testBit n = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]
        rfl
      have h₃ : ((List.range n).filter fun i => (2 ^ n + r).testBit i) =
          (List.range n).filter fun i => r.testBit i :=
        List.filter_congr fun i hi => Nat.testBit_two_pow_add_gt (List.mem_range.mp hi) r
      simp only [List.filter_cons, h₂, ite_true, List.filter_nil, List.length_cons,
        List.length_nil, h₃]
      rw [zero_add, hor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, ih hr]
      simp

/-- One mask for each class of the sets of `k` patterns. For `k = 5` the counts of the last mask
(`805`) and of `3272` are not compared, so its class may occur twice. -/
private def classes (k : ℕ) : List ℕ := witnesses k ++ bif k.beq 5 then [805] else []

private def upperCheck (k : ℕ) : Bool :=
  (Nat.land (slice 12 k) (grow (grow (grow (start₂ (classes k)))))).beq (slice 12 k)

private lemma upper_of_check {k : ℕ} (h : upperCheck k = true) :
    signedWilfClassCount k ≤ (classes k).length := by
  have hsub : (fun B => signedInvAvoidCount B) '' {B : Finset SignedPattern2 | B.card = k} ⊆
      count '' ((classes k).toFinset : Set ℕ) := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨m, hm, rfl⟩ := exists_mask B
    have hs : size m = k := (card_patternsOf m).symm.trans hB
    have h₁ : (slice 12 k).testBit m = true := hs ▸ slice_spec (n := 12) hm
    have h₂ : (slice 12 k &&& grow (grow (grow (start₂ (classes k))))) = slice 12 k :=
      Nat.eq_of_beq_eq_true h
    rw [← h₂, Nat.testBit_and, Bool.and_eq_true] at h₁
    obtain ⟨u, hu, h'⟩ := reach_grow (reach_grow (reach_grow (reach_start₂ _))) m h₁.2
    exact ⟨u, by simpa using hu, funext fun n => ((count_eq m n).trans (h' n)).symm⟩
  calc signedWilfClassCount k
      ≤ (count '' ((classes k).toFinset : Set ℕ)).ncard :=
        Set.ncard_le_ncard hsub ((Set.toFinite _).image _)
    _ ≤ ((classes k).toFinset : Set ℕ).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ (classes k).length := by
      rw [Set.ncard_coe_finset]
      exact List.toFinset_card_le _

private lemma upper_all : ∀ k ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12], upperCheck k = true := by
  decide +kernel

private lemma count_eq_of_checks {k : ℕ} (hl : lowerCheck k = true) (hu : upperCheck k = true)
    (h : (classes k).length = (witnesses k).length) :
    signedWilfClassCount k = (witnesses k).length :=
  le_antisymm (h ▸ upper_of_check hu) (lower_of_check hl)

end

@[expose] public section

/-- **Signed Wilf classes of sets of three to twelve patterns.** Let $\mathrm{sw}_k$ be the number
of Wilf-equivalence classes among the sets of $k$ length-2 signed patterns. Then
$\mathrm{sw}_3 = 93$, $\mathrm{sw}_4 = 195$, $239 \le \mathrm{sw}_5 \le 240$, $\mathrm{sw}_6 = 190$,
$\mathrm{sw}_7 = 107$, $\mathrm{sw}_8 = 49$, $\mathrm{sw}_9 = 22$, $\mathrm{sw}_{10} = 8$,
$\mathrm{sw}_{11} = 3$ and $\mathrm{sw}_{12} = 1$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 1 (`integers-2026-A74-thm-1`). -/
public theorem signedWilfClassCount_three_to_twelve :
    signedWilfClassCount 3 = 93 ∧ signedWilfClassCount 4 = 195 ∧
    239 ≤ signedWilfClassCount 5 ∧ signedWilfClassCount 5 ≤ 240 ∧
    signedWilfClassCount 6 = 190 ∧ signedWilfClassCount 7 = 107 ∧ signedWilfClassCount 8 = 49 ∧
    signedWilfClassCount 9 = 22 ∧ signedWilfClassCount 10 = 8 ∧ signedWilfClassCount 11 = 3 ∧
    signedWilfClassCount 12 = 1
    := by
  have hu := upper_all
  exact ⟨count_eq_of_checks lower_three (hu 3 (by decide)) rfl,
    count_eq_of_checks lower_four (hu 4 (by decide)) rfl, lower_of_check lower_five,
    upper_of_check (hu 5 (by decide)), count_eq_of_checks lower_six (hu 6 (by decide)) rfl,
    count_eq_of_checks (lower_large 7 (by decide)) (hu 7 (by decide)) rfl,
    count_eq_of_checks (lower_large 8 (by decide)) (hu 8 (by decide)) rfl,
    count_eq_of_checks (lower_large 9 (by decide)) (hu 9 (by decide)) rfl,
    count_eq_of_checks (lower_large 10 (by decide)) (hu 10 (by decide)) rfl,
    count_eq_of_checks (lower_large 11 (by decide)) (hu 11 (by decide)) rfl,
    count_eq_of_checks (lower_large 12 (by decide)) (hu 12 (by decide)) rfl⟩

end

end MetaMathlibExt
