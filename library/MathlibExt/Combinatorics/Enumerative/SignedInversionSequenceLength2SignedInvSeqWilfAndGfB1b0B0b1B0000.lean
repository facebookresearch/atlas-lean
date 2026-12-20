/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Signed inversion sequences in class C46

This module proves the two Wilf-equivalences by exchanging occurrence endpoints and
identifying shared avoiders. It derives the coefficient formula from a tail-count recurrence
and finite approximations to the associated power series.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C46).
-/

namespace MetaMathlibExt

open Nat PowerSeries

@[expose] public section

private abbrev patterns (lastPlain : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, !lastPlain, lastPlain⟩,
    ⟨.eq, false, false⟩}

private def Good (lastPlain : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) : Prop :=
  (∀ i j, (e i).2 = false → (e j).2 = false → (e i).1 = (e j).1 → i = j) ∧
  (∀ i j, (e i).2 = true → (e j).2 = true → (e i).1 = (e j).1) ∧
  (∀ i, (e i).2 = false → ∀ j, (e j).1 = (e i).1 →
    if lastPlain then j ≤ i else i ≤ j)

private theorem good_iff (lastPlain : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) :
    (∀ p ∈ patterns lastPlain, ¬ SignedInvSeqContains e p) ↔ Good lastPlain e := by
  have pair (i j : Fin n) (hij : i < j) :
      (∀ p ∈ patterns lastPlain, ¬ SignedInvSeqContains e p) →
        ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ patterns lastPlain :=
    fun h hm => h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj he
      rcases lt_trichotomy i j with hij | hij | hij
      · have hp := pair i j hij h
        simp [patterns, hi, hj, he] at hp
      · exact hij
      · have hp := pair j i hij h
        simp [patterns, hi, hj, he] at hp
    · intro i j hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · have hp := pair i j hij h
        simp only [patterns, Finset.mem_insert, Finset.mem_singleton,
          SignedPattern2.mk.injEq, hi, hj] at hp
        cases hc : compare (e i).1 (e j).1 <;> simp [hc] at hp
        exact compare_eq_iff_eq.mp hc
      · subst j; rfl
      · have hp := pair j i hij h
        simp only [patterns, Finset.mem_insert, Finset.mem_singleton,
          SignedPattern2.mk.injEq, hi, hj] at hp
        cases hc : compare (e j).1 (e i).1 <;> simp [hc] at hp
        exact (compare_eq_iff_eq.mp hc).symm
    · intro i hi j he
      cases lastPlain
      · change i ≤ j
        by_contra hn
        have hp := pair j i (lt_of_not_ge hn) h
        cases hj : (e j).2 <;> simp [patterns, hi, hj, he] at hp
      · change j ≤ i
        by_contra hn
        have hp := pair i j (lt_of_not_ge hn) h
        cases hj : (e j).2 <;> simp [patterns, hi, hj, he] at hp
  · rintro ⟨hplain, hbar, hend⟩ p hp ⟨i, j, hij, hc, hi, hj⟩
    simp only [patterns, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have he := hbar i j hi hj
      rw [he] at hc
      simp at hc
    · have he := hbar i j hi hj
      rw [he] at hc
      simp at hc
    · have he := compare_eq_iff_eq.mp hc
      cases lastPlain
      · have hle := hend j hj i he
        exact (not_lt_of_ge hle) hij
      · have hle := hend i hi j he.symm
        exact (not_lt_of_ge hle) hij
    · exact (_root_.ne_of_lt hij) (hplain i j hi hj (compare_eq_iff_eq.mp hc))

private def positions {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => (e j).1 = (e i).1

private theorem mem_positions {n : ℕ} (e : Fin n → ℕ × Bool) (i j : Fin n) :
    j ∈ positions e i ↔ (e j).1 = (e i).1 := by simp [positions]

private def lo {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : Fin n :=
  (positions e i).min' ⟨i, (mem_positions e i i).mpr rfl⟩

private def hi {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : Fin n :=
  (positions e i).max' ⟨i, (mem_positions e i i).mpr rfl⟩

private theorem lo_value {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) :
    (e (lo e i)).1 = (e i).1 :=
  (mem_positions e i _).mp (Finset.min'_mem _ _)

private theorem hi_value {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) :
    (e (hi e i)).1 = (e i).1 :=
  (mem_positions e i _).mp (Finset.max'_mem _ _)

private theorem lo_le {n : ℕ} (e : Fin n → ℕ × Bool) (i j : Fin n)
    (h : (e j).1 = (e i).1) : lo e i ≤ j :=
  Finset.min'_le _ _ ((mem_positions e i j).mpr h)

private theorem le_hi {n : ℕ} (e : Fin n → ℕ × Bool) (i j : Fin n)
    (h : (e j).1 = (e i).1) : j ≤ hi e i :=
  Finset.le_max' _ _ ((mem_positions e i j).mpr h)

private theorem ends_same {n : ℕ} (e : Fin n → ℕ × Bool) (i j : Fin n)
    (h : (e i).1 = (e j).1) : lo e i = lo e j ∧ hi e i = hi e j := by
  have hs : positions e i = positions e j := by ext k; simp [mem_positions, h]
  exact ⟨by simp only [lo, hs], by simp only [hi, hs]⟩

private def flipIndex {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : Fin n :=
  Equiv.swap (lo e i) (hi e i) i

private theorem flip_value {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) :
    (e (flipIndex e i)).1 = (e i).1 := by
  by_cases hl : i = lo e i
  · exact (congrArg (fun k => (e k).1)
      ((congrArg (Equiv.swap (lo e i) (hi e i)) hl).trans
        (Equiv.swap_apply_left _ _))).trans (hi_value e i)
  by_cases hh : i = hi e i
  · exact (congrArg (fun k => (e k).1)
      ((congrArg (Equiv.swap (lo e i) (hi e i)) hh).trans
        (Equiv.swap_apply_right _ _))).trans (lo_value e i)
  · rw [flipIndex, Equiv.swap_apply_of_ne_of_ne hl hh]

private theorem flip_involutive {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) :
    flipIndex e (flipIndex e i) = i := by
  have hs := ends_same e (flipIndex e i) i (flip_value e i)
  change (Equiv.swap (lo e (flipIndex e i)) (hi e (flipIndex e i))) (flipIndex e i) = i
  rw [hs.1, hs.2]
  exact Equiv.swap_apply_self _ _ i

private def flip {n : ℕ} (e : Fin n → ℕ × Bool) : Fin n → ℕ × Bool :=
  fun i => e (flipIndex e i)

private theorem flip_flip {n : ℕ} (e : Fin n → ℕ × Bool) : flip (flip e) = e := by
  have hp (i : Fin n) : positions (flip e) i = positions e i := by
    ext j
    simp only [mem_positions, flip, flip_value]
  have hl (i : Fin n) : lo (flip e) i = lo e i := by simp only [lo, hp]
  have hh (i : Fin n) : hi (flip e) i = hi e i := by simp only [hi, hp]
  funext i
  change e (flipIndex e (flipIndex (flip e) i)) = e i
  simp only [flipIndex, hl, hh]
  exact congrArg e (flip_involutive e i)

private theorem good_flip (lastPlain : Bool) {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : Good lastPlain e) : Good (!lastPlain) (flip e) := by
  obtain ⟨hplain, hbar, hend⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj he
    have hf := hplain (flipIndex e i) (flipIndex e j) hi hj he
    simpa only [flip_involutive] using congrArg (flipIndex e) hf
  · intro i j hi hj
    exact hbar (flipIndex e i) (flipIndex e j) hi hj
  · intro i hpi j he
    have he' : (e j).1 = (e i).1 := by simpa only [flip, flip_value] using he
    cases lastPlain
    · change j ≤ i
      have hl : flipIndex e i = lo e i := by
        apply le_antisymm
        · exact hend _ hpi _ (lo_value e i |>.trans (flip_value e i).symm)
        · exact lo_le e i _ (flip_value e i)
      have hh : i = hi e i := by
        have hx := flip_involutive e i
        rw [hl] at hx
        have ht := ends_same e (lo e i) i (lo_value e i)
        simpa [flipIndex, ht.1, ht.2] using hx.symm
      rw [hh]
      exact le_hi e i j he'
    · change i ≤ j
      have hh : flipIndex e i = hi e i := by
        apply le_antisymm
        · exact le_hi e i _ (flip_value e i)
        · exact hend _ hpi _ (hi_value e i |>.trans (flip_value e i).symm)
      have hl : i = lo e i := by
        have hx := flip_involutive e i
        rw [hh] at hx
        have ht := ends_same e (hi e i) i (hi_value e i)
        simpa [flipIndex, ht.1, ht.2] using hx.symm
      rw [hl]
      exact lo_le e i j he'

private theorem first_equality (n : ℕ) :
    signedInvAvoidCount (patterns false) n = signedInvAvoidCount (patterns true) n := by
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨flip e.val, fun i => (flip_value e.val i).trans_le (e.property.1 i),
      (good_iff true _).mpr (good_flip false _ ((good_iff false _).mp e.property.2))⟩
    invFun := fun e => ⟨flip e.val, fun i => (flip_value e.val i).trans_le (e.property.1 i),
      (good_iff false _).mpr (good_flip true _ ((good_iff true _).mp e.property.2))⟩
    left_inv := fun e => Subtype.ext (flip_flip e.val)
    right_inv := fun e => Subtype.ext (flip_flip e.val) }

private abbrev sharedPatterns : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩}

private def Shared {n : ℕ} (e : Fin n → ℕ × Bool) : Prop :=
  (∀ i j, i < j → (e i).2 = false → (e i).1 ≠ (e j).1) ∧
  (∀ i j, i < j → (e i).2 = true → (e j).2 = true → (e j).1 ≤ (e i).1)

private theorem shared_iff {n : ℕ} (e : Fin n → ℕ × Bool) :
    (∀ p ∈ sharedPatterns, ¬ SignedInvSeqContains e p) ↔ Shared e := by
  constructor
  · intro h
    constructor
    · intro i j hij hi he
      cases hj : (e j).2
      · exact h ⟨.eq, false, false⟩ (by simp [sharedPatterns])
          ⟨i, j, hij, compare_eq_iff_eq.mpr he, hi, hj⟩
      · exact h ⟨.eq, false, true⟩ (by simp [sharedPatterns])
          ⟨i, j, hij, compare_eq_iff_eq.mpr he, hi, hj⟩
    · intro i j hij hi hj
      by_contra hn
      exact h ⟨.lt, true, true⟩ (by simp [sharedPatterns])
        ⟨i, j, hij, compare_lt_iff_lt.mpr (lt_of_not_ge hn), hi, hj⟩
  · rintro ⟨hp, hb⟩ p hm ⟨i, j, hij, hc, hi, hj⟩
    simp only [sharedPatterns, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact (not_lt_of_ge (hb i j hij hi hj)) (compare_lt_iff_lt.mp hc)
    · exact hp i j hij hi (compare_eq_iff_eq.mp hc)
    · exact hp i j hij hi (compare_eq_iff_eq.mp hc)

private theorem prefix_forced {n : ℕ} (e : Fin n → ℕ × Bool)
    (bound : ∀ i, (e i).1 ≤ i.val) (h : Shared e) (i : Fin n)
    (before : ∀ j, j < i → (e j).2 = false) : (e i).1 = i.val := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply le_antisymm (bound i)
    by_contra hn
    have hlt : (e i).1 < i.val := lt_of_not_ge hn
    let j : Fin n := ⟨(e i).1, hlt.trans i.isLt⟩
    have hji : j < i := hlt
    have hj := ih j hji (fun k hk => before k (hk.trans hji))
    exact h.1 j i hji (before j hji) hj

private theorem shared_no_bar_descent {n : ℕ} (e : Fin n → ℕ × Bool)
    (bound : ∀ i, (e i).1 ≤ i.val) (h : Shared e) (i j : Fin n)
    (hij : i < j) (hi : (e i).2 = true) : (e i).1 ≤ (e j).1 := by
  let bars := Finset.univ.filter fun k : Fin n => (e k).2 = true
  have hne : bars.Nonempty := ⟨i, by simp [bars, hi]⟩
  let k := bars.min' hne
  have hk : (e k).2 = true := (Finset.mem_filter.mp (Finset.min'_mem bars hne)).2
  have hki : k ≤ i := Finset.min'_le bars i (by simp [bars, hi])
  have before (a : Fin n) (ha : a < k) : (e a).2 = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have hka : k ≤ a := Finset.min'_le bars a (by simp [bars, hb])
    exact (not_lt_of_ge hka) ha
  have hkval := prefix_forced e bound h k before
  have lower (a : Fin n) (ha : k ≤ a) : k.val ≤ (e a).1 := by
    by_contra hn
    have hlt : (e a).1 < k.val := lt_of_not_ge hn
    let b : Fin n := ⟨(e a).1, hlt.trans k.isLt⟩
    have hbk : b < k := hlt
    have hbval := prefix_forced e bound h b (fun c hc => before c (hc.trans hbk))
    exact h.1 b a (hbk.trans_le ha) (before b hbk) hbval
  have hiv : (e i).1 = k.val := by
    apply le_antisymm
    · rcases hki.eq_or_lt with rfl | hki
      · exact hkval.le
      · exact (h.2 k i hki hk hi).trans hkval.le
    · exact lower i hki
  rw [hiv]
  exact lower j (hki.trans hij.le)

private abbrev laterPatterns (bar : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, bar⟩, ⟨.lt, true, true⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩}

private theorem later_iff (bar : Bool) {n : ℕ} (e : Fin n → ℕ × Bool)
    (bound : ∀ i, (e i).1 ≤ i.val) :
    (∀ p ∈ laterPatterns bar, ¬ SignedInvSeqContains e p) ↔ Shared e := by
  constructor
  · intro h
    apply (shared_iff e).mp
    intro p hp
    exact h p (by simp only [laterPatterns, sharedPatterns, Finset.mem_insert,
      Finset.mem_singleton] at hp ⊢; tauto)
  · intro h p hp hc
    simp only [laterPatterns, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | hp
    · obtain ⟨i, j, hij, ho, hi, _⟩ := hc
      exact (not_lt_of_ge (shared_no_bar_descent e bound h i j hij hi))
        (compare_gt_iff_gt.mp ho)
    · exact (shared_iff e).mpr h p (by simpa only [sharedPatterns, Finset.mem_insert,
        Finset.mem_singleton] using hp) hc

private theorem second_equality (n : ℕ) :
    signedInvAvoidCount (laterPatterns true) n = signedInvAvoidCount (laterPatterns false) n := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun e => and_congr_right fun bound =>
    (later_iff true e bound).trans (later_iff false e bound).symm

private def TailValid (m : ℕ) (used : Finset ℕ) (t : ℕ) {n : ℕ}
    (e : Fin n → ℕ × Bool) : Prop :=
  (∀ i, (e i).1 ≤ m + i.val) ∧
  (∀ i, (e i).1 ∉ used ∧ ((e i).2 = true → (e i).1 = t)) ∧
  (∀ i j, i < j → (e i).2 = false → (e i).1 ≠ (e j).1)

private abbrev Tails (m : ℕ) (used : Finset ℕ) (t n : ℕ) :=
  {e : Fin n → ℕ × Bool // TailValid m used t e}

private instance tailsFinite (m : ℕ) (used : Finset ℕ) (t n : ℕ) :
    Finite (Tails m used t n) := by
  apply Finite.of_injective
    (f := fun (e : Tails m used t n) (i : Fin n) =>
      ((⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩ : Fin (m + i.val + 1)),
        (e.val i).2))
  intro e f h
  apply Subtype.ext
  funext i
  exact Prod.ext (congrArg (fun a => (a i).1.val) h) (congrArg (fun a => (a i).2) h)

private theorem tail_cons (m : ℕ) (used : Finset ℕ) (t : ℕ) {n : ℕ}
    (a : ℕ × Bool) (e : Fin n → ℕ × Bool) :
    TailValid m used t (Fin.cons a e) ↔
      a.1 ≤ m ∧ a.1 ∉ used ∧ (a.2 = true → a.1 = t) ∧
        TailValid (m + 1) (if a.2 then used else insert a.1 used) t e := by
  constructor
  · rintro ⟨hb, hu, hp⟩
    refine ⟨by simpa using hb 0, (hu 0).1, (hu 0).2, ?_, ?_, ?_⟩
    · intro i
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hb i.succ
    · intro i
      have hi := hu i.succ
      cases ha : a.2
      · refine ⟨?_, hi.2⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, not_or]
        exact ⟨(hp 0 i.succ (Fin.succ_pos i) ha).symm, hi.1⟩
      · simpa [ha] using hi
    · intro i j hij hi
      exact hp i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi
  · rintro ⟨hb, hu, ht, he, hs, hp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hb
      | succ i =>
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he i
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hu, ht⟩
      | succ i =>
        refine ⟨?_, (hs i).2⟩
        simp only [Fin.cons_succ]
        cases ha : a.2
        · exact fun hmem => (hs i).1 (by simp [ha, hmem])
        · simpa [ha] using (hs i).1
    · intro i j hij hi
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          have hj := (hs j).1
          simp only [Fin.cons_zero] at hi
          intro heq
          simp only [Fin.cons_zero, Fin.cons_succ] at heq
          exact hj (by simp [hi, heq.symm])
        | succ i => exact hp i j (Fin.succ_lt_succ_iff.mp hij) hi

private abbrev Available (m : ℕ) (used : Finset ℕ) :=
  ↥(Finset.range (m + 1) \ used)

private def tailSplitEquiv (m : ℕ) (used : Finset ℕ) (t n : ℕ) (ht : t ≤ m) :
    Tails m used t (n + 1) ≃
      (Σ a : Available m used, Tails (m + 1) (insert a.val used) t n) ⊕
        {_e : Tails (m + 1) used t n // t ∉ used} where
  toFun e := by
    have h := (tail_cons m used t (e.val 0) (Fin.tail e.val)).mp
      (by simpa using e.property)
    if ha : (e.val 0).2 = false then
      exact .inl ⟨⟨(e.val 0).1, by simp [Finset.mem_sdiff, h.1, h.2.1]⟩,
        ⟨Fin.tail e.val, by simpa [ha] using h.2.2.2⟩⟩
    else
      have hb : (e.val 0).2 = true := by cases hb : (e.val 0).2 <;> simp_all
      have heq := h.2.2.1 hb
      exact .inr ⟨⟨Fin.tail e.val, by simpa [hb] using h.2.2.2⟩, heq ▸ h.2.1⟩
  invFun e := match e with
    | .inl ⟨a, v⟩ => ⟨Fin.cons (a.val, false) v.val,
        (tail_cons m used t _ _).mpr ⟨Nat.le_of_lt_succ
          (Finset.mem_range.mp (Finset.mem_sdiff.mp a.property).1),
          (Finset.mem_sdiff.mp a.property).2, by simp, v.property⟩⟩
    | .inr v => ⟨Fin.cons (t, true) v.val.val,
        (tail_cons m used t _ _).mpr ⟨ht, v.property, fun _ => rfl, v.val.property⟩⟩
  left_inv e := by
    apply Subtype.ext
    by_cases ha : (e.val 0).2 = false
    · simp only [ha, dite_true]
      change Fin.cons ((e.val 0).1, false) (Fin.tail e.val) = e.val
      rw [← (Prod.ext rfl ha : e.val 0 = ((e.val 0).1, false))]
      exact Fin.cons_self_tail e.val
    · have hb : (e.val 0).2 = true := by cases hb : (e.val 0).2 <;> simp_all
      have heq := ((tail_cons m used t (e.val 0) (Fin.tail e.val)).mp
        (by simpa using e.property)).2.2.1 hb
      simp only [hb, Bool.true_eq_false, dite_false]
      change Fin.cons (t, true) (Fin.tail e.val) = e.val
      rw [← (Prod.ext heq hb : e.val 0 = (t, true))]
      exact Fin.cons_self_tail e.val
  right_inv e := by
    cases e with
    | inl v => obtain ⟨a, v⟩ := v; simp; rfl
    | inr v => simp

private def tailCount (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => b * tailCount b n + tailCount (b + 1) n + (b + 1) ^ n

private theorem tail_zero (m : ℕ) (used : Finset ℕ) (t : ℕ) :
    Nat.card (Tails m used t 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨inferInstance, ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩⟩⟩

private theorem tail_card (n m : ℕ) (used : Finset ℕ) (t b : ℕ)
    (hu : used ⊆ Finset.range (m + 1)) (ht : t ≤ m) (hcard : used.card + b = m) :
    Nat.card (Tails m used t n) =
      if t ∈ used then (b + 1) ^ n else tailCount b n := by
  classical
  induction n generalizing m used b with
  | zero => rw [tail_zero]; simp only [tailCount, pow_zero, ite_self]
  | succ n ih =>
    have hau (a : Available m used) : a.val ∉ used := (Finset.mem_sdiff.mp a.property).2
    have hab (a : Available m used) : a.val ≤ m :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sdiff.mp a.property).1)
    have hui (a : Available m used) : insert a.val used ⊆ Finset.range (m + 1 + 1) := by
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have := hab a; simp only [Finset.mem_range]; omega
      · have hb := Finset.mem_range.mp (hu hx)
        simp only [Finset.mem_range]; omega
    have hub : used ⊆ Finset.range (m + 1 + 1) :=
      hu.trans (Finset.range_mono (by omega))
    have ha (a : Available m used) :
        Nat.card (Tails (m + 1) (insert a.val used) t n) =
          if t ∈ insert a.val used then (b + 1) ^ n else tailCount b n :=
      ih (m + 1) (insert a.val used) b (hui a) (by omega)
        (by rw [Finset.card_insert_of_notMem (hau a)]; omega)
    have hb : Nat.card (Tails (m + 1) used t n) =
        if t ∈ used then (b + 1 + 1) ^ n else tailCount (b + 1) n :=
      ih (m + 1) used (b + 1) hub (by omega) (by omega)
    have hc : Fintype.card (Available m used) = b + 1 := by
      rw [Fintype.card_coe]
      rw [Finset.card_sdiff_of_subset hu, Finset.card_range]
      omega
    rw [Nat.card_congr (tailSplitEquiv m used t n ht), Nat.card_sum, Nat.card_sigma]
    by_cases htu : t ∈ used
    · have : IsEmpty {e : Tails (m + 1) used t n // t ∉ used} :=
        ⟨fun e => e.property htu⟩
      rw [Nat.card_of_isEmpty]
      simp only [htu, ite_true, add_zero]
      simp_rw [ha, Finset.mem_insert, htu, or_true, ite_true]
      simp only [Finset.sum_const, Finset.card_univ, hc, smul_eq_mul]
      exact (_root_.pow_succ' (b + 1) n).symm
    · have he : {e : Tails (m + 1) used t n // t ∉ used} ≃
          Tails (m + 1) used t n :=
        { toFun := Subtype.val, invFun := fun e => ⟨e, htu⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr he, hb]
      simp only [htu, ite_false, tailCount]
      let a : Available m used := ⟨t, by simp [Finset.mem_sdiff, ht, htu]⟩
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a)]
      rw [ha a]
      simp only [a, Finset.mem_insert_self, ite_true]
      have hs : (∑ x ∈ Finset.univ \ {a},
          Nat.card (Tails (m + 1) (insert x.val used) t n)) = b * tailCount b n := by
        have hxa (x : Available m used) (hx : x ∈ Finset.univ \ {a}) : t ≠ x.val := by
          have hne := (Finset.mem_sdiff.mp hx).2
          intro heq
          apply hne
          simp only [Finset.mem_singleton]
          exact Subtype.ext heq.symm
        simp_rw [ha]
        calc
          _ = ∑ _x ∈ Finset.univ \ {a}, tailCount b n :=
            Finset.sum_congr rfl fun x hx => by simp [Finset.mem_insert, htu, hxa x hx]
          _ = b * tailCount b n := by
            simp only [Finset.sum_const, smul_eq_mul]
            have hsz : (Finset.univ \ {a}).card = b := by
              rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ a)),
                Finset.card_univ, Finset.card_singleton, hc]
              omega
            rw [hsz]
      rw [hs]
      omega

private abbrev Words (n : ℕ) :=
  {e : Fin n → ℕ × Bool // (∀ i, (e i).1 ≤ i.val) ∧ Shared e}

private theorem word_count (n : ℕ) :
    signedInvAvoidCount (laterPatterns true) n = Nat.card (Words n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right fun bound =>
    later_iff true e bound)

private instance wordsFinite (n : ℕ) : Finite (Words n) := by
  apply Finite.of_injective
    (f := fun (e : Words n) (i : Fin n) =>
      ((⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩ : Fin (i.val + 1)),
        (e.val i).2))
  intro e f h
  apply Subtype.ext
  funext i
  exact Prod.ext (congrArg (fun a => (a i).1.val) h) (congrArg (fun a => (a i).2) h)

private def removePlain {n : ℕ} (e : Words (n + 1)) (ha : (e.val 0).2 = false) : Words n := by
  have hzero : (e.val 0).1 = 0 := Nat.le_zero.mp (e.property.1 0)
  have hpos (i : Fin n) : 0 < (e.val i.succ).1 := by
    have hne := e.property.2.1 0 i.succ (Fin.succ_pos i) ha
    omega
  refine ⟨fun i => ((e.val i.succ).1 - 1, (e.val i.succ).2), ?_, ?_, ?_⟩
  · intro i
    have hb := e.property.1 i.succ
    simp only [Fin.val_succ] at hb
    dsimp
    omega
  · intro i j hij hi he
    have hp := e.property.2.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi
    have hpi := hpos i
    have hpj := hpos j
    dsimp at he
    omega
  · intro i j hij hi hj
    have hb := e.property.2.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi hj
    dsimp
    omega

private def removeBar {n : ℕ} (e : Words (n + 1)) (ha : (e.val 0).2 = true) :
    Tails 1 ∅ 0 n := by
  refine ⟨Fin.tail e.val, ?_, ?_, ?_⟩
  · intro i
    change (e.val i.succ).1 ≤ 1 + i.val
    simpa [Nat.add_comm] using e.property.1 i.succ
  · intro i
    refine ⟨by simp, ?_⟩
    intro hi
    have hb := e.property.2.2 0 i.succ (Fin.succ_pos i) ha hi
    have hzero : (e.val 0).1 = 0 := Nat.le_zero.mp (e.property.1 0)
    exact Nat.eq_zero_of_le_zero (hzero ▸ hb)
  · intro i j hij hi
    exact e.property.2.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi

private def prependPlain {n : ℕ} (e : Words n) : Words (n + 1) := by
  refine ⟨Fin.cons (0, false) (fun i => ((e.val i).1 + 1, (e.val i).2)), ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using Nat.succ_le_succ (e.property.1 i)
  · intro i j hij hi he
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => simp at he
      | succ i =>
        exact e.property.2.1 i j (Fin.succ_lt_succ_iff.mp hij) hi
          (Nat.add_right_cancel he)
  · intro i j hij hi hj
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => simp at hi
      | succ i =>
        exact Nat.succ_le_succ (e.property.2.2 i j (Fin.succ_lt_succ_iff.mp hij) hi hj)

private def prependBar {n : ℕ} (e : Tails 1 ∅ 0 n) : Words (n + 1) := by
  refine ⟨Fin.cons (0, true) e.val, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa [Nat.add_comm] using e.property.1 i
  · intro i j hij hi he
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => simp at hi
      | succ i => exact e.property.2.2 i j (Fin.succ_lt_succ_iff.mp hij) hi he
  · intro i j hij hi hj
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      have hjzero := (e.property.2.1 j).2 hj
      cases i using Fin.cases with
      | zero => simpa using hjzero.le
      | succ i =>
        have hizero := (e.property.2.1 i).2 hi
        simp only [Fin.cons_succ]
        omega

private def wordSplitEquiv (n : ℕ) : Words (n + 1) ≃ Words n ⊕ Tails 1 ∅ 0 n where
  toFun e := if ha : (e.val 0).2 = false then .inl (removePlain e ha)
    else .inr (removeBar e (by cases hb : (e.val 0).2 <;> simp_all))
  invFun := Sum.elim prependPlain prependBar
  left_inv e := by
    apply Subtype.ext
    have hzero : (e.val 0).1 = 0 := Nat.le_zero.mp (e.property.1 0)
    by_cases ha : (e.val 0).2 = false
    · simp only [dite_eq_left ha, Sum.elim_inl]
      funext i
      cases i using Fin.cases with
      | zero => exact Prod.ext hzero.symm ha.symm
      | succ i =>
        have hp := e.property.2.1 0 i.succ (Fin.succ_pos i) ha
        change ((e.val i.succ).1 - 1 + 1, (e.val i.succ).2) = e.val i.succ
        apply Prod.ext
        · dsimp; omega
        · rfl
    · have hb : (e.val 0).2 = true := by cases hb : (e.val 0).2 <;> simp_all
      simp only [dite_eq_right ha, Sum.elim_inr]
      funext i
      cases i using Fin.cases with
      | zero => exact Prod.ext hzero.symm hb.symm
      | succ i => rfl
  right_inv e := by
    cases e <;> congr 1

private theorem word_recurrence (n : ℕ) :
    signedInvAvoidCount (laterPatterns true) (n + 1) =
      signedInvAvoidCount (laterPatterns true) n + tailCount 1 n := by
  rw [word_count, word_count, Nat.card_congr (wordSplitEquiv n), Nat.card_sum,
    tail_card n 1 ∅ 0 1 (by simp) (by omega) (by simp)]
  simp


private def geom (b : ℕ) : ℚ⟦X⟧ := mk fun n => (b : ℚ) ^ n

private theorem geom_identity (b : ℕ) : (1 - (b : ℚ⟦X⟧) * X) * geom b = 1 := by
  have he : (1 - (b : ℚ⟦X⟧) * X) * geom b = geom b - (b : ℚ⟦X⟧) * (X * geom b) := by
    ring_nf
  rw [he]
  ext n
  cases n with
  | zero => simp [geom]
  | succ n => simp [geom, _root_.pow_succ']

private theorem geom_inverse (b : ℕ) : geom b = (1 - (b : ℚ⟦X⟧) * X)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
  simpa only [mul_comm] using geom_identity b

private def tailGF (b : ℕ) : ℚ⟦X⟧ := mk fun n => (tailCount b n : ℚ)

private theorem tailGF_recurrence (b : ℕ) :
    tailGF b = geom (b + 1) + X * (geom b * tailGF (b + 1)) := by
  have hg : (1 - (b : ℚ⟦X⟧) * X) * geom (b + 1) = 1 + X * geom (b + 1) := by
    calc
      _ = (1 - ((b + 1 : ℕ) : ℚ⟦X⟧) * X) * geom (b + 1) + X * geom (b + 1) := by
        push_cast
        ring_nf
      _ = _ := by rw [geom_identity]
  have hr : (1 - (b : ℚ⟦X⟧) * X) * tailGF b =
      1 + X * tailGF (b + 1) + X * geom (b + 1) := by
    have he : (1 - (b : ℚ⟦X⟧) * X) * tailGF b =
        tailGF b - (b : ℚ⟦X⟧) * (X * tailGF b) := by ring_nf
    rw [he]
    ext n
    cases n with
    | zero => simp [tailGF, tailCount]
    | succ n => simp [tailGF, tailCount, geom]; ring_nf
  calc
    tailGF b = geom b * ((1 - (b : ℚ⟦X⟧) * X) * tailGF b) := by
      rw [← mul_assoc, mul_comm (geom b), geom_identity, one_mul]
    _ = geom b * ((1 - (b : ℚ⟦X⟧) * X) * geom (b + 1) + X * tailGF (b + 1)) := by
      rw [hr, hg]; ring_nf
    _ = geom (b + 1) + X * (geom b * tailGF (b + 1)) := by
      rw [mul_add, ← mul_assoc (geom b)];
      rw [mul_comm (geom b) (1 - (b : ℚ⟦X⟧) * X), geom_identity, one_mul]
      ring_nf

private noncomputable def approx (b : ℕ) : ℕ → ℚ⟦X⟧
  | 0 => geom (b + 1)
  | n + 1 => geom (b + 1) + X * (geom b * approx (b + 1) n)

private theorem approx_coeff (n k b : ℕ) (hk : k ≤ n) :
    coeff k (tailGF b) = coeff k (approx b n) := by
  induction n generalizing k b with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simp [tailGF, tailCount, approx, geom]
  | succ n ih =>
    rw [tailGF_recurrence, approx]
    cases k with
    | zero => simp
    | succ k =>
      simp only [map_add, coeff_succ_X_mul]
      congr 1
      rw [coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hs := Finset.mem_antidiagonal.mp hij
      rw [ih ij.2 (b + 1) (by omega)]

private theorem approx_sum (n b : ℕ) : approx b n =
    ∑ j ∈ Finset.range (n + 1), X ^ j *
      (∏ i ∈ Finset.range j, geom (b + i)) * geom (b + j + 1) := by
  induction n generalizing b with
  | zero => simp [approx]
  | succ n ih =>
    rw [approx, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, one_mul,
      Nat.add_zero]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply (congrArg (fun f => geom (b + 1) + f) ?_).trans (add_comm _ _)
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_range_succ']
    have hp : (∏ i ∈ Finset.range j, geom (b + (i + 1))) =
        ∏ i ∈ Finset.range j, geom (b + 1 + i) := by
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      omega
    rw [hp, _root_.pow_succ]
    have he : b + (j + 1) + 1 = b + 1 + j + 1 := by omega
    rw [he]
    ring_nf

private theorem wordGF_identity : signedInvAvoidGF (laterPatterns true) =
    geom 1 + geom 1 * (X * tailGF 1) := by
  let F := signedInvAvoidGF (laterPatterns true)
  have hr : (1 - X) * F = 1 + X * tailGF 1 := by
    have he : (1 - X) * F = F - X * F := by ring_nf
    rw [he]
    ext n
    cases n with
    | zero => simp only [map_sub, map_add, coeff_zero_X_mul, sub_zero, add_zero,
        F, coeff_signedInvAvoidGF, signedInvAvoidCount_zero, coeff_one, ite_true, Nat.cast_one]
    | succ n =>
      simp only [map_sub, map_add, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero,
        ite_false, zero_add, F, coeff_signedInvAvoidGF, tailGF, coeff_mk]
      rw [word_recurrence]
      push_cast
      ring_nf
  change F = _
  calc
    F = geom 1 * ((1 - X) * F) := by
      rw [← mul_assoc, mul_comm (geom 1)]
      simpa using congrArg (fun f : ℚ⟦X⟧ => f * F) (geom_identity 1).symm
    _ = geom 1 + geom 1 * (X * tailGF 1) := by rw [hr]; ring_nf

private noncomputable def term (j : ℕ) : ℚ⟦X⟧ :=
  X ^ j * (1 - (j : ℚ⟦X⟧) * X) * ∏ i ∈ Finset.Icc 1 (j + 1), geom i

private theorem term_succ (j : ℕ) : term (j + 1) =
    X ^ (j + 1) * (∏ i ∈ Finset.range j, geom (1 + i)) * geom (j + 2) := by
  have hp : (∏ i ∈ Finset.Icc 1 (j + 1 + 1), geom i) =
      (∏ i ∈ Finset.range j, geom (1 + i)) * geom (j + 1) * geom (j + 2) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    have he : j + 1 + 1 + 1 - 1 = j + 1 + 1 := by omega
    rw [he, Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [Nat.add_comm 1 j, Nat.add_comm 1 (j + 1)]
  rw [term, hp]
  calc
    _ = (X ^ (j + 1) * (∏ i ∈ Finset.range j, geom (1 + i))) *
        ((1 - ((j + 1 : ℕ) : ℚ⟦X⟧) * X) * geom (j + 1)) * geom (j + 2) := by ring_nf
    _ = _ := by rw [geom_identity, mul_one]

private theorem wordGF_coeff (n : ℕ) :
    coeff n (signedInvAvoidGF (laterPatterns true)) =
      coeff n (geom 1 + geom 1 * ∑ j ∈ Finset.Icc 1 n, term j) := by
  have happrox : coeff n (geom 1 * (X * tailGF 1)) =
      coeff n (geom 1 * (X * approx 1 n)) := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    congr 1
    cases hj : ij.2 with
    | zero => simp
    | succ k =>
      simp only [coeff_succ_X_mul]
      exact approx_coeff n k 1 (by omega)
  rw [wordGF_identity, map_add, happrox, ← map_add]
  have hs : X * approx 1 n = ∑ j ∈ Finset.range (n + 1), term (j + 1) := by
    rw [approx_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [term_succ]
    ring_nf
  rw [hs, Finset.sum_range_succ, mul_add, map_add, map_add]
  have hz : coeff n (geom 1 * term (n + 1)) = 0 := by
    rw [term_succ]
    have he : geom 1 * (X ^ (n + 1) * (∏ i ∈ Finset.range n, geom (1 + i)) *
        geom (n + 2)) =
        (geom 1 * (∏ i ∈ Finset.range n, geom (1 + i)) * geom (n + 2)) * X ^ (n + 1) := by
      ring_nf
    rw [he]
    rw [coeff_mul_X_pow']; simp
  rw [hz, add_zero]
  have hi : (∑ j ∈ Finset.range n, term (j + 1)) = ∑ j ∈ Finset.Icc 1 n, term j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have he : n + 1 - 1 = n := by omega
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm]
  rw [hi, map_add]

/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, \bar00, 00\}$.** For a set $B$
of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B_1 = \{\bar1\bar0, \bar0\bar1, \bar00, 00\}$, $B_2 = \{\bar1\bar0, \bar0\bar1, 0\bar0, 00\}$ and
$B_3 = \{\bar10, \bar0\bar1, 0\bar0, 00\}$. Then
$|\bar I_n(B_1)| = |\bar I_n(B_2)| = |\bar I_n(B_3)|$ for every $n \ge 0$, and for every $n \ge 0$
the coefficient of $x^n$ in $F_{B_1}(x)$ equals the coefficient of $x^n$ in
$$
\frac{1}{1 - x} + \frac{1}{1 - x} \sum_{j=1}^{n} \frac{x^j (1 - jx)}{\prod_{i=1}^{j+1} (1 - ix)}.
$$

The terms with $j > n$ are divisible by $x^{n+1}$, so this says
$F_{B_1}(x) = \frac{1}{1 - x}\Bigl(1 + \sum_{j \ge 1} x^j (1 - jx) /
\prod_{i=1}^{j+1} (1 - ix)\Bigr)$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C46) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_00 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    ∀ n, coeff n (signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.eq, false, false⟩}) =
      coeff n ((1 - X)⁻¹ + (1 - X)⁻¹ * ∑ j ∈ Finset.Icc 1 n, X ^ j * (1 - (j : ℚ⟦X⟧) * X) * ∏ i ∈
            Finset.Icc 1 (j + 1), (1 - (i : ℚ⟦X⟧) * X)⁻¹)
     := by
  refine ⟨funext first_equality, funext second_equality, ?_⟩
  intro n
  rw [coeff_signedInvAvoidGF]
  change (signedInvAvoidCount (patterns false) n : ℚ) = _
  rw [first_equality]
  simpa only [coeff_signedInvAvoidGF, term, geom_inverse, Nat.cast_one, one_mul,
    patterns, laterPatterns, Bool.not_true] using
    wordGF_coeff n

end

end MetaMathlibExt

