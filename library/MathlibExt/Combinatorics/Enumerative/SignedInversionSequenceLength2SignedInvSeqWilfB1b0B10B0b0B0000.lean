/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredPrefix
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredSuffix
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC3
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC38
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC45
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FactorialSuccessor
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FirstBarCount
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Wilf-equivalence for Class 141 of the signed inversion sequences

This module proves `signedInvSeq_wilf_b1b0_b10_b0b0_b00_00`.
-/

namespace MetaMathlibExt

open Nat PowerSeries

@[expose] public section

section Helpers

private abbrev Entry := ℕ × Bool

private abbrev leftPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
    ⟨.eq, true, false⟩, ⟨.eq, false, false⟩}

private abbrev rightPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
    ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}

private def Compatible (strict : Bool) (x y : Entry) : Prop :=
  (strict = true → x.2 = true → x.1 < y.1) ∧
    (x.2 = false → y.2 = false → x.1 ≠ y.1)

private structure Valid (strict : Bool) (plain barred : ℕ) {m : ℕ} (e : Fin m → Entry) : Prop where
  bound (i : Fin m) : (e i).1 ≤ i.val
  cap (i : Fin m) : (e i).1 < if (e i).2 then barred else plain
  pair (i j : Fin m) : i < j → Compatible strict (e i) (e j)

private abbrev Words (strict : Bool) (plain barred m : ℕ) :=
  {e : Fin m → Entry // Valid strict plain barred e}

private instance (s : Bool) (p b m : ℕ) : Finite (Words s p b m) :=
  Finite.of_injective
    (fun (e : Words s p b m) (i : Fin m) => ((⟨(e.val i).1,
        Nat.lt_succ_of_le (e.property.bound i)⟩ : Fin (i.val + 1)), (e.val i).2))
    (fun _ _ h => Subtype.ext (funext fun i => Prod.ext
      (congrArg (fun a => (a i).1.val) h) (congrArg (fun a => (a i).2) h)))

private theorem avoids_pairs {m : ℕ} (e : Fin m → Entry) (B : Finset SignedPattern2) :
    (∀ p ∈ B, ¬ SignedInvSeqContains e p) ↔
      ∀ i j, i < j → (⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ : SignedPattern2) ∉ B := by
  constructor
  · intro h i j hij hm
    exact h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h ⟨ord, s, t⟩ hm ⟨i, j, hij, ho, hs, ht⟩
    exact h i j hij (by simpa only [ho, hs, ht] using hm)

private theorem left_pair (x y : Entry) :
    (⟨compare x.1 y.1, x.2, y.2⟩ : SignedPattern2) ∉ leftPatterns ↔
      Compatible true x y := by
  rcases x with ⟨x, s⟩
  rcases y with ⟨y, t⟩
  cases s <;> cases t <;>
    simp [leftPatterns, Compatible, SignedPattern2.mk.injEq, compare_gt_iff_gt] <;> omega

private theorem right_pair (x y : Entry) :
    (⟨compare x.1 y.1, x.2, y.2⟩ : SignedPattern2) ∉ rightPatterns ↔
      Compatible false x y ∧ (x.2 = true → x.1 ≤ y.1) ∧ (y.2 = true → y.1 ≤ x.1) := by
  rcases x with ⟨x, s⟩
  rcases y with ⟨y, t⟩
  cases s <;> cases t <;>
    simp [rightPatterns, Compatible, SignedPattern2.mk.injEq, compare_gt_iff_gt,
      compare_lt_iff_lt]; omega

-- The parameter k counts columns beyond the n columns with position bounds
-- below the plain magnitude cap.
private noncomputable def leftCard (n k : ℕ) : ℕ :=
  Nat.card (Words true n n (k + n))

private noncomputable def rightCard (n k : ℕ) : ℕ :=
  Nat.card (Words false n 1 (k + n))

private theorem left_count (n : ℕ) : signedInvAvoidCount leftPatterns n = leftCard n 0 := by
  simp only [signedInvAvoidCount, leftCard, zero_add]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro e
  rw [avoids_pairs]
  simp_rw [left_pair]
  exact ⟨fun ⟨h, hp⟩ => ⟨h, fun i => by simpa using (h i).trans_lt i.isLt, hp⟩,
    fun h => ⟨h.bound, h.pair⟩⟩

private theorem right_count (n : ℕ) : signedInvAvoidCount rightPatterns n = rightCard n 0 := by
  simp only [signedInvAvoidCount, rightCard, zero_add]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro e
  rw [avoids_pairs]
  simp_rw [right_pair]
  constructor
  · rintro ⟨hb, hp⟩
    refine ⟨hb, ?_, fun i j h => (hp i j h).1⟩
    intro i
    cases hs : (e i).2
    · simpa [hs] using (hb i).trans_lt i.isLt
    · simp only [↓reduceIte]
      have h0 : (e ⟨0, Nat.zero_lt_of_lt i.isLt⟩).1 = 0 := Nat.eq_zero_of_le_zero (hb _)
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · have := hb i
        omega
      · have hh := (hp ⟨0, Nat.zero_lt_of_lt i.isLt⟩ i hi).2.2 hs
        omega
  · intro h
    refine ⟨h.bound, fun i j hij => ⟨h.pair i j hij, ?_, ?_⟩⟩
    · intro hi
      have hh := h.cap i
      simp [hi] at hh
      omega
    · intro hj
      have hh := h.cap j
      simp [hj] at hh
      omega

private abbrev Allowed (p b : ℕ) (a : Entry) := a.1 < if a.2 then b else p

-- Insert or delete the unique occurrence of a new letter. Deleting a position
-- at or above its magnitude preserves the inversion bounds on the smaller letters.
private noncomputable def splitLetter {s : Bool} {p b p' b' m : ℕ} (a : Entry)
    (E : Fin (m + 1) → Prop)
    (hcap : ∀ x, Allowed p' b' x ↔ Allowed p b x ∨ x = a)
    (hsmall : ∀ x, Allowed p b x → x.1 ≤ a.1)
    (hnot : ¬ Allowed p b a)
    (hself : ¬ Compatible s a a)
    (helig : ∀ w : Words s p' b' (m + 1), ∀ q, w.val q = a → E q)
    (hbound : ∀ q, E q → a.1 ≤ q.val)
    (hleft : ∀ x, Allowed p b x → Compatible s x a)
    (hright : ∀ q j, E q → q < j → ∀ x, Allowed p b x → Compatible s a x) :
    Words s p b (m + 1) ⊕ ({q // E q} × Words s p b m) ≃
      Words s p' b' (m + 1) := by
  classical
  let keep (w : Words s p b (m + 1)) : Words s p' b' (m + 1) :=
    ⟨w.val, w.property.bound, fun i => (hcap _).2 (Or.inl (w.property.cap i)), w.property.pair⟩
  let insert (q : {q // E q}) (w : Words s p b m) : Words s p' b' (m + 1) := by
    refine ⟨q.val.insertNth a w.val, ?_, ?_, ?_⟩
    · intro i
      refine q.val.succAboveCases ?_ (fun j => ?_) i
      · simpa only [Fin.insertNth_apply_same] using hbound q.val q.property
      · simp only [Fin.insertNth_apply_succAbove]
        by_cases hj : j.castSucc < q.val
        · simpa only [Fin.succAbove_of_castSucc_lt q.val j hj, Fin.val_castSucc] using
            w.property.bound j
        · rw [Fin.succAbove_of_le_castSucc q.val j (le_of_not_gt hj), Fin.val_succ]
          exact (w.property.bound j).trans (Nat.le_succ _)
    · intro i
      refine q.val.succAboveCases ?_ (fun j => ?_) i
      · simp only [Fin.insertNth_apply_same]
        exact (hcap _).2 (Or.inr rfl)
      · simp only [Fin.insertNth_apply_succAbove]
        exact (hcap _).2 (Or.inl (w.property.cap j))
    · intro i j
      refine q.val.succAboveCases ?_ (fun u => ?_) i
      · refine q.val.succAboveCases (fun h => (lt_irrefl _ h).elim) (fun v h => ?_) j
        simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
          hright _ _ q.property h _ (w.property.cap v)
      · refine q.val.succAboveCases (fun _ => ?_) (fun v h => ?_) j
        · simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
            hleft _ (w.property.cap u)
        · simpa only [Fin.insertNth_apply_succAbove] using
            w.property.pair u v (Fin.succAbove_lt_succAbove_iff.mp h)
  have insert_same (q : {q // E q}) (w : Words s p b m) :
      (insert q w).val q.val = a := by
    simp [insert]
  have insert_other (q : {q // E q}) (w : Words s p b m) (i : Fin m) :
      (insert q w).val (q.val.succAbove i) = w.val i := by
    simp [insert]
  have unique (w : Words s p' b' (m + 1)) (i j) (hi : w.val i = a) (hj : w.val j = a) :
      i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hself (by simpa only [hi, hj] using w.property.pair i j h)).elim
    · exact h
    · exact (hself (by simpa only [hi, hj] using w.property.pair j i h)).elim
  apply Equiv.ofBijective (Sum.elim keep (fun x => insert x.1 x.2))
  constructor
  · intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        change keep u = keep v at h
        exact congrArg Sum.inl (Subtype.ext (congrArg (fun w : Words s p' b' (m + 1) =>
          w.val) h))
      | inr v =>
        have he : u.val v.1.val = a :=
          (congrArg (fun w : Words s p' b' (m + 1) => w.val v.1.val) h).trans
            (insert_same v.1 v.2)
        exact (hnot (he ▸ u.property.cap v.1.val)).elim
    | inr u =>
      cases y with
      | inl v =>
        have he : v.val u.1.val = a :=
          (congrArg (fun w : Words s p' b' (m + 1) => w.val u.1.val) h.symm).trans
            (insert_same u.1 u.2)
        exact (hnot (he ▸ v.property.cap u.1.val)).elim
      | inr v =>
        obtain ⟨q, u⟩ := u
        obtain ⟨r, v⟩ := v
        have hh : q = r := Subtype.ext (unique (insert q u) q.val r.val
          (insert_same q u) (by
            change insert q u = insert r v at h
            rw [h]
            exact insert_same r v))
        subst r
        congr 2
        apply Subtype.ext
        funext i
        exact (insert_other q u i).symm.trans
          ((congrArg (fun w : Words s p' b' (m + 1) => w.val (q.val.succAbove i)) h).trans
            (insert_other q v i))
  · intro w
    by_cases h : ∃ q, w.val q = a
    · obtain ⟨q, hq⟩ := h
      have hE := helig w q hq
      have hc (j : Fin m) : Allowed p b (w.val (q.succAbove j)) :=
        ((hcap _).1 (w.property.cap _)).resolve_right
          (fun hj => Fin.succAbove_ne q j (unique w _ _ hj hq))
      let tail : Words s p b m := ⟨fun j => w.val (q.succAbove j), fun j => by
        by_cases hj : j.castSucc < q
        · simpa only [Fin.succAbove_of_castSucc_lt q j hj, Fin.val_castSucc] using
            w.property.bound (q.succAbove j)
        · exact (hsmall _ (hc j)).trans ((hbound q hE).trans (le_of_not_gt hj)),
        hc, fun i j hij => w.property.pair _ _ ((Fin.strictMono_succAbove q) hij)⟩
      refine ⟨Sum.inr (⟨q, hE⟩, tail), Subtype.ext (funext fun i => ?_)⟩
      refine q.succAboveCases ?_ (fun j => ?_) i
      · exact (insert_same ⟨q, hE⟩ tail).trans hq.symm
      · exact insert_other ⟨q, hE⟩ tail j
    · exact ⟨Sum.inl ⟨w.val, w.property.bound, fun i =>
        ((hcap _).1 (w.property.cap i)).resolve_right (fun hi => h ⟨i, hi⟩), w.property.pair⟩,
        Subtype.ext rfl⟩

private def eligiblePlain (n m : ℕ) : {q : Fin (m + n + 1) // n ≤ q.val} ≃ Fin (m + 1) where
  toFun q := ⟨q.val.val - n, by have := q.val.isLt; omega⟩
  invFun i := ⟨⟨i.val + n, by have := i.isLt; omega⟩, by exact Nat.le_add_left n i.val⟩
  left_inv q := Subtype.ext (Fin.ext (by have := q.property; dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private theorem split_plain (s : Bool) (b n k : ℕ) (hb : b ≤ n + 1)
    (hs : s = true → b ≤ n) :
    Nat.card (Words s (n + 1) b (k + n + 1)) =
      Nat.card (Words s n b (k + n + 1)) + (k + 1) * Nat.card (Words s n b (k + n)) := by
  let e := splitLetter (s := s) (p := n) (b := b) (p' := n + 1) (b' := b)
    (n, false) (fun q : Fin (k + n + 1) => n ≤ q.val)
    (fun ⟨v, t⟩ => by cases t <;> simp [Allowed]; omega)
    (fun ⟨v, t⟩ h => by cases t <;> simp [Allowed] at h <;> omega)
    (by simp [Allowed]) (by simp [Compatible])
    (fun w q h => by simpa only [h] using w.property.bound q)
    (fun _ h => h)
    (fun ⟨v, t⟩ h => by
      cases t
      · simp [Allowed] at h
        simp [Compatible, Nat.ne_of_lt h]
      · simp [Allowed] at h
        exact ⟨fun ht _ => h.trans_le (hs ht), by simp⟩)
    (fun _ _ _ _ ⟨v, t⟩ h => by
      cases t
      · simp [Allowed] at h
        simp [Compatible, ne_of_gt h]
      · simp [Compatible])
  rw [Nat.card_congr e.symm, Nat.card_sum, Nat.card_prod,
    Nat.card_congr (eligiblePlain n k), Nat.card_fin]

-- A barred occurrence of the largest magnitude has to be in the last column.
private theorem split_bar (n k : ℕ) : Nat.card (Words true (n + 1) (n + 1) (k + n + 1)) =
    Nat.card (Words true (n + 1) n (k + n + 1)) + Nat.card (Words true (n + 1) n (k + n)) := by
  let e := splitLetter (s := true) (p := n + 1) (b := n) (p' := n + 1) (b' := n + 1)
    (n, true) (fun q : Fin (k + n + 1) => q = Fin.last (k + n))
    (fun ⟨v, t⟩ => by cases t <;> simp [Allowed]; omega)
    (fun ⟨v, t⟩ h => by cases t <;> simp [Allowed] at h <;> omega)
    (by simp [Allowed]) (by simp [Compatible])
    (fun w q h => by
      apply le_antisymm (Fin.le_last _)
      apply le_of_not_gt
      intro hq
      have hc := w.property.cap (Fin.last (k + n))
      have hl := (w.property.pair q _ hq).1 rfl (by rw [h])
      rw [h] at hl
      cases ht : (w.val (Fin.last (k + n))).2 <;> simp [ht] at hc <;> omega)
    (fun q h => by rw [h]; simp)
    (fun ⟨v, t⟩ h => by cases t <;> simp_all [Allowed, Compatible])
    (fun q j h hj => ((not_lt_of_ge (Fin.le_last j)) (h ▸ hj)).elim)
  have h : Nat.card {q : Fin (k + n + 1) // q = Fin.last (k + n)} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩,
      ⟨⟨Fin.last _, rfl⟩⟩⟩
  rw [Nat.card_congr e.symm, Nat.card_sum, Nat.card_prod, h, one_mul]

private theorem left_step (n k : ℕ) :
    leftCard (n + 1) k = leftCard n (k + 1) + (k + 2) * leftCard n k +
      k * leftCard n (k - 1) := by
  have h₁ := split_plain true n n k (by omega) (fun _ => le_rfl)
  have h₂ : Nat.card (Words true (n + 1) n (k + n)) =
      leftCard n k + k * leftCard n (k - 1) := by
    cases k with
    | zero =>
      simp only [zero_mul, add_zero, leftCard]
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro e
      exact ⟨fun h => ⟨h.bound, fun i => by
        simpa only [ite_self, zero_add] using (h.bound i).trans_lt i.isLt, h.pair⟩,
        fun h => ⟨h.bound, fun i => by
          have hc := h.cap i
          cases hs : (e i).2 <;> simp [hs] at hc ⊢ <;> omega, h.pair⟩⟩
    | succ k =>
      have h := split_plain true n n k (by omega) (fun _ => le_rfl)
      simpa only [leftCard, Nat.succ_sub_one, Nat.succ_add] using h
  unfold leftCard at h₂ ⊢
  rw [← Nat.add_assoc k n 1, Nat.add_right_comm k 1 n, split_bar, h₁, h₂]
  ring

private theorem right_step (n k : ℕ) :
    rightCard (n + 1) k = rightCard n (k + 1) + (k + 1) * rightCard n k := by
  unfold rightCard
  rw [← Nat.add_assoc k n 1, Nat.add_right_comm k 1 n]
  exact split_plain false 1 n k (by omega) (by simp)

private theorem left_zero : leftCard 0 0 = 1 := by
  rw [leftCard, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun e f => Subtype.ext (funext fun i => i.elim0)⟩,
    ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩

private theorem left_zero_succ (k : ℕ) : leftCard 0 (k + 1) = 0 := by
  let : IsEmpty (Words true 0 0 (k + 1)) := ⟨fun w => by simpa using w.property.cap 0⟩
  exact Nat.card_of_isEmpty

private theorem right_zero (k : ℕ) : rightCard 0 k = 1 := by
  rw [rightCard, Nat.card_eq_one_iff_unique]
  constructor
  · refine ⟨fun e f => Subtype.ext (funext fun i => ?_)⟩
    have letter (w : Words false 0 1 (k + 0)) : w.val i = (0, true) := by
      have hc := w.property.cap i
      cases hs : (w.val i).2
      · simp [hs] at hc
      · simp only [hs, ↓reduceIte] at hc
        exact Prod.ext (by simpa using hc) hs
    exact (letter e).trans (letter f).symm
  · exact ⟨⟨fun _ => (0, true), fun _ => Nat.zero_le _, fun _ => by decide,
      fun _ _ _ => by simp [Compatible]⟩⟩

-- The k-fold binomial transform, starting at the j-th entry of a row.
private def binomial (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => f j
  | k + 1, j => binomial f k j + binomial f k (j + 1)

private theorem binomial_zero_succ (k j : ℕ) : binomial (leftCard 0) k (j + 1) = 0 := by
  induction k generalizing j with
  | zero => exact left_zero_succ j
  | succ k ih => simp only [binomial, ih, add_zero]

private theorem binomial_zero (k : ℕ) : binomial (leftCard 0) k 0 = 1 := by
  induction k with
  | zero => exact left_zero
  | succ k ih => simp only [binomial, ih, binomial_zero_succ k 0, add_zero]

private theorem binomial_step (n k j : ℕ) :
    binomial (leftCard (n + 1)) k j =
      binomial (leftCard n) k (j + 1) +
        (k + j + 2) * binomial (leftCard n) k j +
        j * binomial (leftCard n) k (j - 1) := by
  induction k generalizing j with
  | zero => simpa only [binomial, zero_add] using left_step n j
  | succ k ih =>
    simp only [binomial, ih]
    cases j with
    | zero => simp only [zero_add, zero_mul, add_zero]; ring
    | succ j => simp only [Nat.succ_sub_one]; ring

private theorem card_transform (n k : ℕ) : rightCard n k = binomial (leftCard n) k 0 := by
  induction n generalizing k with
  | zero => rw [right_zero, binomial_zero]
  | succ n ih =>
    rw [right_step, ih, ih, binomial_step]
    simp only [binomial, zero_add, add_zero, zero_mul]
    ring

end Helpers

/-- **Mansour–Safadi Class 141 Wilf-equivalence.** Length-2 signed patterns are written as in
the paper, a bar marking a barred letter, and $B \sim C$ means that for every $n \ge 0$ the
number $|\bar I_n(B)|$ of signed inversion sequences of length $n$ avoiding every pattern of $B$
equals $|\bar I_n(C)|$. Then
$\{\bar1\bar0, \bar10, \bar0\bar0, \bar00, 00\} \sim
\{\bar1\bar0, \bar10, \bar0\bar1, 0\bar1, 00\}$.

The paper leaves this equivalence (Class 141 of its Table 6) open; it is what remains to be shown
for the number of Wilf classes of five-pattern sets to be exactly $239$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 1, closing remark
(`integers-2026-A74-thm-1`). -/
public theorem signedInvSeq_wilf_b1b0_b10_b0b0_b00_00 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
          ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}
    := by
  funext n
  rw [left_count, right_count]
  exact (card_transform n 0).symm

end

end MetaMathlibExt
