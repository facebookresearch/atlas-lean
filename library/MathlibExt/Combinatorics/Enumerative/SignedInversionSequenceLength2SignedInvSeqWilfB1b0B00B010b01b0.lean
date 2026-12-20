/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2

/-!
# A Wilf-equivalence for five length-2 signed patterns

This module proves Theorem 15 by a bijection that preserves the prefix before the first
barred entry. In the suffix, a repeated barred value is replaced by an unbarred copy of the
first barred value; the inverse restores the latest barred value. Recursive encodings track
both values and preserve the inversion bounds and all five avoidance conditions.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 15.
-/

namespace MetaMathlibExt

@[expose] public section

private def lower (b : Bool) (k a : ℕ) : Prop := if b then k < a else k ≤ a

private def upper (b : Bool) (m a : ℕ) : Prop := if b then a ≤ m else a < m

private def rel (b : Bool) (x y : ℕ × Bool) : Prop :=
  if x.2 then
    if y.2 then lower b x.1 y.1 else upper b x.1 y.1
  else if y.2 then x.1 < y.1 else True

private def bounded {n : ℕ} (t : ℕ) (e : Fin n → ℕ × Bool) : Prop :=
  ∀ i, (e i).1 ≤ t + i.val

private def ordered {n : ℕ} (b : Bool) (e : Fin n → ℕ × Bool) : Prop :=
  ∀ i j, i < j → rel b (e i) (e j)

private def boundary {n : ℕ} (b : Bool) (m k : ℕ) (e : Fin n → ℕ × Bool) : Prop :=
  ∀ i, if (e i).2 then lower b k (e i).1 else upper b m (e i).1

private def tailGood (b : Bool) :
    (n : ℕ) → ℕ → ℕ → ℕ → (Fin n → ℕ × Bool) → Prop
  | 0, _, _, _, _ => True
  | n + 1, t, m, k, e => (e 0).1 ≤ t ∧
      if (e 0).2 then
        lower b k (e 0).1 ∧ tailGood b n (t + 1) m (e 0).1 (Fin.tail e)
      else upper b m (e 0).1 ∧ tailGood b n (t + 1) m k (Fin.tail e)

private def wordGood (b : Bool) :
    (n : ℕ) → ℕ → ℕ → (Fin n → ℕ × Bool) → Prop
  | 0, _, _, _ => True
  | n + 1, t, q, e => (e 0).1 ≤ t ∧
      if (e 0).2 then
        q ≤ (e 0).1 ∧ tailGood b n (t + 1) (e 0).1 (e 0).1 (Fin.tail e)
      else wordGood b n (t + 1) (max q ((e 0).1 + 1)) (Fin.tail e)

private theorem bounded_cons {n : ℕ} (t : ℕ) (x : ℕ × Bool)
    (e : Fin n → ℕ × Bool) :
    bounded t (Fin.cons x e) ↔ x.1 ≤ t ∧ bounded (t + 1) e := by
  simp [bounded, Fin.forall_fin_succ, Nat.add_comm, Nat.add_left_comm]

private theorem ordered_cons {n : ℕ} (b : Bool) (x : ℕ × Bool)
    (e : Fin n → ℕ × Bool) :
    ordered b (Fin.cons x e) ↔ (∀ i, rel b x (e i)) ∧ ordered b e := by
  simp [ordered, Fin.forall_fin_succ]

private theorem boundary_cons {n : ℕ} (b : Bool) (m k : ℕ) (x : ℕ × Bool)
    (e : Fin n → ℕ × Bool) :
    boundary b m k (Fin.cons x e) ↔
      (if x.2 then lower b k x.1 else upper b m x.1) ∧ boundary b m k e := by
  simp [boundary, Fin.forall_fin_succ]

private theorem tailGood_iff {n : ℕ} (b : Bool) (t m k : ℕ)
    (hmk : m ≤ k) (e : Fin n → ℕ × Bool) :
    tailGood b n t m k e ↔ bounded t e ∧ ordered b e ∧ boundary b m k e := by
  induction n generalizing t k with
  | zero => simp [tailGood, bounded, ordered, boundary]
  | succ n ih =>
    rw [← Fin.cons_self_tail e, bounded_cons, ordered_cons, boundary_cons]
    rcases e 0 with ⟨a, s⟩
    cases s
    · simp only [tailGood, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte,
        Fin.tail_cons, ih t.succ k hmk]
      constructor
      · rintro ⟨ha, hu, hb, ho, hd⟩
        refine ⟨⟨ha, hb⟩, ⟨?_, ho⟩, hu, hd⟩
        intro i
        have hi := hd i
        cases hiS : (Fin.tail e i).2 <;>
          cases b <;> simp_all [rel, boundary, lower, upper]
        all_goals omega
      · rintro ⟨⟨ha, hb⟩, ⟨_, ho⟩, hu, hd⟩
        exact ⟨ha, hu, hb, ho, hd⟩
    · simp only [tailGood, Fin.cons_zero, ↓reduceIte, Fin.tail_cons]
      constructor
      · rintro ⟨ha, hl, ht⟩
        have hka : k ≤ a := by
          cases b <;> simp_all [lower]
          omega
        rcases (ih (t + 1) a (hmk.trans hka) (Fin.tail e)).mp ht with ⟨hb, ho, hd⟩
        refine ⟨⟨ha, hb⟩, ⟨?_, ho⟩, hl, ?_⟩
        · intro i
          have hi := hd i
          cases hiS : (Fin.tail e i).2 <;>
            cases b <;> simp_all [rel, boundary, lower, upper]
          all_goals omega
        · intro i
          have hi := hd i
          cases hiS : (Fin.tail e i).2 <;>
            cases b <;> simp_all [boundary, lower, upper] <;> omega
      · rintro ⟨⟨ha, hb⟩, ⟨hr, ho⟩, hl, hd⟩
        have hka : k ≤ a := by
          cases b <;> simp_all [lower]
          omega
        refine ⟨ha, hl, (ih (t + 1) a (hmk.trans hka) (Fin.tail e)).mpr ⟨hb, ho, ?_⟩⟩
        intro i
        have hi := hd i
        have hiR := hr i
        cases hiS : (Fin.tail e i).2 <;>
          cases b <;> simp_all [rel, boundary, lower, upper]

private theorem wordGood_iff {n : ℕ} (b : Bool) (t q : ℕ)
    (e : Fin n → ℕ × Bool) :
    wordGood b n t q e ↔ bounded t e ∧ ordered b e ∧
      (∀ i, (e i).2 = true → q ≤ (e i).1) := by
  induction n generalizing t q with
  | zero => simp [wordGood, bounded, ordered]
  | succ n ih =>
    rw [← Fin.cons_self_tail e, bounded_cons, ordered_cons]
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    rcases e 0 with ⟨a, s⟩
    cases s
    · simp only [wordGood, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte,
        Fin.tail_cons, ih, false_implies, true_and]
      constructor
      · rintro ⟨ha, hb, ho, hq⟩
        refine ⟨⟨ha, hb⟩, ⟨?_, ho⟩, ?_⟩
        · intro i
          have hi := hq i
          cases hs : (Fin.tail e i).2 <;> simp_all [rel]
        · intro i hs
          exact (le_max_left _ _).trans (hq i hs)
      · rintro ⟨⟨ha, hb⟩, ⟨hr, ho⟩, hq⟩
        refine ⟨ha, hb, ho, ?_⟩
        intro i hs
        have hi := hr i
        simp only [rel, Bool.false_eq_true, ↓reduceIte, hs] at hi
        exact max_le (hq i hs) (by omega)
    · simp only [wordGood, Fin.cons_zero, ↓reduceIte, Fin.tail_cons,
        tailGood_iff b (t + 1) a a le_rfl, true_implies]
      constructor
      · rintro ⟨ha, hqa, hb, ho, hd⟩
        refine ⟨⟨ha, hb⟩, ⟨?_, ho⟩, hqa, ?_⟩
        · intro i
          have hi := hd i
          cases hs : (Fin.tail e i).2 <;> simp_all [rel]
        · intro i hs
          have hi := hd i
          cases b <;> simp_all [boundary, lower] <;> omega
      · rintro ⟨⟨ha, hb⟩, ⟨hr, ho⟩, hqa, hq⟩
        refine ⟨ha, hqa, hb, ho, ?_⟩
        intro i
        have hi := hr i
        cases hs : (Fin.tail e i).2 <;> simp_all [rel]

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩,
    ⟨.eq, false, true⟩, ⟨.gt, false, true⟩}

private theorem avoids_iff {n : ℕ} (b : Bool) (e : Fin n → ℕ × Bool) :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔ ordered b e := by
  constructor
  · intro h i j hij
    have hp (o : Ordering) (s r : Bool)
        (hm : (⟨o, s, r⟩ : SignedPattern2) ∈ patterns b)
        (hs : (e i).2 = s) (hr : (e j).2 = r) : compare (e i).1 (e j).1 ≠ o :=
      fun hc => h _ hm ⟨i, j, hij, hc, hs, hr⟩
    have hgt := hp .gt true true (by simp [patterns])
    have heq := hp .eq true b (by simp [patterns])
    have hlt := hp .lt true false (by simp [patterns])
    have heq' := hp .eq false true (by simp [patterns])
    have hgt' := hp .gt false true (by simp [patterns])
    cases hs : (e i).2 <;> cases hr : (e j).2 <;> cases b <;>
      simp_all [rel, lower, upper, compare_lt_iff_lt,
        compare_gt_iff_gt] <;> omega
  · intro h p hp
    rintro ⟨i, j, hij, hc, hs, hr⟩
    have hi := h i j hij
    simp only [patterns, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> cases b <;>
      simp_all [rel, lower, upper, compare_lt_iff_lt,
        compare_gt_iff_gt] <;> omega

private def encodeTail : (n : ℕ) → ℕ → ℕ → (Fin n → ℕ × Bool) → Fin n → ℕ × Bool
  | 0, _, _, e => e
  | n + 1, m, k, e =>
      if (e 0).2 then
        if (e 0).1 = k then Fin.cons (m, false) (encodeTail n m k (Fin.tail e))
        else Fin.cons (e 0) (encodeTail n m (e 0).1 (Fin.tail e))
      else Fin.cons (e 0) (encodeTail n m k (Fin.tail e))

private def decodeTail : (n : ℕ) → ℕ → ℕ → (Fin n → ℕ × Bool) → Fin n → ℕ × Bool
  | 0, _, _, e => e
  | n + 1, m, k, e =>
      if (e 0).2 then Fin.cons (e 0) (decodeTail n m (e 0).1 (Fin.tail e))
      else if (e 0).1 = m then Fin.cons (k, true) (decodeTail n m k (Fin.tail e))
      else Fin.cons (e 0) (decodeTail n m k (Fin.tail e))

private theorem encodeTail_good {n : ℕ} (t m k : ℕ) (hmk : m ≤ k) (hkt : k ≤ t)
    (e : Fin n → ℕ × Bool) (h : tailGood false n t m k e) :
    tailGood true n t m k (encodeTail n m k e) := by
  induction n generalizing t k with
  | zero => trivial
  | succ n ih =>
    cases hs : (e 0).2
    · simp only [tailGood, hs, Bool.false_eq_true, ↓reduceIte, upper] at h
      simpa [encodeTail, hs, tailGood, upper] using
        And.intro h.1 (And.intro (Nat.le_of_lt h.2.1)
          (ih (t + 1) k hmk (by omega) (Fin.tail e) h.2.2))
    · simp only [tailGood, hs, ↓reduceIte, lower] at h
      by_cases he : (e 0).1 = k
      · simpa [encodeTail, hs, he, tailGood, upper] using
          And.intro (hmk.trans hkt) (And.intro (le_refl m)
            (ih (t + 1) k hmk (by omega) (Fin.tail e) (by simpa [he] using h.2.2)))
      · simpa [encodeTail, hs, he, tailGood, lower] using
          And.intro h.1 (And.intro (lt_of_le_of_ne h.2.1 (Ne.symm he))
            (ih (t + 1) (e 0).1 (hmk.trans h.2.1) (by omega) (Fin.tail e) h.2.2))

private theorem decodeTail_good {n : ℕ} (t m k : ℕ) (hmk : m ≤ k) (hkt : k ≤ t)
    (e : Fin n → ℕ × Bool) (h : tailGood true n t m k e) :
    tailGood false n t m k (decodeTail n m k e) := by
  induction n generalizing t k with
  | zero => trivial
  | succ n ih =>
    cases hs : (e 0).2
    · simp only [tailGood, hs, Bool.false_eq_true, ↓reduceIte, upper] at h
      by_cases he : (e 0).1 = m
      · simpa [decodeTail, hs, he, tailGood, lower] using
          And.intro hkt (And.intro (le_refl k)
            (ih (t + 1) k hmk (by omega) (Fin.tail e) h.2.2))
      · simpa [decodeTail, hs, he, tailGood, upper] using
          And.intro h.1 (And.intro (lt_of_le_of_ne h.2.1 he)
            (ih (t + 1) k hmk (by omega) (Fin.tail e) h.2.2))
    · simp only [tailGood, hs, ↓reduceIte, lower] at h
      simpa [decodeTail, hs, tailGood, lower] using
        And.intro h.1 (And.intro (Nat.le_of_lt h.2.1)
          (ih (t + 1) (e 0).1 (hmk.trans h.2.1.le) (by omega) (Fin.tail e) h.2.2))

private theorem decode_encodeTail {n : ℕ} (t m k : ℕ) (hmk : m ≤ k) (hkt : k ≤ t)
    (e : Fin n → ℕ × Bool) (h : tailGood false n t m k e) :
    decodeTail n m k (encodeTail n m k e) = e := by
  induction n generalizing t k with
  | zero => rfl
  | succ n ih =>
    cases hs : (e 0).2
    · simp only [tailGood, hs, Bool.false_eq_true, ↓reduceIte, upper] at h
      have he : (e 0).1 ≠ m := by omega
      simp [encodeTail, decodeTail, hs, he,
        ih (t + 1) k hmk (by omega) (Fin.tail e) h.2.2]
    · simp only [tailGood, hs, ↓reduceIte, lower] at h
      by_cases he : (e 0).1 = k
      · have hx : (k, true) = e 0 := Prod.ext he.symm hs.symm
        simp [encodeTail, decodeTail, hs, he, hx,
          ih (t + 1) k hmk (by omega) (Fin.tail e) (by simpa [he] using h.2.2)]
      · simp [encodeTail, decodeTail, hs, he,
          ih (t + 1) (e 0).1 (hmk.trans h.2.1) (by omega) (Fin.tail e) h.2.2]


private theorem encode_decodeTail {n : ℕ} (t m k : ℕ) (hmk : m ≤ k) (hkt : k ≤ t)
    (e : Fin n → ℕ × Bool) (h : tailGood true n t m k e) :
    encodeTail n m k (decodeTail n m k e) = e := by
  induction n generalizing t k with
  | zero => rfl
  | succ n ih =>
    cases hs : (e 0).2
    · simp only [tailGood, hs, Bool.false_eq_true, ↓reduceIte, upper] at h
      by_cases he : (e 0).1 = m
      · have hx : (m, false) = e 0 := Prod.ext he.symm hs.symm
        simp [decodeTail, encodeTail, hs, he, hx,
          ih (t + 1) k hmk (by omega) (Fin.tail e) h.2.2]
      · simp [decodeTail, encodeTail, hs, he,
          ih (t + 1) k hmk (by omega) (Fin.tail e) h.2.2]
    · simp only [tailGood, hs, ↓reduceIte, lower] at h
      have he : (e 0).1 ≠ k := by omega
      simp [decodeTail, encodeTail, hs, he,
        ih (t + 1) (e 0).1 (hmk.trans h.2.1.le) (by omega) (Fin.tail e) h.2.2]


private def encodeWord : (n : ℕ) → (Fin n → ℕ × Bool) → Fin n → ℕ × Bool
  | 0, e => e
  | n + 1, e =>
      if (e 0).2 then Fin.cons (e 0) (encodeTail n (e 0).1 (e 0).1 (Fin.tail e))
      else Fin.cons (e 0) (encodeWord n (Fin.tail e))

private def decodeWord : (n : ℕ) → (Fin n → ℕ × Bool) → Fin n → ℕ × Bool
  | 0, e => e
  | n + 1, e =>
      if (e 0).2 then Fin.cons (e 0) (decodeTail n (e 0).1 (e 0).1 (Fin.tail e))
      else Fin.cons (e 0) (decodeWord n (Fin.tail e))

private theorem encodeWord_good {n : ℕ} (t q : ℕ) (e : Fin n → ℕ × Bool)
    (h : wordGood false n t q e) : wordGood true n t q (encodeWord n e) := by
  induction n generalizing t q with
  | zero => trivial
  | succ n ih =>
    cases hs : (e 0).2
    · simp only [wordGood, hs, Bool.false_eq_true, ↓reduceIte] at h
      simpa [encodeWord, wordGood, hs] using
        And.intro h.1 (ih (t + 1) (max q ((e 0).1 + 1)) (Fin.tail e) h.2)
    · simp only [wordGood, hs, ↓reduceIte] at h
      simpa [encodeWord, wordGood, hs] using
        And.intro h.1 (And.intro h.2.1
          (encodeTail_good (t + 1) (e 0).1 (e 0).1 le_rfl (by omega) (Fin.tail e) h.2.2))

private theorem decodeWord_good {n : ℕ} (t q : ℕ) (e : Fin n → ℕ × Bool)
    (h : wordGood true n t q e) : wordGood false n t q (decodeWord n e) := by
  induction n generalizing t q with
  | zero => trivial
  | succ n ih =>
    cases hs : (e 0).2
    · simp only [wordGood, hs, Bool.false_eq_true, ↓reduceIte] at h
      simpa [decodeWord, wordGood, hs] using
        And.intro h.1 (ih (t + 1) (max q ((e 0).1 + 1)) (Fin.tail e) h.2)
    · simp only [wordGood, hs, ↓reduceIte] at h
      simpa [decodeWord, wordGood, hs] using
        And.intro h.1 (And.intro h.2.1
          (decodeTail_good (t + 1) (e 0).1 (e 0).1 le_rfl (by omega) (Fin.tail e) h.2.2))

private theorem decode_encodeWord {n : ℕ} (t q : ℕ) (e : Fin n → ℕ × Bool)
    (h : wordGood false n t q e) : decodeWord n (encodeWord n e) = e := by
  induction n generalizing t q with
  | zero => rfl
  | succ n ih =>
    cases hs : (e 0).2
    · simp only [wordGood, hs, Bool.false_eq_true, ↓reduceIte] at h
      simp [encodeWord, decodeWord, hs,
        ih (t + 1) (max q ((e 0).1 + 1)) (Fin.tail e) h.2]
    · simp only [wordGood, hs, ↓reduceIte] at h
      simp [encodeWord, decodeWord, hs,
        decode_encodeTail (t + 1) (e 0).1 (e 0).1 le_rfl (by omega) (Fin.tail e) h.2.2]

private theorem encode_decodeWord {n : ℕ} (t q : ℕ) (e : Fin n → ℕ × Bool)
    (h : wordGood true n t q e) : encodeWord n (decodeWord n e) = e := by
  induction n generalizing t q with
  | zero => rfl
  | succ n ih =>
    cases hs : (e 0).2
    · simp only [wordGood, hs, Bool.false_eq_true, ↓reduceIte] at h
      simp [decodeWord, encodeWord, hs,
        ih (t + 1) (max q ((e 0).1 + 1)) (Fin.tail e) h.2]
    · simp only [wordGood, hs, ↓reduceIte] at h
      simp [decodeWord, encodeWord, hs,
        encode_decodeTail (t + 1) (e 0).1 (e 0).1 le_rfl (by omega) (Fin.tail e) h.2.2]

private theorem good_iff {n : ℕ} (b : Bool) (e : Fin n → ℕ × Bool) :
    wordGood b n 0 0 e ↔ (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ patterns b, ¬ SignedInvSeqContains e p := by
  rw [wordGood_iff, avoids_iff]
  simp [bounded]

private def avoidEquiv (n : ℕ) :
    {e : Fin n → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ patterns false, ¬ SignedInvSeqContains e p} ≃
    {e : Fin n → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ patterns true, ¬ SignedInvSeqContains e p} where
  toFun e := ⟨encodeWord n e.val,
    (good_iff true _).mp (encodeWord_good 0 0 _ ((good_iff false _).mpr e.property))⟩
  invFun e := ⟨decodeWord n e.val,
    (good_iff false _).mp (decodeWord_good 0 0 _ ((good_iff true _).mpr e.property))⟩
  left_inv e := Subtype.ext (decode_encodeWord 0 0 _ ((good_iff false _).mpr e.property))
  right_inv e := Subtype.ext (encode_decodeWord 0 0 _ ((good_iff true _).mpr e.property))

/-- **The two five-pattern sets below differ by one bar and are Wilf-equivalent.**

Write $\bar{I}_n(B)$ for the set of signed inversion
sequences of length $n$ that avoid every length-2 signed pattern in $B$, where a pattern is
one of $00$, $01$, $10$ with a bar over each barred letter. Then for every $n \ge 0$,
$|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}0, \bar{0}1, 0\bar{0}, 1\bar{0}\})| =
|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}\bar{0}, \bar{0}1, 0\bar{0}, 1\bar{0}\})|$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 15 (`integers-2026-A74-thm-15`). -/
public theorem signedInvSeq_wilf_b1b0_b00_b01_0b0_1b0 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
        ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩,
          ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} := by
  funext n
  exact Nat.card_congr (avoidEquiv n)

end

end MetaMathlibExt
