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
    -- The updated boundary combines the old one with all comparisons to the head.
    have step (h : if s then lower b k a else upper b m a) :
        tailGood b n (t + 1) m (if s then a else k) (Fin.tail e) ↔
          bounded (t + 1) (Fin.tail e) ∧ ordered b (Fin.tail e) ∧
            (∀ i, rel b (a, s) (Fin.tail e i)) ∧ boundary b m k (Fin.tail e) := by
      have hm : m ≤ (if s then a else k) := by
        cases s <;> cases b <;> simp [lower] at h ⊢ <;> omega
      rw [ih _ _ hm]
      refine and_congr_right' (and_congr_right' ?_)
      unfold boundary
      rw [← forall_and]
      refine forall_congr' fun i => ?_
      cases s <;> cases b <;> cases hi : (Fin.tail e i).2 <;>
        simp [rel, hi, lower, upper] at h ⊢ <;> omega
    cases s <;> simp only [tailGood, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true,
      ↓reduceIte] at step ⊢ <;> rw [and_congr_right step] <;>
      simp only [and_assoc, and_left_comm, and_comm]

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
        Fin.tail_cons, ih, false_implies, true_and, rel, ite_true_right, max_le_iff,
        Nat.succ_le_iff, forall_and]
      simp only [and_assoc, and_left_comm, and_comm]
    · simp only [wordGood, Fin.cons_zero, ↓reduceIte, Fin.tail_cons,
        tailGood_iff b (t + 1) a a le_rfl, true_implies]
      by_cases hqa : q ≤ a
      · have step : boundary b a a (Fin.tail e) ↔
            (∀ i, rel b (a, true) (Fin.tail e i)) ∧
              ∀ i, (Fin.tail e i).2 = true → q ≤ (Fin.tail e i).1 := by
          unfold boundary
          rw [← forall_and]
          refine forall_congr' fun i => ?_
          cases hi : (Fin.tail e i).2 <;> cases b <;> simp [rel, hi, lower] <;> omega
        rw [step]
        simp only [and_assoc, and_left_comm, and_comm]
      · simp [hqa]

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩,
    ⟨.eq, false, true⟩, ⟨.gt, false, true⟩}

private theorem avoids_iff {n : ℕ} (b : Bool) (e : Fin n → ℕ × Bool) :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔ ordered b e := by
  rw [signedInvSeqAvoids_iff_pairs, ordered]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  cases hi : (e i).2 <;> cases hj : (e j).2 <;> cases b <;>
    simp [patterns, rel, hi, hj, lower, upper, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

/-- Scan `e` with a fixed value `m` and a running threshold `k`: exchange a barred `k` with an
unbarred `m`, keep every other entry, and let each barred entry reset the threshold to its
value. -/
private def swapTail : (n : ℕ) → ℕ → ℕ → (Fin n → ℕ × Bool) → Fin n → ℕ × Bool
  | 0, _, _, e => e
  | n + 1, m, k, e => Fin.cons (Equiv.swap (k, true) (m, false) (e 0))
      (swapTail n m (if (e 0).2 then (e 0).1 else k) (Fin.tail e))

/-- For all values `m` and `k` and every sequence `e`, applying `swapTail` twice returns `e`:
both exchanged entries leave the threshold at `k`. -/
private theorem swapTail_swapTail {n : ℕ} (m k : ℕ) (e : Fin n → ℕ × Bool) :
    swapTail n m k (swapTail n m k e) = e := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hk : (if (Equiv.swap (k, true) (m, false) (e 0)).2 then
        (Equiv.swap (k, true) (m, false) (e 0)).1 else k) =
          if (e 0).2 then (e 0).1 else k := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> simp_all
    simp [swapTail, hk, ih]

/-- If `m ≤ k`, `k ≤ t` and `e` satisfies the tail conditions `tailGood b` with bound `t` and
values `m` and `k`, then `swapTail` gives a sequence satisfying them for the opposite Boolean:
it exchanges the strict and weak boundary conditions. -/
private theorem swapTail_good {n : ℕ} (b : Bool) (t m k : ℕ) (hmk : m ≤ k) (hkt : k ≤ t)
    (e : Fin n → ℕ × Bool) (h : tailGood b n t m k e) :
    tailGood (!b) n t m k (swapTail n m k e) := by
  induction n generalizing t k with
  | zero => trivial
  | succ n ih =>
    rcases hx : e 0 with ⟨a, s⟩
    cases s
    · simp only [tailGood, hx, Bool.false_eq_true, ↓reduceIte] at h
      have ht := ih (t + 1) k hmk (by omega) (Fin.tail e) h.2.2
      by_cases ha : a = m <;> cases b <;>
        simp_all [swapTail, tailGood, lower, upper, Equiv.swap_apply_def] <;> omega
    · simp only [tailGood, hx, ↓reduceIte] at h
      have hka : k ≤ a := by
        cases b <;> simp_all [lower]
        omega
      have ht := ih (t + 1) a (hmk.trans hka) (by omega) (Fin.tail e) h.2.2
      by_cases ha : a = k <;> cases b <;>
        simp_all [swapTail, tailGood, lower, upper, Equiv.swap_apply_def] <;> omega

/-- Keep the entries of `e` up to and including its first barred entry `(a, true)`, and apply
`swapTail` with both values equal to `a` to the entries after it; without a barred entry, `e`
is unchanged. -/
private def swapWord : (n : ℕ) → (Fin n → ℕ × Bool) → Fin n → ℕ × Bool
  | 0, e => e
  | n + 1, e => Fin.cons (e 0) (if (e 0).2 then swapTail n (e 0).1 (e 0).1 (Fin.tail e)
      else swapWord n (Fin.tail e))

/-- For every sequence `e`, applying `swapWord` twice returns `e`. -/
private theorem swapWord_swapWord {n : ℕ} (e : Fin n → ℕ × Bool) :
    swapWord n (swapWord n e) = e := by
  induction n with
  | zero => rfl
  | succ n ih => cases hs : (e 0).2 <;> simp [swapWord, hs, ih, swapTail_swapTail]

/-- If `e` satisfies the word conditions `wordGood b` with bound `t` and lower bound `q` on its
barred entries, then `swapWord` gives a sequence satisfying them for the opposite Boolean. -/
private theorem swapWord_good {n : ℕ} (b : Bool) (t q : ℕ) (e : Fin n → ℕ × Bool)
    (h : wordGood b n t q e) : wordGood (!b) n t q (swapWord n e) := by
  induction n generalizing t q with
  | zero => trivial
  | succ n ih =>
    cases hs : (e 0).2 <;> simp only [wordGood, hs, Bool.false_eq_true, ↓reduceIte] at h
    · simpa [swapWord, wordGood, hs] using And.intro h.1 (ih _ _ _ h.2)
    · simpa [swapWord, wordGood, hs] using And.intro h.1 (And.intro h.2.1
        (swapTail_good b _ _ _ le_rfl (by omega) _ h.2.2))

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
  toFun e := ⟨swapWord n e.val,
    (good_iff true _).mp (swapWord_good false 0 0 _ ((good_iff false _).mpr e.property))⟩
  invFun e := ⟨swapWord n e.val,
    (good_iff false _).mp (swapWord_good true 0 0 _ ((good_iff true _).mpr e.property))⟩
  left_inv e := Subtype.ext (swapWord_swapWord e.val)
  right_inv e := Subtype.ext (swapWord_swapWord e.val)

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
