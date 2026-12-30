/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.WordSeries.Leading
import Mathlib.Data.List.Basic

/-!
# Dividing leading layers

For `a * b = c * d`, where the order of `a` is smaller than that of `c`, extract a
quotient layer from `b` by appending words from the leading layer of `d`. At a final left
letter we may have to use different suffixes for different labels. Three labels suffice:
parity determines the fourth.
-/

noncomputable section

namespace WordSeries.Series

open Block Finset

variable {a b c d : Series} {m n r : ℕ}

private theorem valid_of_one {w : Word} (h : d.coeff w = 1) : Valid w := by
  by_contra hn
  exact zero_ne_one ((d.support w hn).symm.trans h)

private structure Suffixes (d : Series) (n : ℕ) where
  base : Word
  length : base.length = n
  one : d.coeff base = 1
  skip : Idx → Idx
  word : Idx → Idx → Word
  spec : ∀ i t, t ≠ skip i → (word i t).length = n ∧ d.coeff (word i t) = 1 ∧
    Valid ((left i, t) :: word i t)

private theorem suffixes (hd : d ≠ 0) : Nonempty (Suffixes d d.ord) := by
  obtain ⟨v, hv, h⟩ := d.leading hd
  suffices ∀ i : Idx, ∃ k : Idx, ∀ t : Idx, ∃ z : Word, t ≠ k → z.length = d.ord ∧
      d.coeff z = 1 ∧ Valid ((left i, t) :: z) by
    choose skip word spec using this
    exact ⟨⟨v, hv, h, skip, word, spec⟩⟩
  intro i
  have ok := valid_of_one h
  cases v with
  | nil => exact ⟨0, fun t => ⟨[], fun _ => ⟨hv, h, .singleton _⟩⟩⟩
  | cons x s =>
    obtain ⟨j, u⟩ := x
    cases j with
    | left j => exact ⟨0, fun t => ⟨_, fun _ => ⟨hv, h, List.isChain_cons_cons.mpr
        ⟨trivial, ok⟩⟩⟩⟩
    | right j =>
      have hs := (valid_right s j u).mp ok
      have parity := d.parity [] (right j) s (fun z => (valid_right s j z).mpr hs)
      simp only [List.nil_append] at parity
      obtain ⟨v, hne, hv'⟩ : ∃ v, v ≠ u ∧ d.coeff ((right j, v) :: s) ≠ 0 := by
        by_contra! hz
        rw [sum_eq_single u (fun x _ hx => hz x hx) (by simp)] at parity
        exact one_ne_zero (h.symm.trans parity)
      have cover : ∀ diag u v, v ≠ u → ∃ k, ∀ t, t ≠ k →
          allows diag t u ∨ allows diag t v := by decide
      obtain ⟨k, hk⟩ := cover (decide (i = j)) _ _ hne
      refine ⟨k, fun t => ?_⟩
      by_cases ht : t = k
      · exact ⟨[], fun h' => (h' ht).elim⟩
      rcases hk t ht with h₁ | h₂
      · exact ⟨_, fun _ => ⟨hv, h, List.isChain_cons_cons.mpr ⟨h₁, ok⟩⟩⟩
      · exact ⟨(right j, v) :: s, fun _ => ⟨hv, (show ∀ x : Bit, x ≠ 0 → x = 1 by decide) _ hv',
          List.isChain_cons_cons.mpr ⟨h₂, (valid_right s j v).mpr hs⟩⟩⟩

-- Keep all entries except the designated one and extend by parity there.
private def fill (k : Idx) (f : Idx → Bit) (t : Idx) : Bit :=
  if t = k then -∑ u ∈ univ.erase k, f u else f t

private theorem fill_sum (k : Idx) (f : Idx → Bit) : ∑ t, fill k f t = 0 := by
  rw [← add_sum_erase _ _ (mem_univ k)]
  have he : ∑ t ∈ univ.erase k, fill k f t = ∑ t ∈ univ.erase k, f t :=
    sum_congr rfl fun _ ht => ite_eq_right (mem_erase.mp ht).1
  rw [he, fill, ite_eq_left rfl, neg_add_cancel]

private theorem fill_zero (k : Idx) (f : Idx → Bit) (h : ∀ t, t ≠ k → f t = 0) (t : Idx) :
    fill k f t = 0 := by
  unfold fill
  split
  · rw [sum_eq_zero (fun u hu => h u (mem_erase.mp hu).1), neg_zero]
  · exact h _ ‹_›

private theorem sum_fill (k : Idx) (f : Idx → Idx → Bit)
    (h : ∀ u, u ≠ k → ∑ t, f t u = 0) (u : Idx) : ∑ t, fill k (f t) u = 0 := by
  by_cases hu : u = k
  · simp only [fill, hu, ite_eq_left, sum_neg_distrib]
    rw [sum_comm, sum_eq_zero (fun v hv => h v (mem_erase.mp hv).1), neg_zero]
  · simpa only [fill, ite_eq_right hu] using h u hu

private theorem parity_ext {f g : Idx → Bit} {k : Idx}
    (hf : ∑ t, f t = 0) (hg : ∑ t, g t = 0) (h : ∀ t, t ≠ k → f t = g t) (t : Idx) :
    f t = g t := by
  by_cases ht : t = k
  · subst t
    rw [← add_sum_erase _ _ (mem_univ k)] at hf hg
    have he : ∑ i ∈ univ.erase k, f i = ∑ i ∈ univ.erase k, g i :=
      sum_congr rfl fun _ hi => h _ (mem_erase.mp hi).1
    rw [he] at hf
    exact add_right_cancel (hf.trans hg.symm)
  · exact h _ ht

namespace Suffixes

variable (S : Suffixes d n) (b : Series)

private def readAt (z : Word) : Bit :=
  match z.getLast? with
  | some (left i, t) => fill (S.skip i)
      (fun u => b.coeff (z.dropLast ++ (left i, u) :: S.word i u)) t
  | _ => b.coeff (z ++ S.base)

private theorem read_left (p : Word) (i t : Idx) :
    S.readAt b (p ++ [(left i, t)]) = fill (S.skip i)
      (fun u => b.coeff (p ++ (left i, u) :: S.word i u)) t := by
  simp [readAt]

private theorem read_right (p : Word) (i t : Idx) :
    S.readAt b (p ++ [(right i, t)]) = b.coeff (p ++ (right i, t) :: S.base) := by
  simp [readAt]

private theorem valid_base (p : Word) (i t : Idx) (h : Valid (p ++ [(right i, t)])) :
    Valid (p ++ (right i, t) :: S.base) :=
  List.isChain_split.mpr ⟨h, (valid_right _ _ _).mpr (valid_of_one S.one)⟩

private theorem valid_word (p : Word) (i u : Idx) (hp : Valid p) (hu : u ≠ S.skip i) :
    Valid (p ++ (left i, u) :: S.word i u) :=
  List.isChain_split.mpr ⟨(valid_left _ _ _).mpr hp, (S.spec i u hu).2.2⟩

private def extract : Series where
  coeff := S.readAt b
  support := by
    intro z hz
    cases z using List.reverseRecOn with
    | nil => exact (hz .nil).elim
    | append_singleton p x =>
      obtain ⟨i, t⟩ := x
      cases i with
      | left i =>
        rw [read_left]
        apply fill_zero
        intro u hu
        exact b.support _ fun h => hz ((valid_left _ _ _).mpr h.left_of_append)
      | right i =>
        rw [read_right]
        exact b.support _ fun h => hz (List.isChain_split.mp h).1
  parity := by
    intro p i s h
    cases s using List.reverseRecOn with
    | nil =>
      cases i with
      | left i => simp only [read_left]; exact fill_sum _ _
      | right i => simp only [read_right]; exact b.parity _ _ _ fun t => S.valid_base _ _ _ (h t)
    | append_singleton s x =>
      obtain ⟨j, r⟩ := x
      simp only [← List.cons_append, ← List.append_assoc] at h ⊢
      cases j with
      | left j =>
        simp only [read_left]
        apply sum_fill (S.skip j) (fun t u =>
          b.coeff ((p ++ (i, t) :: s) ++ (left j, u) :: S.word j u))
        intro u hu
        simp only [List.append_assoc, List.cons_append]
        apply b.parity
        intro t
        rw [← List.cons_append, ← List.append_assoc]
        exact S.valid_word _ _ _ (h t).left_of_append hu
      | right j =>
        simp only [read_right]
        simp only [List.append_assoc, List.cons_append]
        apply b.parity
        intro t
        rw [← List.cons_append, ← List.append_assoc]
        exact S.valid_base _ _ _ (h t)

private theorem below {b : Series} (hb : b.Below (r + n)) : (S.extract b).Below r := by
  intro z hz
  change S.readAt b z = 0
  cases z using List.reverseRecOn with
  | nil => exact hb S.base (by rw [S.length]; simp at hz; omega)
  | append_singleton p x =>
    obtain ⟨i, t⟩ := x
    simp only [List.length_append, List.length_singleton] at hz
    cases i with
    | left i =>
      rw [read_left]
      apply fill_zero
      intro u hu
      apply hb
      rw [List.length_append, List.length_cons, (S.spec i u hu).1]
      omega
    | right i =>
      rw [read_right]
      apply hb
      rw [List.length_append, List.length_cons, S.length]
      omega

private theorem recover {b : Series} (ha : a.Below m) (hb : b.Below (r + n))
    (hc : c.Below (m + r)) (hd : d.Below n) (h : a * b = c * d)
    (p z : Word) (hp : p.length = m) (hz : z.length = r) (ok : Valid (p ++ z)) :
    a.coeff p * (S.extract b).coeff z = c.coeff (p ++ z) := by
  have read (y v : Word) (hy : y.length = r) (hv : v.length = n) (hone : d.coeff v = 1)
      (good : Valid (p ++ y ++ v)) :
      a.coeff p * b.coeff (y ++ v) = c.coeff (p ++ y) := by
    have he := hc.cut hd (show (p ++ y).length = m + r by simp [hp, hy]) hv good
    rw [← h, List.append_assoc, hone, mul_one] at he
    rw [List.append_assoc] at good
    rw [← ha.cut hb hp (show (y ++ v).length = r + n by simp [hy, hv]) good, he]
  change a.coeff p * S.readAt b z = _
  cases z using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil] at hz
    subst r
    rw [Nat.zero_add] at hb
    have eq := cut_eq ha hb hc hd (fun w _ => by rw [h]) p S.base hp S.length
    rw [S.one, mul_one] at eq
    exact (show a.coeff p * b.coeff S.base = _ from eq).trans (by rw [List.append_nil])
  | append_singleton z x =>
    obtain ⟨j, t⟩ := x
    rw [← List.append_assoc] at ok ⊢
    cases j with
    | right j =>
      rw [read_right]
      have eq := read (z ++ [(right j, t)]) S.base hz S.length S.one (by
        rw [← List.append_assoc p z, List.append_assoc (p ++ z), List.singleton_append]
        exact S.valid_base _ _ _ ok)
      rwa [List.append_assoc z, List.singleton_append, ← List.append_assoc p z] at eq
    | left i =>
      rw [read_left]
      have hz' := (valid_left _ _ _).mp ok
      refine parity_ext (k := S.skip i)
        (f := fun t => a.coeff p * fill (S.skip i)
          (fun u => b.coeff (z ++ (left i, u) :: S.word i u)) t)
        (by rw [← mul_sum, fill_sum, mul_zero])
        (c.parity (p ++ z) (left i) [] (fun u => (valid_left _ _ _).mpr hz')) ?_ t
      intro u hu
      rw [fill, ite_eq_right hu]
      obtain ⟨hv, hone, _⟩ := S.spec i u hu
      have eq := read (z ++ [(left i, u)]) (S.word i u) (by simpa using hz) hv hone (by
        rw [← List.append_assoc p z, List.append_assoc (p ++ z), List.singleton_append]
        exact S.valid_word _ _ _ hz' hu)
      rwa [List.append_assoc z, List.singleton_append, ← List.append_assoc p z] at eq

end Suffixes

/-- In an equality of nonzero products, divide the leading layer of the longer left factor
by the leading layer of the shorter one. The difference vanishes to strictly higher order. -/
public theorem improve (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : a * b = c * d) (le : a.ord ≤ c.ord) :
    ∃ e : Series, (c - a * e).Below (c.ord + 1) := by
  obtain ⟨S⟩ := suffixes hd
  let r := c.ord - a.ord
  have eq := (order_product ha hb).2
  rw [h, (order_product hc hd).2] at eq
  have len : c.ord = a.ord + r := by unfold r; omega
  have hb' : b.Below (r + d.ord) := by
    rw [show r + d.ord = b.ord by omega]
    exact b.below_ord
  have hc' : c.Below (a.ord + r) := len ▸ c.below_ord
  refine ⟨S.extract b, fun w hw => ?_⟩
  rw [sub_coeff, sub_eq_zero]
  by_cases hv : Valid w
  swap
  · rw [c.support _ hv, (a * S.extract b).support _ hv]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hw) with lt | he
  · rw [c.below_ord w lt, (a.below_ord.mul (S.below hb')) w (by omega)]
  have hp := List.length_take_of_le (l := w) (show a.ord ≤ w.length by omega)
  have hs : (w.drop a.ord).length = r := by rw [List.length_drop]; omega
  rw [← List.take_append_drop a.ord w] at hv ⊢
  rw [a.below_ord.cut (S.below hb') hp hs hv]
  exact (S.recover a.below_ord hb' hc' d.below_ord h _ _ hp hs hv).symm

end WordSeries.Series
