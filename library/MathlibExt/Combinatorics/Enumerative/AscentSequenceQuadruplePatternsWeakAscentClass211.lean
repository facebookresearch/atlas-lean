/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass93
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weak ascent sequences avoiding 101, 102, 110 and 201

A weak ascent sequence avoiding `101`, `102`, `110` and `201` is either weakly increasing, or a
weakly increasing word ending at its unique maximum `c`, followed by a strictly decreasing word
and repetitions of its last letter `m0`. Counting the prefixes together with the possible tails
gives the generating function of these words in terms of the Catalan series.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 12 (`integers-2025-A80-thm-12`).
-/

namespace MetaMathlibExt
namespace weakAscent_class211_generatingFunction

open List
open weakAscent_wilf_class93 (wasc_mono wasc_sorted)

private def patterns : Finset (List ℕ) := {[1, 0, 1], [1, 0, 2], [1, 1, 0], [2, 0, 1]}

private def Bad (a b c : ℕ) : Prop :=
  (b < a ∧ a = c) ∨ (b < a ∧ a < c) ∨ (a = b ∧ c < a) ∨ (b < c ∧ c < a)

private def Avoid (w : List ℕ) : Prop :=
  ∀ ⦃a b c : ℕ⦄, [a, b, c] <+ w → ¬ Bad a b c

private theorem avoid_iff (w : List ℕ) :
    (∀ p ∈ patterns, ¬ ContainsPattern w p) ↔ Avoid w := by
  simp [patterns, containsPattern_triple_iff, Avoid, Bad]
  grind

/-! ### The shape of an avoider -/

/-- Weakly increasing words whose entry at index `i` is at most `i`. -/
private def IsInc (w : List ℕ) : Prop :=
  w.Pairwise (· ≤ ·) ∧ ∀ (i : ℕ) (h : i < w.length), w[i] ≤ i

private theorem isWeakAscentSeq_iff_of_sorted (w : List ℕ) (hw : w.Pairwise (· ≤ ·)) :
    IsWeakAscentSeq w ↔ IsInc w := by
  have hwasc (i : ℕ) (hi : i < w.length) : wordWeakAscents (w.take i) = i - 1 := by
    rw [wasc_sorted _ (hw.sublist (take_sublist _ _)), length_take]
    omega
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨hw, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact (h0 hi).le
    · have := h i hi
      rw [hwasc i hi] at this
      omega
  · rintro ⟨-, h⟩
    refine ⟨fun hi => Nat.le_zero.mp (h 0 hi), fun i hi => ?_⟩
    rw [hwasc i hi]
    have := h i hi
    omega

/-- The largest value occurring at least twice in a word, or `0` if there is none. -/
private def maxrep (P : List ℕ) : ℕ :=
  (P.toFinset.filter (fun v => 2 ≤ P.count v)).sup id

private theorem le_maxrep {P : List ℕ} {v : ℕ} (h : [v, v] <+ P) : v ≤ maxrep P := by
  have hc : 2 ≤ P.count v := by
    simpa using (replicate_sublist_iff (n := 2)).mp h
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨mem_toFinset.mpr (count_pos_iff.mp (by omega)), hc⟩)

private theorem maxrep_le {P : List ℕ} {m : ℕ} (h : ∀ v, [v, v] <+ P → v ≤ m) :
    maxrep P ≤ m := by
  refine Finset.sup_le fun v hv => h v ?_
  have hc := (Finset.mem_filter.mp hv).2
  simpa using (replicate_sublist_iff (n := 2)).mpr hc

/-- The tail of an avoider after its maximum: a strictly decreasing word followed by
repetitions of its last letter. -/
private def tail (T : List ℕ) (m0 k : ℕ) : List ℕ := T ++ m0 :: replicate k m0

/-- The conditions describing an avoider with a descent. -/
private structure Good (P : List ℕ) (c : ℕ) (T : List ℕ) (m0 : ℕ) : Prop where
  inc : IsInc (P ++ [c])
  cP : c ∉ P
  sortT : T.Pairwise (· > ·)
  lowT : ∀ x ∈ T, m0 < x
  highT : ∀ x ∈ T, x < c
  m0c : m0 < c
  disj : ∀ x ∈ T, x ∉ P
  rep : maxrep P ≤ m0

private theorem first_descent (w : List ℕ) (hw : ¬ w.IsChain (· ≤ ·)) :
    ∃ u a b v, w = u ++ a :: b :: v ∧ (u ++ [a]).IsChain (· ≤ ·) ∧ b < a := by
  induction w with
  | nil => simp at hw
  | cons x w ih =>
    cases w with
    | nil => simp at hw
    | cons y r =>
      rw [isChain_cons_cons] at hw
      by_cases hxy : x ≤ y
      · obtain ⟨u, a, b, v, he, hc, hba⟩ := ih (fun h => hw ⟨hxy, h⟩)
        refine ⟨x :: u, a, b, v, by simp [he], ?_, hba⟩
        cases u with
        | nil =>
          simp only [nil_append, cons.injEq] at he
          simp [he.1 ▸ hxy]
        | cons z u =>
          simp only [cons_append, cons.injEq] at he
          simp only [cons_append, isChain_cons_cons]
          exact ⟨he.1 ▸ hxy, by simpa using hc⟩
      · exact ⟨[], x, y, r, rfl, by simp, by omega⟩

/-- A weakly decreasing word with no occurrence of `110` is strictly decreasing and then
constant. -/
private theorem tail_shape (r : List ℕ) (hr : r ≠ []) (hdec : r.Pairwise (· ≥ ·))
    (h110 : ∀ x z, [x, x, z] <+ r → ¬ z < x) :
    ∃ T m0 k, r = tail T m0 k ∧ T.Pairwise (· > ·) ∧ ∀ x ∈ T, m0 < x := by
  induction r with
  | nil => exact absurd rfl hr
  | cons x r ih =>
    rcases eq_or_ne r [] with rfl | hne
    · exact ⟨[], x, 0, rfl, by simp, by simp⟩
    obtain ⟨T, m0, k, rfl, hT, hlow⟩ := ih hne (pairwise_cons.mp hdec).2
      (fun a b h => h110 a b (h.cons x))
    have hge : ∀ y ∈ tail T m0 k, y ≤ x := (pairwise_cons.mp hdec).1
    cases T with
    | nil =>
      have hm := hge m0 (by simp [tail])
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact ⟨[x], m0, k, rfl, by simp, by simpa using hlt⟩
      · exact ⟨[], m0, k + 1, by simp [tail, replicate_succ], by simp, by simp⟩
    | cons y T =>
      have hy := hge y (by simp [tail])
      have hym := hlow y (by simp)
      have hxy : y < x := by
        rcases Nat.lt_or_eq_of_le hy with hlt | rfl
        · exact hlt
        · exfalso
          refine h110 y m0 ?_ hym
          have : [y, m0] <+ tail (y :: T) m0 k := by
            simp only [tail, cons_append]
            exact ((singleton_sublist.mpr (by simp)).trans
              (sublist_append_right T _)).cons_cons y
          exact this.cons_cons y
      refine ⟨x :: y :: T, m0, k, rfl, ?_, ?_⟩
      · refine pairwise_cons.mpr ⟨fun z hz => ?_, hT⟩
        rcases mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact lt_trans ((pairwise_cons.mp hT).1 z hz) hxy
      · intro z hz
        rcases mem_cons.mp hz with rfl | hz
        · exact hym.trans hxy
        · exact hlow z hz

private theorem structure_of_avoid (w : List ℕ) (hw : IsWeakAscentSeq w) (hav : Avoid w)
    (hs : ¬ w.Pairwise (· ≤ ·)) :
    ∃ P c T m0 k, w = P ++ c :: tail T m0 k ∧ Good P c T m0 := by
  obtain ⟨u, a, b, v, rfl, hchain, hba⟩ :=
    first_descent w (fun h => hs (isChain_iff_pairwise.mp h))
  have hsort : (u ++ [a]).Pairwise (· ≤ ·) := isChain_iff_pairwise.mp hchain
  have hw' : u ++ a :: b :: v = (u ++ [a]) ++ (b :: v) := by simp
  -- sublists through the descent `a b`
  have through (l : List ℕ) (hl : l <+ b :: v) : a :: l <+ u ++ a :: b :: v :=
    (hl.cons_cons a).trans (sublist_append_right u _)
  have hlt : ∀ y ∈ b :: v, y < a := by
    intro y hy
    rcases mem_cons.mp hy with rfl | hy
    · exact hba
    · have h := hav (through [b, y] ((singleton_sublist.mpr hy).cons_cons b))
      simp only [Bad] at h
      omega
  have hdec : (b :: v).Pairwise (· ≥ ·) := by
    refine pairwise_of_forall_sublist fun {y z} hyz => ?_
    have hy := hlt y (hyz.subset (by simp))
    have h := hav (through [y, z] hyz)
    simp only [Bad] at h
    omega
  have h110 : ∀ x z, [x, x, z] <+ b :: v → ¬ z < x := by
    intro x z hxz hzx
    exact hav ((hxz.trans (sublist_cons_self a _)).trans (sublist_append_right u _))
      (by simp [Bad, hzx])
  obtain ⟨T, m0, k, hr, hT, hlow⟩ := tail_shape (b :: v) (by simp) hdec h110
  have hm0 : m0 ∈ b :: v := by rw [hr]; simp [tail]
  have hTmem : ∀ x ∈ T, x ∈ b :: v := fun x hx => by rw [hr]; simp [tail, hx]
  -- an entry of `T` followed by `m0`
  have hTm0 : ∀ x ∈ T, [x, m0] <+ b :: v := by
    intro x hx
    rw [hr]
    obtain ⟨s, t, rfl⟩ := mem_iff_append.mp hx
    simp only [tail, append_assoc, cons_append]
    exact ((singleton_sublist.mpr (by simp)).cons_cons x).trans (sublist_append_right s _)
  refine ⟨u, a, T, m0, k, by rw [hr], ⟨?_, ?_, hT, hlow, ?_, ?_, ?_, ?_⟩⟩
  · rw [← isWeakAscentSeq_iff_of_sorted _ hsort]
    refine ⟨fun h => ?_, fun i hi => ?_⟩
    · have := hw.1 (by simp)
      simpa [getElem_append] using this
    · have hi' : i < (u ++ a :: b :: v).length := by simp at hi ⊢; omega
      have h := hw.2 i hi'
      have htake : (u ++ a :: b :: v).take i = (u ++ [a]).take i := by
        rw [hw', take_append_of_le_length (by omega)]
      rw [htake] at h
      have hget : (u ++ a :: b :: v)[i]'hi' = (u ++ [a])[i]'hi := by
        simp only [getElem_append]
        split
        · rfl
        · have : i - u.length = 0 := by simp at hi; omega
          simp [this]
      rwa [hget] at h
  · intro hau
    have h : [a, a, b] <+ u ++ a :: b :: v :=
      (singleton_sublist.mpr hau).append (((nil_sublist v).cons_cons b).cons_cons a)
    exact hav h (by simp [Bad, hba])
  · exact fun x hx => hlt x (hTmem x hx)
  · exact hlt m0 hm0
  · intro x hx hxu
    have h : [x, x, m0] <+ u ++ a :: b :: v :=
      (singleton_sublist.mpr hxu).append (((hTm0 x hx).trans (sublist_cons_self a _)))
    exact hav h (by simp [Bad, hlow x hx])
  · refine maxrep_le fun x hx => ?_
    by_contra hxm
    have h : [x, x, m0] <+ u ++ a :: b :: v :=
      hx.append ((singleton_sublist.mpr hm0).trans (sublist_cons_self a _))
    exact hav h (by simp [Bad]; omega)

private theorem tail_pairwise (T : List ℕ) (m0 k : ℕ) (hT : T.Pairwise (· > ·))
    (hlow : ∀ x ∈ T, m0 < x) : (tail T m0 k).Pairwise (· ≥ ·) := by
  refine pairwise_append.mpr ⟨hT.imp le_of_lt, ?_, ?_⟩
  · refine pairwise_cons.mpr ⟨fun y hy => ?_, ?_⟩
    · simp [(eq_of_mem_replicate hy)]
    · exact pairwise_replicate.mpr (Or.inr le_rfl)
  · intro x hx y hy
    have : y = m0 := by
      rcases mem_cons.mp hy with rfl | hy
      · rfl
      · exact eq_of_mem_replicate hy
    subst this
    exact (hlow x hx).le

private theorem tail_low (T : List ℕ) (m0 k : ℕ) (hlow : ∀ x ∈ T, m0 < x) :
    ∀ x ∈ tail T m0 k, m0 ≤ x := by
  intro x hx
  simp only [tail, mem_append, mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact (hlow x hx).le
  · exact le_rfl
  · exact (eq_of_mem_replicate hx).ge

private theorem tail_pair (T : List ℕ) (m0 k : ℕ) (hT : T.Pairwise (· > ·))
    (hlow : ∀ x ∈ T, m0 < x) (x : ℕ) (hx : [x, x] <+ tail T m0 k) : x = m0 := by
  rcases pair_sublist_append_iff.mp hx with h | ⟨hx1, hx2⟩ | h
  · have := hT.sublist h
    simp at this
  · have := hlow x hx1
    rcases mem_cons.mp hx2 with rfl | hx2
    · omega
    · have := eq_of_mem_replicate hx2
      omega
  · have hx' : x ∈ m0 :: replicate k m0 := h.subset (by simp)
    rcases mem_cons.mp hx' with rfl | hx'
    · rfl
    · exact eq_of_mem_replicate hx'

private theorem good_word (P : List ℕ) (c : ℕ) (T : List ℕ) (m0 k : ℕ)
    (h : Good P c T m0) :
    IsWeakAscentSeq (P ++ c :: tail T m0 k) ∧ Avoid (P ++ c :: tail T m0 k) := by
  have hw : P ++ c :: tail T m0 k = (P ++ [c]) ++ tail T m0 k := by simp
  have hsort := h.inc.1
  have hr := tail_pairwise T m0 k h.sortT h.lowT
  have hlow := tail_low T m0 k h.lowT
  have hhigh : ∀ x ∈ tail T m0 k, x < c := by
    intro x hx
    simp only [tail, mem_append, mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact h.highT x hx
    · exact h.m0c
    · exact (eq_of_mem_replicate hx) ▸ h.m0c
  have hcross : ∀ x ∈ tail T m0 k, x ∈ P → x = m0 := by
    intro x hx hxP
    simp only [tail, mem_append, mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact absurd hxP (h.disj x hx)
    · rfl
    · exact eq_of_mem_replicate hx
  have hpairP : ∀ x, [x, x] <+ P ++ [c] → x ≤ m0 := by
    intro x hx
    rcases pair_sublist_append_iff.mp hx with h' | ⟨hx1, hx2⟩ | h'
    · exact (le_maxrep h').trans h.rep
    · simp only [mem_singleton] at hx2
      exact absurd (hx2 ▸ hx1) h.cP
    · simp at h'
  have hmaxP : ∀ x ∈ P ++ [c], x ≤ c := by
    intro x hx
    rcases mem_append.mp hx with hx | hx
    · exact (pairwise_append.mp hsort).2.2 x hx c (by simp)
    · simp at hx; omega
  constructor
  · refine ⟨fun h0 => ?_, fun i hi => ?_⟩
    · have := h.inc.2 0 (by simp)
      simpa [getElem_append] using this
    · by_cases hiP : i < (P ++ [c]).length
      · have h1 := h.inc.2 i hiP
        have htake : (P ++ c :: tail T m0 k).take i = (P ++ [c]).take i := by
          rw [hw, take_append_of_le_length (by omega)]
        have hget : (P ++ c :: tail T m0 k)[i]'hi = (P ++ [c])[i]'hiP := by
          rw [getElem_of_eq hw, getElem_append_left hiP]
        rw [htake, hget, wasc_sorted _ (hsort.sublist (take_sublist _ _)), length_take]
        omega
      · have hmem : (P ++ c :: tail T m0 k)[i]'hi ∈ tail T m0 k := by
          have hget : (P ++ c :: tail T m0 k)[i]'hi =
              (tail T m0 k)[i - (P ++ [c]).length]'(by
                simp only [length_append, length_cons] at hi hiP ⊢; omega) := by
            rw [getElem_of_eq hw, getElem_append_right (by omega)]
          rw [hget]
          exact getElem_mem _
        have hlt := hhigh _ hmem
        have hc := h.inc.2 P.length (by simp)
        simp only [getElem_append_right (le_refl P.length), Nat.sub_self] at hc
        have hmono := wasc_mono (P ++ c :: tail T m0 k) (P ++ [c]).length i (by omega)
        rw [hw, take_append_of_le_length (le_refl _), take_length,
          wasc_sorted _ hsort] at hmono
        simp only [length_append, length_singleton, Nat.add_sub_cancel] at hmono
        rw [← hw] at hmono
        simp at hc
        omega
  · intro a b d hs
    rw [hw] at hs
    rcases triple_sublist_append_iff.mp hs with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · have := hsort.sublist h1
      simp only [pairwise_cons, mem_cons, forall_eq_or_imp] at this
      simp only [Bad]
      omega
    · have hab : a ≤ b := by simpa using hsort.sublist h1
      by_cases hab' : a = b
      · subst hab'
        have := hpairP a h1
        have := hlow d h2
        simp only [Bad]
        omega
      · have := hmaxP b (h1.subset (by simp))
        have := hhigh d h2
        simp only [Bad]
        omega
    · have hbd : d ≤ b := by simpa using hr.sublist h2
      have hb := hhigh b (h2.subset (by simp))
      have hd := hlow d (h2.subset (by simp))
      have ha := hmaxP a h1
      intro hbad
      simp only [Bad] at hbad
      rcases hbad with hbad | hbad | hbad | hbad
      · omega
      · omega
      · obtain ⟨rfl, hdb⟩ := hbad
        rcases mem_append.mp h1 with h1 | h1
        · have := hcross a (h2.subset (by simp)) h1
          omega
        · simp at h1; omega
      · omega
    · have := hr.sublist h1
      simp only [pairwise_cons, mem_cons, forall_eq_or_imp] at this
      intro hbad
      simp only [Bad] at hbad
      rcases hbad with hbad | hbad | hbad | hbad
      · omega
      · omega
      · obtain ⟨rfl, hdb⟩ := hbad
        have := tail_pair T m0 k h.sortT h.lowT a
          ((((nil_sublist [d]).cons_cons a).cons_cons a).trans h1)
        have := hlow d (h1.subset (by simp))
        omega
      · omega

/-! ### Weakly increasing prefixes -/

/-- The words `w` of length `m` that are weakly increasing with `w[i] ≤ i`, built by appending
letters. -/
private def incW : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (incW m).biUnion fun P => (Finset.Icc (P.getLastD 0) m).image fun y => P ++ [y]

private theorem sorted_append_singleton (P : List ℕ) (y : ℕ) :
    (P ++ [y]).Pairwise (· ≤ ·) ↔ P.Pairwise (· ≤ ·) ∧ ∀ x ∈ P, x ≤ y := by
  simp [pairwise_append]

private theorem le_getLastD (P : List ℕ) (hP : P.Pairwise (· ≤ ·)) :
    ∀ x ∈ P, x ≤ P.getLastD 0 := by
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton P y _ =>
    intro x hx
    rw [getLastD_concat]
    rcases mem_append.mp hx with hx | hx
    · exact ((sorted_append_singleton P y).mp hP).2 x hx
    · simp at hx; omega

private theorem getLastD_le (P : List ℕ) (y : ℕ) (h : ∀ x ∈ P, x ≤ y) : P.getLastD 0 ≤ y := by
  rcases eq_nil_or_concat P with rfl | ⟨L, b, rfl⟩
  · simp
  · simp only [concat_eq_append] at h ⊢
    rw [getLastD_concat]
    exact h b (by simp)

private theorem isInc_append_singleton (P : List ℕ) (y : ℕ) :
    IsInc (P ++ [y]) ↔ IsInc P ∧ P.getLastD 0 ≤ y ∧ y ≤ P.length := by
  constructor
  · rintro ⟨hs, hb⟩
    obtain ⟨hsP, hy⟩ := (sorted_append_singleton P y).mp hs
    refine ⟨⟨hsP, fun i hi => ?_⟩, getLastD_le P y hy, ?_⟩
    · have := hb i (by simp; omega)
      rwa [getElem_append_left hi] at this
    · have := hb P.length (by simp)
      simpa using this
  · rintro ⟨⟨hs, hb⟩, hy, hyl⟩
    refine ⟨(sorted_append_singleton P y).mpr ⟨hs, fun x hx => (le_getLastD P hs x hx).trans hy⟩,
      fun i hi => ?_⟩
    rw [getElem_append]
    split
    · exact hb i ‹_›
    · simp at hi
      have : i = P.length := by omega
      subst this
      simpa using hyl

private theorem mem_incW (m : ℕ) (P : List ℕ) : P ∈ incW m ↔ P.length = m ∧ IsInc P := by
  induction m generalizing P with
  | zero =>
    simp only [incW, Finset.mem_singleton, length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, by simp [IsInc]⟩
    · exact fun h => h.1
  | succ m ih =>
    simp only [incW, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨L, hL, y, ⟨hy1, hy2⟩, rfl⟩
      obtain ⟨hlen, hinc⟩ := (ih L).mp hL
      exact ⟨by simp [hlen], (isInc_append_singleton L y).mpr ⟨hinc, hy1, hlen ▸ hy2⟩⟩
    · rintro ⟨hlen, hinc⟩
      rcases eq_nil_or_concat P with rfl | ⟨L, y, rfl⟩
      · simp at hlen
      · simp only [concat_eq_append] at hinc hlen ⊢
        obtain ⟨hL, hy1, hy2⟩ := (isInc_append_singleton L y).mp hinc
        simp only [length_append, length_singleton, Nat.add_right_cancel_iff] at hlen
        exact ⟨L, (ih L).mpr ⟨hlen, hL⟩, y, ⟨hy1, hlen ▸ hy2⟩, rfl⟩

private theorem sum_incW_succ {R : Type*} [AddCommMonoid R] (m : ℕ) (f : List ℕ → R) :
    ∑ P ∈ incW (m + 1), f P = ∑ P ∈ incW m, ∑ y ∈ Finset.Icc (P.getLastD 0) m, f (P ++ [y]) := by
  rw [incW, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_image]
    intro y _ z _ h
    simpa using h
  · intro P _ Q _ hPQ
    refine Finset.disjoint_left.mpr fun w hw hw' => hPQ ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hw'
    exact (append_inj' hz.symm rfl).1

/-- How far the last letter of a nonempty word lies below its maximal allowed value. -/
private def slack (P : List ℕ) : ℕ := P.length - 1 - P.getLastD 0

/-! ### The tail weight of a prefix -/

private noncomputable def Uf : List ℕ → PowerSeries ℚ
  | [] => 1
  | [_] => 1
  | y :: a :: r => if y = a then 1 else
      (1 + PowerSeries.X) ^ (y - a - 1) * (Uf (a :: r) + PowerSeries.X)

/-- The weight of a weakly increasing prefix, read from its last letter backwards. -/
private noncomputable def U (P : List ℕ) : PowerSeries ℚ := Uf P.reverse

private theorem U_append (P : List ℕ) (hP : P ≠ []) (y : ℕ) :
    U (P ++ [y]) = if y = P.getLastD 0 then 1 else
      (1 + PowerSeries.X) ^ (y - P.getLastD 0 - 1) * (U P + PowerSeries.X) := by
  obtain ⟨L, b, rfl⟩ := (eq_nil_or_concat P).resolve_left hP
  simp [U, Uf]

/-- The number of values in `[lo, hi)` that do not occur in `P`. -/
private def freeCount (P : List ℕ) (lo hi : ℕ) : ℕ := ((Finset.Ico lo hi).filter (· ∉ P)).card

/-- The generating polynomial of the possible tails after the prefix `P ++ [c]`. -/
private noncomputable def tau (P : List ℕ) (c : ℕ) : PowerSeries ℚ :=
  if c ∈ P then 0 else
    ∑ m0 ∈ Finset.Ico (maxrep P) c, PowerSeries.X * (1 + PowerSeries.X) ^ freeCount P (m0 + 1) c

private theorem geom_tail (lo c : ℕ) (h : lo ≤ c) :
    ∑ m0 ∈ Finset.Ico lo c, PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℚ) ^ (c - (m0 + 1)) =
      (1 + PowerSeries.X) ^ (c - lo) - 1 := by
  induction c, h using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    rw [Finset.sum_Ico_succ_top hc, Nat.sub_self, pow_zero, mul_one]
    have hs : ∑ m0 ∈ Finset.Ico lo c, PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℚ) ^
        (c + 1 - (m0 + 1)) = (1 + PowerSeries.X) *
        ∑ m0 ∈ Finset.Ico lo c, PowerSeries.X * (1 + PowerSeries.X) ^ (c - (m0 + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m0 hm0 => ?_
      have : c + 1 - (m0 + 1) = c - (m0 + 1) + 1 := by
        have := (Finset.mem_Ico.mp hm0).2; omega
      rw [this, pow_succ]
      ring
    rw [hs, ih, show c + 1 - lo = c - lo + 1 by omega, pow_succ]
    ring

private theorem freeCount_of_lt (P : List ℕ) (lo hi : ℕ) (h : ∀ x ∈ P, x < lo) :
    freeCount P lo hi = hi - lo := by
  rw [freeCount, Finset.filter_true_of_mem, Nat.card_Ico]
  intro v hv hvP
  have := h v hvP
  have := (Finset.mem_Ico.mp hv).1
  omega

private theorem freeCount_split (P : List ℕ) (b lo c : ℕ) (hlo : lo ≤ b) (hbc : b < c)
    (hP : ∀ x ∈ P, x ≤ b) :
    freeCount (P ++ [b]) lo c = freeCount P lo b + (c - b - 1) := by
  simp only [freeCount, Finset.card_filter]
  rw [← Finset.sum_Ico_consecutive _ hlo hbc.le, Finset.sum_eq_sum_Ico_succ_bot hbc]
  have h1 : ∑ v ∈ Finset.Ico lo b, (if v ∉ P ++ [b] then 1 else 0) =
      ∑ v ∈ Finset.Ico lo b, (if v ∉ P then 1 else 0) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have : v ≠ b := (Finset.mem_Ico.mp hv).2.ne
    simp [this]
  have h2 : ∑ v ∈ Finset.Ico (b + 1) c, (if v ∉ P ++ [b] then 1 else 0) = c - b - 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      mul_one]
    · omega
    · intro v hv
      have := (Finset.mem_Ico.mp hv).1
      have hvP : v ∉ P := fun hv' => by have := hP v hv'; omega
      simp [hvP]; omega
  rw [h1, h2]
  simp

private theorem maxrep_le_of_le (P : List ℕ) (b : ℕ) (h : ∀ x ∈ P, x ≤ b) : maxrep P ≤ b :=
  maxrep_le fun v hv => h v (hv.subset (by simp))

private theorem maxrep_append_of_notMem (P : List ℕ) (b : ℕ) (hb : b ∉ P) :
    maxrep (P ++ [b]) = maxrep P := by
  apply le_antisymm
  · refine maxrep_le fun v hv => ?_
    rcases pair_sublist_append_iff.mp hv with h | ⟨h1, h2⟩ | h
    · exact le_maxrep h
    · rw [mem_singleton] at h2; subst h2; exact absurd h1 hb
    · simp at h
  · exact maxrep_le fun v hv => le_maxrep (hv.trans (sublist_append_left _ _))

private theorem maxrep_append_of_mem (P : List ℕ) (b : ℕ) (hb : b ∈ P) (h : ∀ x ∈ P, x ≤ b) :
    maxrep (P ++ [b]) = b := by
  apply le_antisymm
  · refine maxrep_le_of_le _ _ fun x hx => ?_
    rcases mem_append.mp hx with hx | hx
    · exact h x hx
    · simp at hx; omega
  · exact le_maxrep ((pair_sublist_append_iff (a := b) (b := b) (u := P) (v := [b])).mpr
      (Or.inr (Or.inl ⟨hb, by simp⟩)))

private theorem U_eq (P : List ℕ) (c : ℕ) (h : IsInc (P ++ [c])) : U (P ++ [c]) = 1 + tau P c := by
  induction P using List.reverseRecOn generalizing c with
  | nil =>
    have := h.2 0 (by simp)
    simp only [nil_append, getElem_singleton, Nat.le_zero] at this
    subst this
    simp [U, Uf, tau, maxrep]
  | append_singleton P b ih =>
    obtain ⟨hPb, hbc, -⟩ := (isInc_append_singleton _ c).mp h
    rw [getLastD_concat] at hbc
    have hP : ∀ x ∈ P, x ≤ b := ((sorted_append_singleton P b).mp hPb.1).2
    rw [U_append _ (by simp), getLastD_concat, ih b hPb]
    rcases Nat.lt_or_eq_of_le hbc with hlt | rfl
    · have hcP : c ∉ P ++ [b] := by
        intro hc
        rcases mem_append.mp hc with hc | hc
        · have := hP c hc; omega
        · simp at hc; omega
      have htau : tau (P ++ [b]) c = ∑ m0 ∈ Finset.Ico (maxrep (P ++ [b])) c,
          PowerSeries.X * (1 + PowerSeries.X) ^ freeCount (P ++ [b]) (m0 + 1) c := by
        rw [tau]; exact ite_eq_right hcP
      rw [ite_eq_right hlt.ne', htau]
      by_cases hbP : b ∈ P
      · rw [maxrep_append_of_mem P b hbP hP, show tau P b = 0 from ite_eq_left hbP]
        have hfree : ∀ m0 ∈ Finset.Ico b c, freeCount (P ++ [b]) (m0 + 1) c = c - (m0 + 1) := by
          intro m0 hm0
          refine freeCount_of_lt _ _ _ fun x hx => ?_
          have := (Finset.mem_Ico.mp hm0).1
          rcases mem_append.mp hx with hx | hx
          · have := hP x hx; omega
          · simp at hx; omega
        rw [Finset.sum_congr rfl fun m0 hm0 => by rw [hfree m0 hm0], geom_tail b c hbc]
        have hpow : (1 + PowerSeries.X : PowerSeries ℚ) ^ (c - b) =
            (1 + PowerSeries.X) ^ (c - b - 1) * (1 + PowerSeries.X) := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow]
        ring
      · rw [maxrep_append_of_notMem P b hbP, tau, ite_eq_right hbP]
        have ha : maxrep P ≤ b := maxrep_le_of_le P b hP
        rw [← Finset.sum_Ico_consecutive _ ha hbc, Finset.sum_eq_sum_Ico_succ_bot hlt]
        have h1 : ∑ m0 ∈ Finset.Ico (maxrep P) b, PowerSeries.X * (1 + PowerSeries.X) ^
            freeCount (P ++ [b]) (m0 + 1) c = (1 + PowerSeries.X) ^ (c - b - 1) *
            ∑ m0 ∈ Finset.Ico (maxrep P) b, PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℚ) ^
              freeCount P (m0 + 1) b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m0 hm0 => ?_
          rw [freeCount_split P b (m0 + 1) c (Finset.mem_Ico.mp hm0).2 hlt hP, pow_add]
          ring
        have h2 : freeCount (P ++ [b]) (b + 1) c = c - (b + 1) := by
          refine freeCount_of_lt _ _ _ fun x hx => ?_
          rcases mem_append.mp hx with hx | hx
          · have := hP x hx; omega
          · simp at hx; omega
        have h3 : ∑ m0 ∈ Finset.Ico (b + 1) c, PowerSeries.X * (1 + PowerSeries.X) ^
            freeCount (P ++ [b]) (m0 + 1) c =
              (1 + PowerSeries.X : PowerSeries ℚ) ^ (c - (b + 1)) - 1 := by
          rw [← geom_tail (b + 1) c hlt]
          refine Finset.sum_congr rfl fun m0 hm0 => ?_
          rw [freeCount_of_lt]
          intro x hx
          have := (Finset.mem_Ico.mp hm0).1
          rcases mem_append.mp hx with hx | hx
          · have := hP x hx; omega
          · simp at hx; omega
        rw [h1, h2, h3, show c - (b + 1) = c - b - 1 by omega]
        ring
    · rw [ite_eq_left rfl, tau, ite_eq_left (by simp)]
      simp

/-! ### Encoding the avoiders with a descent -/

private theorem dropLast_append_getLastD (P : List ℕ) (hP : P ≠ []) :
    P.dropLast ++ [P.getLastD 0] = P := by
  obtain ⟨L, b, rfl⟩ := (eq_nil_or_concat P).resolve_left hP
  simp

/-- The possible last letters `m0` of a tail after the prefix `P'`. -/
private def mset (P' : List ℕ) : Finset ℕ :=
  if P'.getLastD 0 ∈ P'.dropLast then ∅ else Finset.Ico (maxrep P'.dropLast) (P'.getLastD 0)

/-- The values available for the strictly decreasing part of a tail ending with `m0`. -/
private def freeSet (P' : List ℕ) (m0 : ℕ) : Finset ℕ :=
  (Finset.Ico (m0 + 1) (P'.getLastD 0)).filter (· ∉ P'.dropLast)

private def codes (n : ℕ) : Finset (Σ _ : List ℕ, Σ _ : ℕ, Finset ℕ) :=
  ((Finset.range n).biUnion incW).sigma fun P' =>
    (mset P').sigma fun m0 =>
      (freeSet P' m0).powerset.filter fun T => P'.length + T.card + 1 ≤ n

private def codeWord (n : ℕ) (e : Σ _ : List ℕ, Σ _ : ℕ, Finset ℕ) : List ℕ :=
  e.1 ++ tail (e.2.2.sort (· ≥ ·)) e.2.1 (n - e.1.length - e.2.2.card - 1)

private theorem sort_strict (T : Finset ℕ) : (T.sort (· ≥ ·)).Pairwise (· > ·) :=
  ((Finset.pairwise_sort T (· ≥ ·)).and (Finset.sort_nodup T (· ≥ ·))).imp
    fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)

private theorem code_good (n : ℕ) (e : Σ _ : List ℕ, Σ _ : ℕ, Finset ℕ) (he : e ∈ codes n) :
    e.1 ≠ [] ∧ Good e.1.dropLast (e.1.getLastD 0) (e.2.2.sort (· ≥ ·)) e.2.1 ∧
      e.1.length + e.2.2.card + 1 ≤ n := by
  obtain ⟨P', m0, T⟩ := e
  simp only [codes, Finset.mem_sigma, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    Finset.mem_powerset] at he
  obtain ⟨⟨m, -, hP'⟩, hm0, hT, hlen⟩ := he
  obtain ⟨-, hinc⟩ := (mem_incW m P').mp hP'
  unfold mset at hm0
  split at hm0
  · simp at hm0
  rename_i hcP
  obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm0
  have hne : P' ≠ [] := by rintro rfl; simp at hm2
  have hTmem : ∀ x ∈ T.sort (· ≥ ·), x ∈ freeSet P' m0 := fun x hx =>
    hT (Finset.mem_sort _ |>.mp hx)
  simp only [freeSet, Finset.mem_filter, Finset.mem_Ico] at hTmem
  refine ⟨hne, ⟨by rwa [dropLast_append_getLastD _ hne], hcP, sort_strict T,
    fun x hx => Nat.lt_of_succ_le (hTmem x hx).1.1, fun x hx => (hTmem x hx).1.2, hm2,
    fun x hx => (hTmem x hx).2, hm1⟩, hlen⟩

private theorem codeWord_mem (n : ℕ) (e : Σ _ : List ℕ, Σ _ : ℕ, Finset ℕ) (he : e ∈ codes n) :
    codeWord n e ∈ weakAscentAvoiders patterns n ∧ ¬ (codeWord n e).Pairwise (· ≤ ·) := by
  obtain ⟨hne, hgood, hlen⟩ := code_good n e he
  have hw : codeWord n e = e.1.dropLast ++ e.1.getLastD 0 ::
      tail (e.2.2.sort (· ≥ ·)) e.2.1 (n - e.1.length - e.2.2.card - 1) := by
    have h0 : codeWord n e = (e.1.dropLast ++ [e.1.getLastD 0]) ++
        tail (e.2.2.sort (· ≥ ·)) e.2.1 (n - e.1.length - e.2.2.card - 1) := by
      rw [dropLast_append_getLastD _ hne]; rfl
    rw [h0]
    simp
  obtain ⟨hweak, hav⟩ := good_word _ _ _ _ (n - e.1.length - e.2.2.card - 1) hgood
  rw [← hw] at hweak hav
  refine ⟨⟨?_, hweak, (avoid_iff _).mpr hav⟩, ?_⟩
  · rw [codeWord]
    simp only [tail, length_append, length_cons, length_replicate, Finset.length_sort]
    omega
  · rw [hw]
    intro hs
    have := (pairwise_cons.mp (pairwise_append.mp hs).2.1).1 e.2.1 (by simp [tail])
    exact absurd this (not_le.mpr hgood.m0c)

private theorem prefix_unique (P1 P2 r1 r2 : List ℕ) (c1 c2 : ℕ)
    (h1 : (P1 ++ [c1]).Pairwise (· ≤ ·)) (h2 : (P2 ++ [c2]).Pairwise (· ≤ ·))
    (hr1 : ∀ x ∈ r1, x < c1) (hr2 : ∀ x ∈ r2, x < c2)
    (h : P1 ++ [c1] ++ r1 = P2 ++ [c2] ++ r2) : P1 ++ [c1] = P2 ++ [c2] ∧ r1 = r2 := by
  rcases append_eq_append_iff.mp h with ⟨a, ha, hr⟩ | ⟨a, ha, hr⟩
  · cases a with
    | nil => simp_all
    | cons x a =>
      exfalso
      have hx : x < c1 := hr1 x (by simp [hr])
      rw [ha] at h2
      have := (pairwise_append.mp h2).2.2 c1 (by simp) x (by simp)
      omega
  · cases a with
    | nil => simp_all
    | cons x a =>
      exfalso
      have hx : x < c2 := hr2 x (by simp [hr])
      rw [ha] at h1
      have := (pairwise_append.mp h1).2.2 c2 (by simp) x (by simp)
      omega

private theorem tail_unique (T1 T2 : List ℕ) (a1 a2 k1 k2 : ℕ)
    (hl1 : ∀ x ∈ T1, a1 < x) (hl2 : ∀ x ∈ T2, a2 < x)
    (h : tail T1 a1 k1 = tail T2 a2 k2) : T1 = T2 ∧ a1 = a2 := by
  have key (T : List ℕ) (a k : ℕ) : (tail T a k).getLastD 0 = a := by
    rw [tail, ← replicate_succ, replicate_succ', ← append_assoc, getLastD_concat]
  have hlast : a1 = a2 := by
    have := congrArg (fun l => l.getLastD 0) h
    simpa only [key] using this
  subst hlast
  have hc := congrArg (fun l => l.count a1) h
  simp only [tail, count_append, count_cons_self, count_replicate_self] at hc
  have hz1 : T1.count a1 = 0 := count_eq_zero.mpr fun hx => by have := hl1 a1 hx; omega
  have hz2 : T2.count a1 = 0 := count_eq_zero.mpr fun hx => by have := hl2 a1 hx; omega
  rw [hz1, hz2] at hc
  have hk : k1 = k2 := by omega
  subst hk
  exact ⟨append_cancel_right h, rfl⟩

private theorem codeWord_injOn (n : ℕ) : Set.InjOn (codeWord n) (codes n) := by
  intro e he f hf hef
  obtain ⟨hne1, hg1, -⟩ := code_good n e he
  obtain ⟨hne2, hg2, -⟩ := code_good n f hf
  have hr (g : Σ _ : List ℕ, Σ _ : ℕ, Finset ℕ) (hg : Good g.1.dropLast (g.1.getLastD 0)
      (g.2.2.sort (· ≥ ·)) g.2.1) (k : ℕ) : ∀ x ∈ tail (g.2.2.sort (· ≥ ·)) g.2.1 k,
      x < g.1.getLastD 0 := by
    intro x hx
    simp only [tail, mem_append, mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hg.highT x hx
    · exact hg.m0c
    · exact (eq_of_mem_replicate hx) ▸ hg.m0c
  have hw (g : Σ _ : List ℕ, Σ _ : ℕ, Finset ℕ) (hg : g.1 ≠ []) : codeWord n g =
      g.1.dropLast ++ [g.1.getLastD 0] ++
        tail (g.2.2.sort (· ≥ ·)) g.2.1 (n - g.1.length - g.2.2.card - 1) := by
    rw [dropLast_append_getLastD _ hg]; rfl
  have h := hef
  rw [hw e hne1, hw f hne2] at h
  obtain ⟨hP, hT⟩ := prefix_unique _ _ _ _ _ _ hg1.inc.1 hg2.inc.1 (hr e hg1 _) (hr f hg2 _) h
  rw [dropLast_append_getLastD _ hne1, dropLast_append_getLastD _ hne2] at hP
  obtain ⟨hT', hm⟩ := tail_unique _ _ _ _ _ _ hg1.lowT hg2.lowT hT
  obtain ⟨P', m0, T⟩ := e
  obtain ⟨Q', m1, T2⟩ := f
  simp only at hP hm hT'
  subst hP hm
  have : T = T2 := by
    rw [← Finset.sort_toFinset (s := T) (r := (· ≥ ·)), hT', Finset.sort_toFinset]
  subst this
  rfl

private theorem avoiders_eq (n : ℕ) :
    weakAscentAvoiders patterns n = ↑(incW n ∪ (codes n).image (codeWord n)) := by
  ext w
  simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe, Set.mem_image]
  constructor
  · rintro ⟨hlen, hweak, hav⟩
    by_cases hs : w.Pairwise (· ≤ ·)
    · exact Or.inl ((mem_incW n w).mpr ⟨hlen, (isWeakAscentSeq_iff_of_sorted w hs).mp hweak⟩)
    · right
      obtain ⟨P, c, T, m0, k, rfl, hg⟩ :=
        structure_of_avoid w hweak ((avoid_iff w).mp hav) hs
      have hTnd : T.Nodup := hg.sortT.imp (fun h => (Nat.ne_of_lt h).symm)
      have hsort : T.toFinset.sort (· ≥ ·) = T :=
        (toFinset_sort _ hTnd).mpr (hg.sortT.imp le_of_lt)
      have hcard : T.toFinset.card = T.length := toFinset_card_of_nodup hTnd
      simp only [tail, length_append, length_cons, length_replicate] at hlen
      refine ⟨⟨P ++ [c], m0, T.toFinset⟩, ?_, ?_⟩
      · simp only [codes, Finset.mem_sigma, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨P.length + 1, by omega, (mem_incW _ _).mpr ⟨by simp, hg.inc⟩⟩, ?_, ?_, ?_⟩
        · simp only [mset, dropLast_concat, getLastD_concat, ite_eq_right hg.cP]
          exact Finset.mem_Ico.mpr ⟨hg.rep, hg.m0c⟩
        · intro x hx
          have hx' := mem_toFinset.mp hx
          simp only [freeSet, dropLast_concat, getLastD_concat, Finset.mem_filter,
            Finset.mem_Ico]
          exact ⟨⟨hg.lowT x hx', hg.highT x hx'⟩, hg.disj x hx'⟩
        · simp only [length_append, length_singleton, hcard]; omega
      · have hk : n - (P.length + 1) - T.length - 1 = k := by omega
        simp only [codeWord, hsort, hcard, length_append, length_singleton, hk, tail]
        simp
  · rintro (h | ⟨e, he, rfl⟩)
    · obtain ⟨hlen, hinc⟩ := (mem_incW n w).mp h
      refine ⟨hlen, (isWeakAscentSeq_iff_of_sorted w hinc.1).mpr hinc, (avoid_iff w).mpr ?_⟩
      intro a b c hs hbad
      have := hinc.1.sublist hs
      simp only [pairwise_cons, mem_cons, forall_eq_or_imp] at this
      simp only [Bad] at hbad
      omega
    · exact (codeWord_mem n e he).1

private theorem card_avoiders (n : ℕ) :
    (weakAscentAvoiders patterns n).ncard = (incW n).card + (codes n).card := by
  rw [avoiders_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_image_of_injOn (codeWord_injOn n)]
  refine Finset.disjoint_left.mpr fun w hw hw' => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw'
  exact (codeWord_mem n e he).2 ((mem_incW n _).mp hw).2.1

private theorem card_small_subsets (S : Finset ℕ) (L : ℕ) :
    (S.powerset.filter fun T => T.card < L).card = ∑ ℓ ∈ Finset.range L, S.card.choose ℓ := by
  have hset : S.powerset.filter (fun T => T.card < L) =
      (Finset.range L).biUnion fun ℓ => S.powersetCard ℓ := by
    ext T
    simp [Finset.mem_powersetCard, and_comm]
  rw [hset, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun T hi hj => hij ?_
    rw [← (Finset.mem_powersetCard.mp hi).2, (Finset.mem_powersetCard.mp hj).2]

private theorem one_add_X_pow (f : ℕ) :
    (1 + PowerSeries.X : PowerSeries ℚ) ^ f = ((1 + Polynomial.X) ^ f : Polynomial ℚ) := by
  simp [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]

private theorem sum_coeff_X_mul (f L : ℕ) :
    ∑ j ∈ Finset.range (L + 1), PowerSeries.coeff j
      (PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℚ) ^ f) =
      ∑ ℓ ∈ Finset.range L, (f.choose ℓ : ℚ) := by
  rw [Finset.sum_range_succ']
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, add_zero, one_add_X_pow,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private theorem card_codes (n : ℕ) :
    ((codes n).card : ℚ) = ∑ m ∈ Finset.range n, ∑ P ∈ incW m,
      ∑ j ∈ Finset.range (n - m + 1), PowerSeries.coeff j (U P - 1) := by
  rw [codes, Finset.card_sigma, Finset.sum_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hlen, hinc⟩ := (mem_incW m P).mp hP
    rw [Finset.card_sigma]
    push_cast
    have hcard (m0 : ℕ) : ((freeSet P m0).powerset.filter
        (fun T => P.length + T.card + 1 ≤ n)).card =
        ∑ ℓ ∈ Finset.range (n - m), (freeCount P.dropLast (m0 + 1) (P.getLastD 0)).choose ℓ := by
      rw [show freeCount P.dropLast (m0 + 1) (P.getLastD 0) = (freeSet P m0).card from rfl,
        ← card_small_subsets]
      congr 1
      refine Finset.filter_congr fun T _ => ?_
      omega
    simp only [hcard]
    push_cast
    rcases eq_or_ne P [] with rfl | hne
    · simp [mset, U, Uf]
    have hU : U P - 1 = tau P.dropLast (P.getLastD 0) := by
      have h := U_eq P.dropLast (P.getLastD 0) (by rwa [dropLast_append_getLastD _ hne])
      rw [dropLast_append_getLastD _ hne] at h
      rw [h]; ring
    rw [hU, tau, mset]
    split
    · simp
    · simp only [map_sum]
      rw [Finset.sum_comm (s := Finset.range (n - m + 1))]
      refine Finset.sum_congr rfl fun m0 _ => ?_
      rw [sum_coeff_X_mul]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun P hi hj => hij ?_
    rw [← ((mem_incW i P).mp hi).1, ((mem_incW j P).mp hj).1]

private theorem count_eq (n : ℕ) :
    ((weakAscentAvoiders patterns n).ncard : ℚ) = (incW n).card +
      ∑ m ∈ Finset.range n, ∑ P ∈ incW m,
        ∑ j ∈ Finset.range (n - m + 1), PowerSeries.coeff j (U P - 1) := by
  rw [card_avoiders]
  push_cast
  rw [card_codes]

/-! ### Recursions over the slack -/

private theorem Uf_const : ∀ l : List ℕ, PowerSeries.constantCoeff (Uf l) = 1
  | [] => by simp [Uf]
  | [_] => by simp [Uf]
  | y :: a :: r => by
    rw [Uf]
    split
    · simp
    · simp [Uf_const (a :: r)]

private theorem coeff_zero_U_sub_one (P : List ℕ) : PowerSeries.coeff 0 (U P - 1) = 0 := by
  simp [U, Uf_const]

private theorem incW_one : incW 1 = {[0]} := by
  simp [incW]

private theorem slack_lt (m : ℕ) (hm : 1 ≤ m) (P : List ℕ) (hP : P ∈ incW m) : slack P < m := by
  obtain ⟨hlen, -⟩ := (mem_incW m P).mp hP
  rw [slack, hlen]
  omega

private theorem last_le (m : ℕ) (hm : 1 ≤ m) (P : List ℕ) (hP : P ∈ incW m) :
    P.getLastD 0 ≤ m - 1 := by
  obtain ⟨hlen, hinc⟩ := (mem_incW m P).mp hP
  have hne : P ≠ [] := by rintro rfl; simp at hlen; omega
  obtain ⟨L, b, rfl⟩ := (eq_nil_or_concat P).resolve_left hne
  simp only [concat_eq_append] at hlen hinc ⊢
  have := ((isInc_append_singleton L b).mp hinc).2.2
  simp at hlen
  rw [getLastD_concat]
  omega

/-- Summing over the words of length `m + 1` with slack `h'` by their last letter. -/
private theorem sum_slack_succ {R : Type*} [AddCommMonoid R] (m h' : ℕ) (hm : 1 ≤ m)
    (g : List ℕ → R) :
    ∑ P ∈ (incW (m + 1)).filter (fun P => slack P = h'), g P =
      ∑ P ∈ incW m, if h' ≤ slack P + 1 then g (P ++ [m - h']) else 0 := by
  rw [Finset.sum_filter, sum_incW_succ]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hlast := last_le m hm P hP
  have hlen := ((mem_incW m P).mp hP).1
  have hslack : slack P = m - 1 - P.getLastD 0 := by rw [slack, hlen]
  have hs (y : ℕ) : slack (P ++ [y]) = m - y := by
    simp [slack, hlen]
  simp only [hs]
  by_cases hh : h' ≤ m
  · rw [Finset.sum_congr rfl (g := fun y => if y = m - h' then g (P ++ [y]) else 0)]
    · rw [Finset.sum_ite_eq']
      congr 1
      simp only [Finset.mem_Icc, eq_iff_iff]
      omega
    · intro y hy
      have := (Finset.mem_Icc.mp hy).2
      congr 1
      simp only [eq_iff_iff]
      omega
  · rw [Finset.sum_eq_zero, ite_eq_right]
    · omega
    · intro y hy
      rw [ite_eq_right]
      omega

private def Ncount (m h : ℕ) : ℕ := ((incW m).filter fun P => slack P = h).card

private noncomputable def Psum (m h : ℕ) : PowerSeries ℚ :=
  ∑ P ∈ (incW m).filter (fun P => slack P = h), U P

private theorem fiber_sum {R : Type*} [AddCommMonoid R] (m M : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M)
    (f : List ℕ → R) :
    ∑ h ∈ Finset.range M, ∑ P ∈ (incW m).filter (fun P => slack P = h), f P =
      ∑ P ∈ incW m, f P :=
  Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_range.mpr
    ((slack_lt m hm P hP).trans_le hmM)) f

private theorem Ncount_succ (m h' M : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M) :
    Ncount (m + 1) h' = ∑ h ∈ Finset.range M, if h' ≤ h + 1 then Ncount m h else 0 := by
  have h1 := sum_slack_succ (R := ℕ) m h' hm fun _ => 1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
  rw [Ncount, h1, ← fiber_sum m M hm hmM]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]]
  split <;> simp [Ncount]

private theorem Psum_succ (m h' M : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M) :
    Psum (m + 1) h' = ∑ h ∈ Finset.range M,
      ((if h' = h + 1 then (Ncount m h : PowerSeries ℚ) else 0) +
        if h' ≤ h then (1 + PowerSeries.X) ^ (h - h') *
          (Psum m h + PowerSeries.X * (Ncount m h : PowerSeries ℚ)) else 0) := by
  rw [Psum, sum_slack_succ m h' hm, ← fiber_sum m M hm hmM]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Psum, Ncount]
  have hterm : ∀ P ∈ (incW m).filter (fun P => slack P = h),
      (if h' ≤ slack P + 1 then U (P ++ [m - h']) else 0) =
        (if h' = h + 1 then 1 else 0) +
          (if h' ≤ h then (1 + PowerSeries.X) ^ (h - h') * (U P + PowerSeries.X) else 0) := by
    intro P hP
    obtain ⟨hP, hsl⟩ := Finset.mem_filter.mp hP
    have hlast := last_le m hm P hP
    have hlen := ((mem_incW m P).mp hP).1
    have hne : P ≠ [] := by rintro rfl; simp at hlen; omega
    rw [hsl]
    rw [slack, hlen] at hsl
    rw [U_append P hne]
    by_cases h1 : h' = h + 1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega)]
      simp
    · by_cases h2 : h' ≤ h
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_left h2,
          zero_add]
        congr 2
        omega
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]
        simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · split <;> simp
  · split
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    · simp

/-! ### The Catalan series and the generating functions of the fibres -/

private noncomputable def Cs : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries

private noncomputable def tt : PowerSeries ℚ := PowerSeries.X * Cs

private theorem X_eq_tt : (PowerSeries.X : PowerSeries ℚ) = tt - tt ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] at h
  change Cs ^ 2 * PowerSeries.X + 1 = Cs at h
  rw [tt]
  linear_combination PowerSeries.X * h

private theorem X_pow_dvd_tt_pow (k : ℕ) : (PowerSeries.X : PowerSeries ℚ) ^ k ∣ tt ^ k :=
  ⟨Cs ^ k, by rw [tt, mul_pow]⟩

private theorem constantCoeff_tt : PowerSeries.constantCoeff tt = 0 := by
  simp [tt]

private noncomputable def ψ : PowerSeries ℚ := (1 - tt) * (1 - tt - tt ^ 2)⁻¹

private noncomputable def ρ : PowerSeries ℚ := (1 - (1 + PowerSeries.X) * tt)⁻¹

private theorem ψ_mul : ψ * (1 - tt - tt ^ 2) = 1 - tt := by
  rw [ψ, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [constantCoeff_tt]), mul_one]

private theorem ρ_mul : ρ * (1 - (1 + PowerSeries.X) * tt) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [constantCoeff_tt])

private theorem key_identity :
    PowerSeries.X + PowerSeries.X * tt * (ψ + PowerSeries.X) * ρ = tt * ψ := by
  have hne : (1 - (1 + PowerSeries.X) * tt) * (1 - tt - tt ^ 2) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp [constantCoeff_tt] at this
  apply mul_right_cancel₀ hne
  have hX := X_eq_tt
  have hψ := ψ_mul
  have hρ := ρ_mul
  generalize (PowerSeries.X : PowerSeries ℚ) = X at *
  subst hX
  linear_combination (-(tt * (1 - (1 + (tt - tt ^ 2)) * tt)) + (tt - tt ^ 2) * tt) * hψ +
    (tt - tt ^ 2) * tt * (ψ + (tt - tt ^ 2)) * (1 - tt - tt ^ 2) * hρ

private noncomputable def NN (h M : ℕ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.Ico 1 M, PowerSeries.X ^ m * (Ncount m h : PowerSeries ℚ)

private noncomputable def PP (h M : ℕ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.Ico 1 M, PowerSeries.X ^ m * Psum m h

private theorem Ncount_one (h : ℕ) : Ncount 1 h = if h = 0 then 1 else 0 := by
  rw [Ncount, incW_one]
  by_cases hh : h = 0 <;> simp [slack, hh, Finset.filter_singleton, eq_comm]

private theorem Psum_one (h : ℕ) : Psum 1 h = if h = 0 then 1 else 0 := by
  rw [Psum, incW_one]
  by_cases hh : h = 0 <;> simp [slack, hh, Finset.filter_singleton, eq_comm, U, Uf]

private theorem sum_Ico_succ_shift (M : ℕ) (hM : 1 ≤ M) (f : ℕ → PowerSeries ℚ) :
    ∑ m ∈ Finset.Ico 1 (M + 1), f m = f 1 + ∑ m ∈ Finset.Ico 1 M, f (m + 1) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_Ico_add']

private theorem NN_succ (h' M : ℕ) (hM : 1 ≤ M) :
    NN h' (M + 1) = PowerSeries.X * (if h' = 0 then 1 else 0) + PowerSeries.X *
      ∑ h ∈ Finset.range M, (if h' ≤ h + 1 then 1 else 0) * NN h M := by
  rw [NN, sum_Ico_succ_shift M hM, Ncount_one, pow_one]
  congr 1
  · split <;> simp
  · have hrec : ∀ m ∈ Finset.Ico 1 M,
        PowerSeries.X ^ (m + 1) * (Ncount (m + 1) h' : PowerSeries ℚ) =
          ∑ h ∈ Finset.range M, PowerSeries.X * ((if h' ≤ h + 1 then 1 else 0) *
            (PowerSeries.X ^ m * (Ncount m h : PowerSeries ℚ))) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
      rw [Ncount_succ m h' M hm1 hm2.le]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      split <;> ring
    rw [Finset.sum_congr rfl hrec, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [NN, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem PP_succ (h' M : ℕ) (hM : 1 ≤ M) :
    PP h' (M + 1) = PowerSeries.X * (if h' = 0 then 1 else 0) + PowerSeries.X *
      ∑ h ∈ Finset.range M, ((if h' = h + 1 then 1 else 0) * NN h M +
        (if h' ≤ h then 1 else 0) * (1 + PowerSeries.X) ^ (h - h') *
          (PP h M + PowerSeries.X * NN h M)) := by
  rw [PP, sum_Ico_succ_shift M hM, Psum_one, pow_one]
  congr 1
  have hrec : ∀ m ∈ Finset.Ico 1 M, PowerSeries.X ^ (m + 1) * Psum (m + 1) h' =
      ∑ h ∈ Finset.range M, PowerSeries.X * ((if h' = h + 1 then 1 else 0) *
        (PowerSeries.X ^ m * (Ncount m h : PowerSeries ℚ)) +
        (if h' ≤ h then 1 else 0) * (1 + PowerSeries.X) ^ (h - h') *
          (PowerSeries.X ^ m * Psum m h + PowerSeries.X *
            (PowerSeries.X ^ m * (Ncount m h : PowerSeries ℚ)))) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    rw [Psum_succ m h' M hm1 hm2.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    split <;> split <;> ring
  rw [Finset.sum_congr rfl hrec, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [NN, PP, ← Finset.mul_sum]
  congr 1
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

private noncomputable def EgN (h' M : ℕ) : PowerSeries ℚ :=
  PowerSeries.X * (if h' = 0 then 1 else 0) + PowerSeries.X *
    ∑ h ∈ Finset.range M, (if h' ≤ h + 1 then 1 else 0) * tt ^ (h + 1)

private noncomputable def EgP (h' M : ℕ) : PowerSeries ℚ :=
  PowerSeries.X * (if h' = 0 then 1 else 0) + PowerSeries.X *
    ∑ h ∈ Finset.range M, ((if h' = h + 1 then 1 else 0) * tt ^ (h + 1) +
      (if h' ≤ h then 1 else 0) * (1 + PowerSeries.X) ^ (h - h') *
        (tt ^ (h + 1) * ψ + PowerSeries.X * tt ^ (h + 1)))

private theorem EgN_eq (h' M : ℕ) :
    EgN h' M = if h' ≤ M + 1 then tt ^ (h' + 1) - tt ^ (M + 2) else 0 := by
  induction M with
  | zero =>
    rw [EgN]
    rcases h' with _ | _ | h'
    · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      rw [X_eq_tt]; simp
    · simp
    · simp
  | succ M ih =>
    have hs : EgN h' (M + 1) = EgN h' M +
        PowerSeries.X * ((if h' ≤ M + 1 then 1 else 0) * tt ^ (M + 1)) := by
      rw [EgN, EgN, Finset.sum_range_succ]; ring
    rw [hs, ih]
    split_ifs <;> first
      | (exfalso; omega)
      | ring1
      | (obtain rfl : h' = M + 2 := by omega
         ring1)
      | (rw [X_eq_tt]; ring1)

private theorem EgP_eq (h' M : ℕ) (hM : h' ≤ M) :
    EgP h' M = tt ^ (h' + 1) * ψ - PowerSeries.X * (ψ + PowerSeries.X) *
      (1 + PowerSeries.X) ^ (M - h') * tt ^ (M + 1) * ρ := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hsum : ∑ h ∈ Finset.range h', ((if h' = h + 1 then 1 else 0) * tt ^ (h + 1) +
        (if h' ≤ h then 1 else 0) * (1 + PowerSeries.X) ^ (h - h') *
          (tt ^ (h + 1) * ψ + PowerSeries.X * tt ^ (h + 1))) =
        if h' = 0 then 0 else tt ^ h' := by
      rcases h' with _ | k
      · simp
      · rw [Finset.sum_range_succ, Finset.sum_eq_zero]
        · simp
        · intro h hh
          have := Finset.mem_range.mp hh
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
    rw [EgP, hsum, Nat.sub_self, pow_zero]
    have hk := key_identity
    split
    · subst h'
      simp only [zero_add, pow_one, mul_one, mul_zero, add_zero]
      linear_combination hk
    · linear_combination tt ^ h' * hk
  | succ M hM ih =>
    have hs : EgP h' (M + 1) = EgP h' M + PowerSeries.X *
        ((1 + PowerSeries.X) ^ (M - h') * (tt ^ (M + 1) * ψ + PowerSeries.X * tt ^ (M + 1))) := by
      have e1 : (if h' = M + 1 then (1 : PowerSeries ℚ) else 0) = 0 := ite_eq_right (by omega)
      have e2 : (if h' ≤ M then (1 : PowerSeries ℚ) else 0) = 1 := ite_eq_left hM
      rw [EgP, EgP, Finset.sum_range_succ, e1, e2]
      ring
    rw [hs, ih, show M + 1 - h' = M - h' + 1 by omega, pow_succ, pow_succ tt (M + 1)]
    linear_combination (-(PowerSeries.X * (ψ + PowerSeries.X) * (1 + PowerSeries.X) ^ (M - h') *
      tt ^ (M + 1))) * ρ_mul

private theorem EgP_eq_zero (h' M : ℕ) (hM : M < h') : EgP h' M = 0 := by
  rw [EgP, ite_eq_right (by omega), Finset.sum_eq_zero]
  · ring
  · intro h hh
    have := Finset.mem_range.mp hh
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

private theorem X_pow_dvd_tt_pow_of_le {M k : ℕ} (h : M ≤ k) :
    (PowerSeries.X : PowerSeries ℚ) ^ M ∣ tt ^ k :=
  (pow_dvd_pow _ h).trans (X_pow_dvd_tt_pow k)

private theorem congruences (M : ℕ) (hM : 1 ≤ M) (h : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) ^ M ∣ NN h M - tt ^ (h + 1) ∧
      (PowerSeries.X : PowerSeries ℚ) ^ M ∣ PP h M - tt ^ (h + 1) * ψ := by
  induction M, hM using Nat.le_induction generalizing h with
  | base =>
    simp only [NN, PP, Finset.Ico_self, Finset.sum_empty, zero_sub, dvd_neg]
    exact ⟨X_pow_dvd_tt_pow_of_le (by omega), (X_pow_dvd_tt_pow_of_le (by omega)).mul_right _⟩
  | succ M hM ih =>
    rw [pow_succ']
    constructor
    · have e : NN h (M + 1) - tt ^ (h + 1) = PowerSeries.X * ∑ k ∈ Finset.range M,
          (if h ≤ k + 1 then 1 else 0) * (NN k M - tt ^ (k + 1)) +
          (EgN h M - tt ^ (h + 1)) := by
        rw [NN_succ h M hM, EgN]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [e]
      refine dvd_add (mul_dvd_mul_left _ (Finset.dvd_sum fun k _ =>
        (ih k).1.mul_left _)) ?_
      rw [EgN_eq, ← pow_succ']
      split
      · rw [sub_sub_cancel_left, dvd_neg]
        exact X_pow_dvd_tt_pow_of_le (by omega)
      · rw [zero_sub, dvd_neg]
        exact X_pow_dvd_tt_pow_of_le (by omega)
    · have e : PP h (M + 1) - tt ^ (h + 1) * ψ = PowerSeries.X * ∑ k ∈ Finset.range M,
          ((if h = k + 1 then 1 else 0) * (NN k M - tt ^ (k + 1)) +
            (if h ≤ k then 1 else 0) * (1 + PowerSeries.X) ^ (k - h) *
              ((PP k M - tt ^ (k + 1) * ψ) + PowerSeries.X * (NN k M - tt ^ (k + 1)))) +
          (EgP h M - tt ^ (h + 1) * ψ) := by
        rw [PP_succ h M hM, EgP]
        have hsum : ∑ k ∈ Finset.range M,
            ((if h = k + 1 then 1 else 0) * (NN k M - tt ^ (k + 1)) +
              (if h ≤ k then 1 else 0) * (1 + PowerSeries.X) ^ (k - h) *
                ((PP k M - tt ^ (k + 1) * ψ) + PowerSeries.X * (NN k M - tt ^ (k + 1)))) =
            ∑ k ∈ Finset.range M, ((if h = k + 1 then 1 else 0) * NN k M +
              (if h ≤ k then 1 else 0) * (1 + PowerSeries.X) ^ (k - h) *
                (PP k M + PowerSeries.X * NN k M)) -
            ∑ k ∈ Finset.range M, ((if h = k + 1 then 1 else 0) * tt ^ (k + 1) +
              (if h ≤ k then 1 else 0) * (1 + PowerSeries.X) ^ (k - h) *
                (tt ^ (k + 1) * ψ + PowerSeries.X * tt ^ (k + 1))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hsum]
        ring
      rw [e]
      refine dvd_add (mul_dvd_mul_left _ (Finset.dvd_sum fun k _ => dvd_add
        ((ih k).1.mul_left _) (dvd_mul_of_dvd_right (dvd_add (ih k).2
          ((ih k).1.mul_left _)) _))) ?_
      rw [← pow_succ']
      by_cases hh : h ≤ M
      · rw [EgP_eq h M hh, sub_sub_cancel_left, dvd_neg]
        refine Dvd.intro (PowerSeries.X * Cs ^ (M + 1) * (ψ + PowerSeries.X) *
          (1 + PowerSeries.X) ^ (M - h) * ρ) ?_
        rw [tt, mul_pow]
        ring
      · rw [EgP_eq_zero h M (by omega), zero_sub, dvd_neg]
        exact (X_pow_dvd_tt_pow_of_le (by omega)).mul_right _

/-! ### Assembling the generating function -/

private theorem coeff_X_pow_mul_natCast (n m k : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ m * (k : PowerSeries ℚ)) =
      if n = m then (k : ℚ) else 0 := by
  rw [← map_natCast (PowerSeries.C (R := ℚ)), PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
  split_ifs <;> first | rfl | omega

private theorem sum_NN (M : ℕ) :
    ∑ h ∈ Finset.range M, NN h M =
      ∑ m ∈ Finset.Ico 1 M, PowerSeries.X ^ m * ((incW m).card : PowerSeries ℚ) := by
  simp only [NN]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
  rw [← Finset.mul_sum]
  congr 1
  have := fiber_sum (R := PowerSeries ℚ) m M hm1 hm2.le fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  simpa [Ncount] using this

private theorem sum_PP_sub_NN (M : ℕ) :
    ∑ h ∈ Finset.range M, (PP h M - NN h M) =
      ∑ m ∈ Finset.Ico 1 M, PowerSeries.X ^ m * ∑ P ∈ incW m, (U P - 1) := by
  simp only [NN, PP, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
  rw [← Finset.mul_sum]
  congr 1
  rw [← fiber_sum m M hm1 hm2.le]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Psum, Ncount, Finset.sum_sub_distrib]
  simp

private theorem coeff_first (n M : ℕ) (hn : n < M) :
    PowerSeries.coeff n ((1 : PowerSeries ℚ) + ∑ m ∈ Finset.Ico 1 M,
      PowerSeries.X ^ m * ((incW m).card : PowerSeries ℚ)) = ((incW n).card : ℚ) := by
  rw [map_add, map_sum]
  simp only [coeff_X_pow_mul_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [Finset.sum_eq_zero (fun m hm => by
      rw [ite_eq_right]; have := (Finset.mem_Ico.mp hm).1; omega)]
    simp [incW]
  · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨hpos, hn⟩), PowerSeries.coeff_one,
      ite_eq_right (by omega), zero_add]

private theorem coeff_mul_mk_one (B : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (B * PowerSeries.mk 1) =
      ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j B := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i B *
      PowerSeries.coeff j (PowerSeries.mk 1))]
  simp

private theorem coeff_second (n M : ℕ) (hn : n < M) :
    PowerSeries.coeff n ((∑ m ∈ Finset.Ico 1 M, PowerSeries.X ^ m * ∑ P ∈ incW m, (U P - 1)) *
      PowerSeries.mk 1) = ∑ m ∈ Finset.range n, ∑ P ∈ incW m,
        ∑ j ∈ Finset.range (n - m + 1), PowerSeries.coeff j (U P - 1) := by
  set H : ℕ → ℚ := fun m => ∑ P ∈ incW m,
    ∑ j ∈ Finset.range (n - m + 1), PowerSeries.coeff j (U P - 1) with hH
  have hterm (m : ℕ) : PowerSeries.coeff n (PowerSeries.X ^ m * (∑ P ∈ incW m, (U P - 1)) *
      PowerSeries.mk 1) = if m ≤ n then H m else 0 := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul', coeff_mul_mk_one]
    split
    · simp only [hH, map_sum]
      rw [Finset.sum_comm]
    · rfl
  have hH0 : H 0 = 0 := by simp [hH, incW, U, Uf]
  have hHn : H n = 0 := by simp [hH, U, Uf_const]
  rw [Finset.sum_mul, map_sum, Finset.sum_congr rfl fun m _ => hterm m]
  change _ = ∑ m ∈ Finset.range n, H m
  rw [← Finset.sum_filter]
  have hf : (Finset.Ico 1 M).filter (· ≤ n) = Finset.Ico 1 (n + 1) := by
    ext m; simp; omega
  rw [hf]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [Finset.sum_Ico_succ_top (by omega), hHn, add_zero, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hpos, hH0, zero_add]

private noncomputable def γ : PowerSeries ℚ := (1 - tt)⁻¹

private theorem γ_mul : γ * (1 - tt) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [constantCoeff_tt])

private theorem mk_one_mul : PowerSeries.mk (1 : ℕ → ℚ) * (1 - PowerSeries.X) = 1 := by
  ext n
  rcases n with _ | n
  · simp [mul_sub]
  · simp [mul_sub, PowerSeries.coeff_succ_mul_X]

private theorem geom_tt (M : ℕ) :
    (∑ h ∈ Finset.range M, tt ^ (h + 1)) * (1 - tt) = tt - tt ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private theorem series_eq :
    PowerSeries.mk (fun n => ((weakAscentAvoiders patterns n).ncard : ℚ)) =
      1 + tt * γ + tt * γ * (ψ - 1) * PowerSeries.mk 1 := by
  set F := PowerSeries.mk (fun n => ((weakAscentAvoiders patterns n).ncard : ℚ))
  set Φ := 1 + tt * γ + tt * γ * (ψ - 1) * PowerSeries.mk 1
  have hdvd (M : ℕ) (hM : 1 ≤ M) : (PowerSeries.X : PowerSeries ℚ) ^ M ∣ F - Φ := by
    set S := ∑ h ∈ Finset.range M, tt ^ (h + 1)
    set E1 := 1 + ∑ h ∈ Finset.range M, NN h M +
      (∑ h ∈ Finset.range M, (PP h M - NN h M)) * PowerSeries.mk 1
    set E2 := 1 + S + S * (ψ - 1) * PowerSeries.mk 1
    have h1 : (PowerSeries.X : PowerSeries ℚ) ^ M ∣ F - E1 := by
      refine PowerSeries.X_pow_dvd_iff.mpr fun n hn => ?_
      rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk, count_eq]
      simp only [E1]
      rw [sum_NN, sum_PP_sub_NN, map_add, coeff_first n M hn, coeff_second n M hn]
    have h2 : (PowerSeries.X : PowerSeries ℚ) ^ M ∣ E1 - E2 := by
      have e : E1 - E2 = ∑ h ∈ Finset.range M, (NN h M - tt ^ (h + 1)) +
          (∑ h ∈ Finset.range M, ((PP h M - tt ^ (h + 1) * ψ) - (NN h M - tt ^ (h + 1)))) *
            PowerSeries.mk 1 := by
        simp only [E1, E2, S, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      rw [e]
      exact dvd_add (Finset.dvd_sum fun h _ => (congruences M hM h).1)
        (dvd_mul_of_dvd_left (Finset.dvd_sum fun h _ =>
          dvd_sub (congruences M hM h).2 (congruences M hM h).1) _)
    have h3 : (PowerSeries.X : PowerSeries ℚ) ^ M ∣ E2 - Φ := by
      have hS : S - tt * γ = -(tt ^ (M + 1) * γ) := by
        have hg := γ_mul
        have hs := geom_tt M
        linear_combination (-S) * hg + γ * hs
      have e : E2 - Φ = (S - tt * γ) * (1 + (ψ - 1) * PowerSeries.mk 1) := by
        simp only [E2, Φ]; ring
      rw [e, hS, neg_mul, dvd_neg]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (X_pow_dvd_tt_pow_of_le (by omega)) _) _
    have := dvd_add (dvd_add h1 h2) h3
    simpa using this
  ext n
  have := PowerSeries.X_pow_dvd_iff.mp (hdvd (n + 1) (by omega)) n (by omega)
  rwa [map_sub, sub_eq_zero] at this

private theorem sqrt_eq (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * PowerSeries.X)
    (hS0 : PowerSeries.constantCoeff S = 1) : S = 1 - 2 * tt := by
  have hne : S + (1 - 2 * tt) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp [hS0, constantCoeff_tt] at this
  have hprod : (S - (1 - 2 * tt)) * (S + (1 - 2 * tt)) = 0 := by
    have hX := X_eq_tt
    linear_combination hS - 4 * hX
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

end weakAscent_class211_generatingFunction

@[expose] public section

open weakAscent_class211_generatingFunction in
/-- **Generating function for weak ascent sequences avoiding 101, 102, 110 and 201.** Let $a_n$
be the number of weak ascent sequences of length $n$ that avoid each of the patterns $101$,
$102$, $110$ and $201$, and let $F = \sum_{n \ge 0} a_n X^n$ in $\mathbb{Q}[[X]]$. For every
power series $S \in \mathbb{Q}[[X]]$ with $S^2 = 1 - 4X$ and constant term $1$,
$$F \cdot 2(1 - X)(1 - 4X - X^2) = (2 - 3X - X^2) S - X - X^2.$$

Such an $S$ is the power series $\sqrt{1 - 4X}$, and $1 - X$ and $1 - 4X - X^2$ are invertible,
so this is the formula
$F = \frac{(2 - 3X - X^2)\sqrt{1 - 4X} - X - X^2}{2(1 - X)(1 - 4X - X^2)}$ with the denominator
cleared.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 12 (`integers-2025-A80-thm-12`). -/
public theorem weakAscent_class211_generatingFunction (S : PowerSeries ℚ)
    (hS : S ^ 2 = 1 - 4 * PowerSeries.X) (hS0 : PowerSeries.constantCoeff S = 1) :
    PowerSeries.mk (fun n : ℕ =>
        ((weakAscentAvoiders {[1, 0, 1], [1, 0, 2], [1, 1, 0], [2, 0, 1]} n).ncard : ℚ)) *
        (2 * (1 - PowerSeries.X) * (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2)) =
      (2 - 3 * PowerSeries.X - PowerSeries.X ^ 2) * S - PowerSeries.X - PowerSeries.X ^ 2 := by
  have hF := series_eq
  have hS' := sqrt_eq S hS hS0
  have hμ := mk_one_mul
  have hγ := γ_mul
  have hψ := ψ_mul
  have hX := X_eq_tt
  change PowerSeries.mk (fun n => ((weakAscentAvoiders patterns n).ncard : ℚ)) * _ = _
  generalize PowerSeries.mk (fun n => ((weakAscentAvoiders patterns n).ncard : ℚ)) = F at *
  generalize PowerSeries.mk (1 : ℕ → ℚ) = μ at *
  generalize (PowerSeries.X : PowerSeries ℚ) = X at *
  subst hX hF hS'
  linear_combination
    2 * (1 - 4 * (tt - tt ^ 2) - (tt - tt ^ 2) ^ 2) * tt * γ * (ψ - 1) * hμ +
      2 * (1 - 3 * tt + tt ^ 2) * tt * γ * hψ +
      2 * tt * (1 - 3 * tt + tt ^ 2) * (1 - tt + tt ^ 2 + tt ^ 3) * hγ

end

end MetaMathlibExt
