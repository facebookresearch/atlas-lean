/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.SuffixArraySearch
import CSLibExt.Bioinformatics.Indexing.MaximalRepeats
public import CSLibExt.Algorithms.Lean.StringMatching.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/-!
# Reverse LCP intervals in affix arrays

An affix link relates two suffix arrays: that of `s ++ [z]` and that of `s.reverse ++ [z]`.
Only the text reverses, not the terminator. For RNA one can order the four bases below `z`;
the proofs work for any linearly ordered alphabet and any fresh terminator.

An interval is indexed by **inclusive**, zero-based ranks. The existing `lcpArray` stores
at `k` the LCP of rows `k` and `k + 1`, and `saSearch` returns a half-open range. At an end
of the array we impose no outside comparison (equivalently, the missing LCP is `-1`).

The mathematical statements are taken from the ATLAS roadmap page on reverse LCP intervals.
The key distinction for a direction switch is that the new interval can have a longer label
than the reversed search word. The next extension uses the word, not that longer label.

## References

* [F. Meyer et al., *Structator: fast index-based search for RNA sequence-structure patterns*
  (Methods, Lemmas 1–2) (not read; unverified)][meyer2011structator]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.AffixArray

open Cslib.Algorithms.Lean.SuffixArray Cslib.Algorithms.Lean.StringMatching SuffixArraySearch

/-- Inclusive suffix-array ranks `lo` through `hi` with a proposed common-prefix depth. -/
@[ext] structure Interval where
  lo : ℕ
  hi : ℕ
  depth : ℕ
  deriving DecidableEq

variable {α : Type*} [LinearOrder α] {t u s w : List α} {z : α} {q r p : Interval}

/-- The suffix at rank `i` of the suffix array of `t`, for `i < t.length`. -/
def row (t : List α) (i : ℕ) : List α := suffix t ((suffixArray t).getD i 0)

/-- The length-`depth` prefix of the first suffix, common to the whole LCP interval. -/
def label (t : List α) (q : Interval) : List α := (row t q.lo).take q.depth

/-- An LCP interval in the suffix array of `t`: at least two rows, every internal LCP at
least `depth`, one attaining it, and each existing LCP across an endpoint strictly smaller. -/
structure IsLcp (t : List α) (q : Interval) : Prop where
  lt : q.lo < q.hi
  bound : q.hi < t.length
  left : ∀ k, k + 1 = q.lo → lcp (row t k) (row t (k + 1)) < q.depth
  right : q.hi + 1 < t.length → lcp (row t q.hi) (row t (q.hi + 1)) < q.depth
  inside : ∀ k, q.lo ≤ k → k < q.hi → q.depth ≤ lcp (row t k) (row t (k + 1))
  sharp : ∃ k, q.lo ≤ k ∧ k < q.hi ∧ lcp (row t k) (row t (k + 1)) = q.depth

/-- The affix-link criterion between tables on `t` and `u`: two LCP intervals of equal
width, the second at least as deep, its label starting with the reverse of the first. -/
structure IsReverse (t u : List α) (q r : Interval) : Prop where
  source : IsLcp t q
  target : IsLcp u r
  depth : q.depth ≤ r.depth
  starts : (label t q).reverse <+: label u r
  width : r.hi - r.lo = q.hi - q.lo

/-- Internal gaps use the zero-based LCP array of the suffix-array library. -/
theorem lcpArray_gap (t : List α) {k : ℕ} (hk : k + 1 < t.length) :
    (lcpArray t).getD k 0 = lcp (row t k) (row t (k + 1)) :=
  getD_adjLcp_eq_lcp t (suffixArray t) k (by rwa [suffixArray_length])

private theorem common_le {x y : List α} (hx : w <+: x) (hy : w <+: y) :
    w.length ≤ lcp x y := by
  apply le_lcp_iff.mpr
  exact ⟨le_min hx.length_le hy.length_le,
    (List.prefix_iff_eq_take.mp hx).symm.trans (List.prefix_iff_eq_take.mp hy)⟩

private theorem transfer {x y : List α} (hx : w <+: x) (h : w.length ≤ lcp x y) :
    w <+: y :=
  List.prefix_iff_eq_take.mpr ((List.prefix_iff_eq_take.mp hx).trans (take_eq_of_le_lcp h))

/-- The label of an LCP interval has exactly the recorded depth. -/
theorem IsLcp.length_label (hq : IsLcp t q) : (label t q).length = q.depth := by
  rw [label, List.length_take, min_eq_left]
  exact (hq.inside _ le_rfl hq.lt).trans (lcp_le_left _ _)

private theorem IsLcp.starts (hq : IsLcp t q) {i : ℕ} (hl : q.lo ≤ i) (hh : i ≤ q.hi) :
    label t q <+: row t i := by
  induction i, hl using Nat.le_induction with
  | base => exact List.take_prefix _ _
  | succ i hi ih =>
    apply transfer (ih (by omega))
    rw [hq.length_label]
    exact hq.inside i hi hh

private theorem search_mem {i : ℕ} (hi : i < t.length) :
    (saSearch t w).1 ≤ i ∧ i < (saSearch t w).2 ↔ w <+: row t i :=
  saSearch_spec t w i hi

/-- Searching for the label in the suffix array finds exactly the rows of this interval. -/
theorem IsLcp.search (hq : IsLcp t q) : saSearch t (label t q) = (q.lo, q.hi + 1) := by
  have hl := hq.lt
  have hb := hq.bound
  have hlo := hq.starts le_rfl hl.le
  have hhi := hq.starts hl.le le_rfl
  have h₁ := (search_mem (hl.trans hb)).mpr hlo
  have h₂ := (search_mem hb).mpr hhi
  have h₃ := saSearch_bounds t (label t q)
  apply Prod.ext <;> dsimp only
  · by_contra h
    have hp : label t q <+: row t (q.lo - 1) := (search_mem (by omega)).mp (by omega)
    have hc := common_le hp hlo
    rw [hq.length_label] at hc
    have hleft := hq.left (q.lo - 1) (by omega)
    rw [show q.lo - 1 + 1 = q.lo by omega] at hleft
    exact (not_lt_of_ge hc) hleft
  · by_contra h
    have hp : label t q <+: row t (q.hi + 1) := (search_mem (by omega)).mp (by omega)
    have hc := common_le hhi hp
    rw [hq.length_label] at hc
    exact (not_lt_of_ge hc) (hq.right (by omega))

private theorem IsLcp.eq_of_bounds (hq : IsLcp t q) (hr : IsLcp t r)
    (hl : q.lo = r.lo) (hh : q.hi = r.hi) : q = r := by
  obtain ⟨k, hk, hk', ek⟩ := hq.sharp
  obtain ⟨j, hj, hj', ej⟩ := hr.sharp
  have := hr.inside k (by omega) (by omega)
  have := hq.inside j (by omega) (by omega)
  exact Interval.ext hl hh (by omega)

-- For a repeated word the minimum internal LCP determines the depth. Its outside LCPs
-- are already smaller than the word length: otherwise the search missed a neighbour.
private theorem interval_of_search {a b : ℕ} (hs : saSearch t w = (a, b + 1)) (hab : a < b) :
    ∃ q, IsLcp t q ∧ q.lo = a ∧ q.hi = b ∧ w.length ≤ q.depth ∧ w <+: label t q := by
  have hb : b < t.length := by
    have h := (saSearch_bounds t w).2
    rw [hs] at h
    exact h
  have spec (i : ℕ) (hi : i < t.length) : a ≤ i ∧ i < b + 1 ↔ w <+: row t i := by
    simpa only [hs] using (search_mem (w := w) hi)
  let f := fun k => lcp (row t k) (row t (k + 1))
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Ico a b) f
    ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk
  have hd : w.length ≤ f k := common_le ((spec k (by omega)).mp (by omega))
    ((spec (k + 1) (by omega)).mp (by omega))
  have ha := (spec a (by omega)).mp (by omega)
  refine ⟨⟨a, b, f k⟩, ⟨hab, hb, ?_, ?_, fun i hi hj => hmin i (Finset.mem_Ico.mpr ⟨hi, hj⟩),
    ⟨k, hak, hkb, rfl⟩⟩, rfl, rfl, hd, ?_⟩
  · change ∀ i, i + 1 = a → lcp (row t i) (row t (i + 1)) < f k
    intro i hi
    rw [hi, lcp_comm]
    by_contra! h
    have := (spec i (by omega)).mpr (transfer ha (hd.trans h))
    omega
  · change b + 1 < t.length → lcp (row t b) (row t (b + 1)) < f k
    intro hi
    by_contra! h
    have := (spec (b + 1) hi).mpr (transfer ((spec b hb).mp (by omega)) (hd.trans h))
    omega
  · simpa only [label, List.take_of_length_le hd] using ha.take (f k)

private theorem pos_lt {i : ℕ} (hi : i < t.length) : (suffixArray t).getD i 0 < t.length := by
  have h : i < (suffixArray t).length := by rwa [suffixArray_length]
  rw [← List.getElem_eq_getD (h := h)]
  exact mem_suffixArray_iff.mp (List.getElem_mem _)

private theorem pos_inj {i j : ℕ} (hi : i < t.length) (hj : j < t.length)
    (he : (suffixArray t).getD i 0 = (suffixArray t).getD j 0) : i = j := by
  rw [← List.getElem_eq_getD (h := show i < (suffixArray t).length by rwa [suffixArray_length]),
    ← List.getElem_eq_getD (h := show j < (suffixArray t).length by rwa [suffixArray_length])] at he
  exact (suffixArray_nodup t).getElem_inj_iff.mp he

-- A prefix containing the terminator determines its starting position uniquely.
private theorem IsLcp.fresh (hq : IsLcp (s ++ [z]) q) (hz : z ∉ s) : z ∉ label (s ++ [z]) q := by
  intro hmem
  let t := s ++ [z]
  have ends (i : ℕ) (hi : i < t.length) (hp : label t q <+: row t i) :
      (suffixArray t).getD i 0 + (label t q).length = t.length := by
    have hpos := pos_lt hi
    have he : (label t q).length = (row t i).length := by
      apply le_antisymm hp.length_le
      by_contra! h
      have hm : z ∈ (row t i).take (label t q).length := by
        rw [← List.prefix_iff_eq_take.mp hp]
        exact hmem
      simp only [row, suffix, t, List.length_drop, List.length_append, List.length_singleton]
        at h hpos
      simp only [row, suffix, t] at hm
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length
        (by rw [List.length_drop]; omega)] at hm
      exact hz (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    rw [he, row, suffix, List.length_drop]
    omega
  have hl := hq.lt
  have hb := hq.bound
  have h₁ := ends q.lo (hl.trans hb) (hq.starts le_rfl hl.le)
  have h₂ := ends q.hi hb (hq.starts hl.le le_rfl)
  exact hl.ne (pos_inj (hl.trans hb) hb (Nat.add_right_cancel (h₁.trans h₂.symm)))

omit [LinearOrder α] in
private theorem prefix_terminated {i : ℕ} (hi : i ≤ s.length) (hw : z ∉ w) :
    w <+: suffix (s ++ [z]) i ↔ MatchAt w s i := by
  rw [suffix, List.drop_append_of_le_length hi, matchAt_iff, and_iff_right hi]
  refine ⟨fun h => ?_, fun h => h.trans (List.prefix_append _ _)⟩
  have hlen : w.length ≤ (s.drop i).length := by
    by_contra! hlt
    have he := h.eq_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
    exact hw (by rw [he]; simp)
  rwa [List.prefix_iff_eq_take, ← List.take_append_of_le_length (l₂ := [z]) hlen,
    ← List.prefix_iff_eq_take]

private theorem search_count (s : List α) (hw : z ∉ w) :
    (saSearch (s ++ [z]) w).2 - (saSearch (s ++ [z]) w).1 = (occurrences w s).toFinset.card := by
  let t := s ++ [z]
  have bound {i : ℕ} (hi : i ∈ Finset.Ico (saSearch t w).1 (saSearch t w).2) : i < t.length :=
    lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (saSearch_bounds t w).2
  rw [← Nat.card_Ico]
  apply Finset.card_bij (fun i _ => (suffixArray t).getD i 0)
  · intro i hi
    have hp : (suffixArray t).getD i 0 ≤ s.length := by
      simpa only [t, List.length_append, List.length_singleton, Nat.lt_succ_iff] using
        pos_lt (bound hi)
    rw [List.mem_toFinset, mem_occurrences_iff, ← prefix_terminated hp hw]
    exact (search_mem (bound hi)).mp (Finset.mem_Ico.mp hi)
  · exact fun _ hi _ hj => pos_inj (bound hi) (bound hj)
  · intro j hj
    rw [List.mem_toFinset, mem_occurrences_iff] at hj
    obtain ⟨i, hi, he⟩ := exists_getD_suffixArray_eq (s := t) (p := j) (by
      simpa only [t, List.length_append, List.length_singleton, Nat.lt_succ_iff] using hj.1)
    refine ⟨i, Finset.mem_Ico.mpr ((search_mem (w := w) hi).mpr ?_), he⟩
    rw [row, he]
    exact (prefix_terminated hj.1 hw).mpr hj

omit [LinearOrder α] in
private theorem reverse_match {i : ℕ} (h : MatchAt w s i) :
    MatchAt w.reverse s.reverse (s.length - (i + w.length)) := by
  refine ⟨by rw [List.length_reverse]; omega, ?_⟩
  have hp := ((matchAt_iff_suffix_take w s i).mp h).2.reverse
  rwa [List.reverse_take] at hp

private theorem reverse_count (s w : List α) :
    (occurrences w.reverse s.reverse).toFinset.card = (occurrences w s).toFinset.card := by
  apply Finset.card_bij' (fun i _ => s.length - (i + w.length))
    (fun i _ => s.length - (i + w.length))
  · intro i hi
    rw [List.mem_toFinset, mem_occurrences_iff] at hi ⊢
    simpa only [List.reverse_reverse, List.length_reverse] using reverse_match hi
  · intro i hi
    rw [List.mem_toFinset, mem_occurrences_iff] at hi ⊢
    exact reverse_match hi
  · intro i hi
    rw [List.mem_toFinset, mem_occurrences_iff, matchAt_iff_suffix_take, List.length_reverse,
      List.length_reverse] at hi
    omega
  · intro i hi
    rw [List.mem_toFinset, mem_occurrences_iff, matchAt_iff_suffix_take] at hi
    omega

private theorem IsLcp.reverse_size (hq : IsLcp (s ++ [z]) q) (hz : z ∉ s) :
    let hits := saSearch (s.reverse ++ [z]) (label (s ++ [z]) q).reverse
    hits.2 - hits.1 = q.hi + 1 - q.lo := by
  have hw := hq.fresh hz
  dsimp only
  rw [search_count _ (by simpa using hw : z ∉ (label (s ++ [z]) q).reverse),
    reverse_count, ← search_count s hw, hq.search]

/-- A direction switch gives exactly the row range for the reversed word, even if the new
interval is deeper. The terminator `z` is absent from the underlying text `s`. -/
theorem IsReverse.search (h : IsReverse (s ++ [z]) (s.reverse ++ [z]) q r) (hz : z ∉ s) :
    saSearch (s.reverse ++ [z]) (label (s ++ [z]) q).reverse = (r.lo, r.hi + 1) := by
  have hlt := h.target.lt
  have hb := h.target.bound
  have hlo := (search_mem (hlt.trans hb)).mpr (h.starts.trans (h.target.starts le_rfl hlt.le))
  have hhi := (search_mem hb).mpr (h.starts.trans (h.target.starts hlt.le le_rfl))
  have hw := h.width
  have hq := h.source.lt
  have hc := h.source.reverse_size hz
  dsimp only at hc
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- **Reverse LCP interval.** For a text `s` with fresh terminator `z`, every LCP interval of
`s ++ [z]` has exactly one LCP interval of `s.reverse ++ [z]` with the same number of rows,
at least the original depth, and label beginning with the reversed original label.

Source: [F. Meyer et al., *Structator: fast index-based search for RNA sequence-structure
patterns* (Methods, Lemma 1) (not read; unverified)][meyer2011structator]. -/
theorem IsLcp.existsUnique_reverse (hq : IsLcp (s ++ [z]) q) (hz : z ∉ s) :
    ∃! r, IsReverse (s ++ [z]) (s.reverse ++ [z]) q r := by
  have hc := hq.reverse_size hz
  dsimp only at hc
  have hlt := hq.lt
  generalize he : saSearch (s.reverse ++ [z]) (label (s ++ [z]) q).reverse = hits at hc
  obtain ⟨a, b⟩ := hits
  dsimp only at hc
  obtain _ | b := b
  · omega
  obtain ⟨r, hr, hlo, hhi, hd, hp⟩ := interval_of_search he (by omega)
  rw [List.length_reverse, hq.length_label] at hd
  refine ⟨r, ⟨hq, hr, hd, hp, by omega⟩, ?_⟩
  intro p h
  have eq := h.search hz
  rw [he, Prod.mk.injEq] at eq
  exact h.target.eq_of_bounds hr (by omega) (by omega)

/-- **Double reversal.** For two successive affix links on a text `s` with fresh terminator
`z`, the original interval is recovered exactly when the first link preserves depth. If it
increases depth then the double reverse is strictly deeper than the original.

Source: [F. Meyer et al., *Structator: fast index-based search for RNA sequence-structure
patterns* (Methods, Lemma 2) (not read; unverified)][meyer2011structator]. -/
theorem IsReverse.double_reverse (h : IsReverse (s ++ [z]) (s.reverse ++ [z]) q r)
    (g : IsReverse (s.reverse ++ [z]) (s ++ [z]) r p) (hz : z ∉ s) :
    (p = q ↔ r.depth = q.depth) ∧ (q.depth < r.depth → q.depth < p.depth ∧ p ≠ q) := by
  have hd := h.depth
  have hg := g.depth
  refine ⟨⟨fun he => by rw [he] at hg; omega, fun he => ?_⟩, ?_⟩
  · have eq := h.starts.eq_of_length (by
      rw [List.length_reverse, h.source.length_label, h.target.length_label, he])
    have back : IsReverse (s.reverse ++ [z]) (s ++ [z]) r q := by
      refine ⟨h.target, h.source, he.le, ?_, h.width.symm⟩
      rw [← eq, List.reverse_reverse]
    have hu := h.target.existsUnique_reverse (by simpa using hz : z ∉ s.reverse)
    rw [List.reverse_reverse] at hu
    exact hu.unique g back
  · intro hlt
    exact ⟨hlt.trans_le hg, fun he => by rw [he] at hg; omega⟩

/-- The occurrences of the label in the unterminated text are exactly the starting
positions listed in the LCP interval, including the end position for an empty label. -/
theorem IsLcp.matchAt_iff (hq : IsLcp (s ++ [z]) q) (hz : z ∉ s) (j : ℕ) :
    MatchAt (label (s ++ [z]) q) s j ↔
      ∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ (suffixArray (s ++ [z])).getD i 0 = j := by
  have spec (i : ℕ) (hi : i < (s ++ [z]).length) :
      q.lo ≤ i ∧ i ≤ q.hi ↔ MatchAt (label (s ++ [z]) q) s ((suffixArray (s ++ [z])).getD i 0) := by
    have hp := pos_lt hi
    rw [List.length_append, List.length_singleton, Nat.lt_succ_iff] at hp
    rw [← prefix_terminated hp (hq.fresh hz)]
    simpa only [hq.search, Nat.lt_succ_iff, row] using
      (search_mem (w := label (s ++ [z]) q) hi)
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := exists_getD_suffixArray_eq (s := s ++ [z]) (p := j) (by
      rw [List.length_append, List.length_singleton, Nat.lt_succ_iff]; exact h.1)
    obtain ⟨hl, hh⟩ := (spec i hi).mpr (he.symm ▸ h)
    exact ⟨i, hl, hh, he⟩
  · rintro ⟨i, hl, hh, rfl⟩
    exact (spec i (hh.trans_lt hq.bound)).mp ⟨hl, hh⟩

private theorem extend_iff {i : ℕ} (hi : i < t.length) (x : α)
    (h : saSearch t w = (q.lo, q.hi + 1)) :
    w ++ [x] <+: row t i ↔ q.lo ≤ i ∧ i ≤ q.hi ∧ (row t i)[w.length]? = some x := by
  have he := MaximalRepeats.matchAt_append_singleton_iff (S := row t i) (α := w) (r := x) (p := 0)
  simp only [matchAt_iff, Nat.zero_le, true_and, List.drop_zero, MaximalRepeats.rightChar,
    Nat.zero_add] at he
  rw [he, ← search_mem hi, h, and_assoc]
  simp only [Nat.lt_succ_iff]

/-- **Bidirectional extension.** For an affix link with fresh terminator, right extension
by `x` keeps just the forward rows with `x` at the original depth. Left extension, read
backwards, does the same in the linked interval at that same depth, not the target depth. -/
theorem IsReverse.extend (h : IsReverse (s ++ [z]) (s.reverse ++ [z]) q r) (hz : z ∉ s)
    (x : α) {i : ℕ} (hi : i ≤ s.length) :
    let w := label (s ++ [z]) q
    (w ++ [x] <+: row (s ++ [z]) i ↔
      q.lo ≤ i ∧ i ≤ q.hi ∧ (row (s ++ [z]) i)[q.depth]? = some x) ∧
    ((x :: w).reverse <+: row (s.reverse ++ [z]) i ↔
      r.lo ≤ i ∧ i ≤ r.hi ∧ (row (s.reverse ++ [z]) i)[q.depth]? = some x) := by
  have hf : i < (s ++ [z]).length := by simpa only [List.length_append, List.length_singleton,
    Nat.lt_succ_iff] using hi
  have hr : i < (s.reverse ++ [z]).length := by simpa only [List.length_append,
    List.length_singleton, List.length_reverse, Nat.lt_succ_iff] using hi
  simpa only [List.reverse_cons, List.length_reverse, h.source.length_label] using
    And.intro (extend_iff hf x h.source.search) (extend_iff hr x (h.search hz))

end Cslib.Bioinformatics.Indexing.AffixArray
