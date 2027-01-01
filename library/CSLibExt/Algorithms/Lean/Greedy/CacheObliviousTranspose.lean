/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.CacheOblivious
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scanning and recursive matrix transposition

For any initially empty ideal cache with `0 < L ≤ Z`, bound a sequential scan from an
arbitrary address. To transpose a row-major rectangle, halve its longer side until a single
word can be copied. For each shape and layout, unroll the recursion into one fixed RAM
program. The analysis cuts the recursion into tiles; the program never sees the tile size.

For a tall family of caches (`L² = O(Z)`) this costs `O(1 + mn/L)` misses, even for empty
rectangles. For positive dimensions the bound is tight and optimal for out-of-place
transposition: any RAM program correct on all completed runs for the given shape must
access every input word to put the transpose in a separate row-major output array.

## References

* [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran,
  *Cache-Oblivious Algorithms*][frigo1999cacheoblivious] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.IdealCache

open OfflineCaching Cslib.Decidability Filter Asymptotics

-- Keep the lines of the current working set. A full cache missing one of them must have
-- a victim outside the set, even if the previous computation filled every slot.
private theorem serve (k : ℕ) (S : Finset ℕ) (hfit : S.card ≤ k) (xs c : List ℕ)
    (hx : ∀ x ∈ xs, x ∈ S) (hn : c.Nodup) (hc : c.length ≤ k) :
    ∃ es d, (cacheLTS k).MTr c es d ∧ es.map CacheEvent.request = xs ∧
      misses es + (S ∩ c.toFinset).card ≤ S.card := by
  induction xs generalizing c with
  | nil => exact ⟨[], c, .refl, rfl, by simpa [misses] using
      (Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := c.toFinset)))⟩
  | cons x xs ih =>
    have hs := hx x List.mem_cons_self
    have ht := fun y hy => hx y (List.mem_cons_of_mem x hy)
    by_cases h : x ∈ c
    · obtain ⟨es, d, he, hr, hm⟩ := ih c ht hn hc
      exact ⟨.hit x :: es, d, .stepL ⟨h, List.Perm.refl c⟩ he, by simp [hr],
        by simpa [misses, List.countP_cons] using hm⟩
    have step : ∃ v c', (cacheLTS k).Tr c (.miss x v) c' ∧
        insert x (S ∩ c.toFinset) ⊆ S ∩ c'.toFinset := by
      rcases hc.eq_or_lt with he | hl
      · have hv : ∃ v ∈ c, v ∉ S := by
          by_contra! hall
          have hsub : c.toFinset ⊆ S := fun y hy => hall y (List.mem_toFinset.mp hy)
          have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
            ⟨x, hs, by simpa using h⟩)
          rw [List.toFinset_card_of_nodup hn] at hlt
          omega
        obtain ⟨v, hv, hvs⟩ := hv
        refine ⟨some v, x :: c.erase v, ⟨(Finset.card_pos.mpr ⟨x, hs⟩).trans_le hfit,
          h, he, hv, .refl _⟩, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · simp [hs]
        obtain ⟨hyS, hyc⟩ := Finset.mem_inter.mp hy
        have hne : y ≠ v := by rintro rfl; contradiction
        simp [hyS, List.mem_erase_of_ne hne, List.mem_toFinset.mp hyc]
      · exact ⟨none, x :: c, ⟨h, .inr ⟨hl, .refl _⟩⟩, by
          simp only [List.toFinset_cons]
          exact Finset.insert_subset (by simp [hs])
            (Finset.inter_subset_inter_left (Finset.subset_insert ..))⟩
    obtain ⟨v, c', hstep, hsub⟩ := step
    obtain ⟨hn', hc'⟩ := cacheLTS_valid hstep hn hc
    obtain ⟨es, d, he, hr, hm⟩ := ih c' ht hn' hc'
    have hg := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h])] at hg
    refine ⟨.miss x v :: es, d, .stepL hstep he, by simp [hr], ?_⟩
    rw [show misses (.miss x v :: es) = misses es + 1 from List.countP_cons_of_pos rfl]
    omega

-- Analyze a segment after an arbitrary prefix, not a fresh cold run per recursive call.
private theorem segment (C : Config) (pre xs : List ℕ) (S : Finset ℕ)
    (hfit : S.card ≤ C.lineCapacity) (hall : ∀ x ∈ xs, C.lineOf x ∈ S) :
    C.cacheMisses (pre ++ xs) ≤ C.cacheMisses pre + S.card := by
  obtain ⟨hp, hr⟩ := C.run_legal pre
  obtain ⟨hn, hc⟩ := cacheLTS_mtr_valid hp (by simp) (by simp)
  obtain ⟨es, d, he, hreq, hm⟩ := serve _ S hfit (C.lineRequests xs) _ (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hall y hy) hn hc
  apply (C.cacheMisses_le _ ((C.run pre).1 ++ es) d
    (hp.comp _ he) (by
      rw [List.map_append, hr, hreq]; exact (List.map_append ..).symm)).trans
  rw [show misses ((C.run pre).1 ++ es) = C.cacheMisses pre + misses es from
    List.countP_append]
  omega

private theorem scan_bound (C : Config) (a n k : ℕ)
    (h : a + n ≤ (C.lineOf a + k) * C.lineWords) (pre : List ℕ) :
    C.cacheMisses (pre ++ List.range' a n) ≤ C.cacheMisses pre + k := by
  have hL := C.lineWords_pos
  induction k generalizing a n pre with
  | zero =>
    have ha : C.lineOf a * C.lineWords ≤ a := Nat.div_mul_le_self ..
    rw [Nat.add_zero] at h
    simp [show n = 0 by omega]
  | succ k ih =>
    let b := (C.lineOf a + 1) * C.lineWords
    have ha : a < b := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
    let r := min n (b - a)
    have hr : C.cacheMisses (pre ++ List.range' a r) ≤ C.cacheMisses pre + 1 := by
      have hcap : 1 ≤ C.lineCapacity := Nat.div_pos C.lineWords_le_cacheWords hL
      simpa only [Finset.card_singleton] using segment C pre (List.range' a r) {C.lineOf a}
        (by simpa using hcap) (by
          intro x hx
          obtain ⟨hax, hxr⟩ := List.mem_range'_1.mp hx
          exact Finset.mem_singleton.mpr (le_antisymm
            (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr (show x < b by omega)))
            (Nat.div_le_div_right hax)))
    by_cases he : n = r
    · rw [he]; omega
    have hb : a + r = b := by omega
    have hd : C.lineOf (a + r) = C.lineOf a + 1 := by
      rw [hb]; exact Nat.mul_div_cancel _ hL
    have hs := ih (a + r) (n - r) (by
      rw [hd, show C.lineOf a + 1 + k = C.lineOf a + (k + 1) by omega]; omega)
      (pre ++ List.range' a r)
    rw [List.append_assoc, List.range'_append_1, show r + (n - r) = n by omega] at hs
    omega

/-- Scanning `n` consecutive words in order, starting at any address `a` on an initially
empty ideal cache with `0 < L ≤ Z`, costs at most `⌈n/L⌉ + 1` misses. No alignment or
height condition is needed. Derived here from the ideal-cache model.

Source: [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*
(§1, Figure 1, model)][frigo1999cacheoblivious] (not read; unverified). -/
theorem Config.cacheMisses_scan (C : Config) (a n : ℕ) :
    C.cacheMisses (List.range' a n) ≤ n ⌈/⌉ C.lineWords + 1 := by
  have ha : a < (C.lineOf a + 1) * C.lineWords :=
    (Nat.div_lt_iff_lt_mul C.lineWords_pos).mp (Nat.lt_succ_self _)
  have hn : n ≤ C.lineWords * (n ⌈/⌉ C.lineWords) :=
    (ceilDiv_le_iff_le_mul C.lineWords_pos).mp le_rfl
  have hz : C.cacheMisses [] = 0 := by
    simp [cacheMisses, Config.run, lineRequests, furthestInFuture_nil, misses]
  simpa only [List.nil_append, hz, Nat.zero_add] using
    scan_bound C a n (n ⌈/⌉ C.lineWords + 1) (by nlinarith) []

/-- Visit an `m` by `n` rectangle starting in row `r`, column `c`, halving the longer
side (rows on ties, smaller half first). Empty rectangles make no visits. Neither a line
length nor a cache size enters this order. -/
def transposeOrder (r c m n : ℕ) : List (ℕ × ℕ) :=
  if m = 0 ∨ n = 0 then []
  else if m = 1 ∧ n = 1 then [(r, c)]
  else if n ≤ m then
    transposeOrder r c (m / 2) n ++ transposeOrder (r + m / 2) c (m - m / 2) n
  else
    transposeOrder r c m (n / 2) ++ transposeOrder r (c + n / 2) m (n - n / 2)
termination_by m + n
decreasing_by all_goals omega

private theorem mem_order (r c m n i j : ℕ) : (i, j) ∈ transposeOrder r c m n ↔
    r ≤ i ∧ i < r + m ∧ c ≤ j ∧ j < c + n := by
  fun_induction transposeOrder r c m n <;>
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, false_iff,
      *] <;> omega

/-- The row-major transpose schedule for any `m` by `n` shape. For each cell `(i,j)` in
recursive order, read `a + i*n + j` and write `b + j*m + i`. Neither base address need be
aligned. -/
def transposeCopies (a b m n : ℕ) : List (ℕ × ℕ) :=
  (transposeOrder 0 0 m n).map fun (i, j) => (a + i * n + j, b + j * m + i)

private def blockWords (a b s d r c m n : ℕ) : List ℕ :=
  (transposeOrder r c m n).flatMap fun (i, j) => [a + i * s + j, b + j * d + i]

-- A row of up to L words needs at most two lines. For a skinny rectangle of full rows,
-- charge one contiguous interval instead, so the short side need not be Ω(L).
private theorem lines_for_rows (C : Config) (a r c m n s t : ℕ) (ht : 2 * t ≤ C.lineWords)
    (hn : n ≤ 2 * t) (hs : s = n ∨ t ≤ n) :
    ∃ S : Finset ℕ, S.card ≤ 2 * m ∧ S.card * t ≤ 3 * max t (m * n) ∧
      ∀ i j, r ≤ i → i < r + m → c ≤ j → j < c + n → C.lineOf (a + i * s + j) ∈ S := by
  let row := fun i => ({C.lineOf (a + i * s + c), C.lineOf (a + i * s + c) + 1} : Finset ℕ)
  let S := (List.range' r m).toFinset.biUnion row
  have hb : S.card ≤ 2 * m := by
    apply (Finset.card_biUnion_le_card_mul _ row 2 (by
      intro i _; simp [row])).trans
    rw [List.toFinset_card_of_nodup (List.nodup_range' 1), List.length_range', mul_comm]
  have hL := C.lineWords_pos
  have hall : ∀ i j, r ≤ i → i < r + m → c ≤ j → j < c + n → C.lineOf (a + i * s + j) ∈ S := by
    intro i j hi hi' hj hj'
    refine Finset.mem_biUnion.mpr ⟨i, List.mem_toFinset.mpr (List.mem_range'_1.mpr ⟨hi, hi'⟩), ?_⟩
    have lo : C.lineOf (a + i * s + c) ≤ C.lineOf (a + i * s + j) :=
      Nat.div_le_div_right (by omega)
    have hi : C.lineOf (a + i * s + j) ≤ C.lineOf (a + i * s + c) + 1 := by
      unfold Config.lineOf
      rw [← Nat.add_div_right _ hL]
      exact Nat.div_le_div_right (by omega)
    simp only [row, Finset.mem_insert, Finset.mem_singleton]; omega
  by_cases hcost : S.card * t ≤ 3 * max t (m * n)
  · exact ⟨S, hb, hcost, hall⟩
  have hlarge : 3 * max t (m * n) < 2 * m * t :=
    (not_le.mp hcost).trans_le (Nat.mul_le_mul_right t hb)
  have hmn := le_max_right t (m * n)
  have he : s = n := hs.resolve_right (fun h => by nlinarith [Nat.mul_le_mul_left m h])
  let x := a + r * s + c
  let T := (List.range' (C.lineOf x) (m * n / C.lineWords + 2)).toFinset
  have hT : T.card = m * n / C.lineWords + 2 := by
    unfold T
    rw [List.toFinset_card_of_nodup (List.nodup_range' 1), List.length_range']
  have hcT : T.card * t ≤ 3 * max t (m * n) := by
    rw [hT, add_mul]
    have hq := (Nat.mul_le_mul_left (m * n / C.lineWords) (show t ≤ C.lineWords by omega)).trans
      (Nat.div_mul_le_self ..)
    omega
  refine ⟨T, le_of_not_gt (fun h => ?_), hcT, ?_⟩
  · exact (not_le_of_gt hlarge) ((Nat.mul_le_mul_right t h.le).trans hcT)
  intro i j hi hi' hj hj'
  have hax : x ≤ a + i * s + j := by unfold x; gcongr
  have hxb : a + i * s + j < x + m * n := by
    unfold x; rw [he]; nlinarith [Nat.mul_le_mul_right n hi']
  have hx : x < (C.lineOf x + 1) * C.lineWords :=
    (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
  have hm : m * n < (m * n / C.lineWords + 1) * C.lineWords :=
    (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
  exact List.mem_toFinset.mpr (List.mem_range'_1.mpr ⟨Nat.div_le_div_right hax,
    (Nat.div_lt_iff_lt_mul hL).mpr (by nlinarith)⟩)

private theorem tile (C : Config) (a b s d r c m n t : ℕ) (pre : List ℕ)
    (ht : 2 * t ≤ C.lineWords) (hcap : 8 * t ≤ C.lineCapacity)
    (hs : s = n ∨ t ≤ n) (hd : d = m ∨ t ≤ m) (hm : m ≤ 2 * t) (hn : n ≤ 2 * t) :
    C.cacheMisses (pre ++ blockWords a b s d r c m n) * t ≤
      C.cacheMisses pre * t + 6 * max t (m * n) := by
  obtain ⟨S, hS, hSm, hsrc⟩ := lines_for_rows C a r c m n s t ht hn hs
  obtain ⟨D, hD, hDm, hdst⟩ := lines_for_rows C b c r n m d t ht hm hd
  rw [mul_comm n m] at hDm
  have hu := Finset.card_union_le S D
  have h := segment C pre (blockWords a b s d r c m n) (S ∪ D) (by omega) (by
    intro x hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨hi, hi', hj, hj'⟩ := (mem_order ..).mp hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_left _ (hsrc i j hi hi' hj hj')
    · exact Finset.mem_union_right _ (hdst j i hj hj' hi hi'))
  apply (Nat.mul_le_mul_right t (h.trans (Nat.add_le_add_left hu _))).trans
  rw [add_mul, add_mul]; omega

-- Any side that has been split has length at least t. Thus both children have area at
-- least t, and their two bounds add without rounding losses, even for a one-row input.
private theorem tiled (C : Config) (a b s d r c m n t : ℕ) (pre : List ℕ)
    (hp : 0 < t) (ht : 2 * t ≤ C.lineWords) (hcap : 8 * t ≤ C.lineCapacity)
    (hs : s = n ∨ t ≤ n) (hd : d = m ∨ t ≤ m) :
    C.cacheMisses (pre ++ blockWords a b s d r c m n) * t ≤
      C.cacheMisses pre * t + 6 * max t (m * n) := by
  by_cases h0 : m = 0 ∨ n = 0
  · rw [blockWords, transposeOrder, ite_eq_left h0]; simp
  by_cases small : m ≤ 2 * t ∧ n ≤ 2 * t
  · exact tile C a b s d r c m n t pre ht hcap hs hd small.1 small.2
  have h1 : ¬(m = 1 ∧ n = 1) := by omega
  by_cases hnm : n ≤ m
  · have hleft := tiled C a b s d r c (m / 2) n t pre hp ht hcap hs (.inr (by omega))
    have hright := tiled C a b s d (r + m / 2) c (m - m / 2) n t
      (pre ++ blockWords a b s d r c (m / 2) n) hp ht hcap hs (.inr (by omega))
    have harea : ∀ u : ℕ, t ≤ u → t ≤ u * n := fun u hu =>
      hu.trans (Nat.le_mul_of_pos_right u (by omega))
    rw [max_eq_right (harea _ (by omega))] at hleft hright ⊢
    rw [List.append_assoc] at hright
    rw [show blockWords a b s d r c m n = blockWords a b s d r c (m / 2) n ++
        blockWords a b s d (r + m / 2) c (m - m / 2) n by
      unfold blockWords
      rw [transposeOrder, ite_eq_right h0, ite_eq_right h1, ite_eq_left hnm, List.flatMap_append]]
    have hsum := congrArg (· * n) (show m / 2 + (m - m / 2) = m by omega)
    rw [add_mul] at hsum; omega
  · have hleft := tiled C a b s d r c m (n / 2) t pre hp ht hcap (.inr (by omega)) hd
    have hright := tiled C a b s d r (c + n / 2) m (n - n / 2) t
      (pre ++ blockWords a b s d r c m (n / 2)) hp ht hcap (.inr (by omega)) hd
    have harea : ∀ u : ℕ, t ≤ u → t ≤ m * u := fun u hu =>
      hu.trans (Nat.le_mul_of_pos_left u (by omega))
    rw [max_eq_right (harea _ (by omega))] at hleft hright ⊢
    rw [List.append_assoc] at hright
    rw [show blockWords a b s d r c m n = blockWords a b s d r c m (n / 2) ++
        blockWords a b s d r (c + n / 2) m (n - n / 2) by
      unfold blockWords
      rw [transposeOrder, ite_eq_right h0, ite_eq_right h1, ite_eq_right hnm, List.flatMap_append]]
    have hsum := congrArg (m * ·) (show n / 2 + (n - n / 2) = n by omega)
    rw [mul_add] at hsum; omega
termination_by m + n
decreasing_by all_goals omega

private theorem order_length (r c m n : ℕ) : (transposeOrder r c m n).length = m * n := by
  fun_induction transposeOrder r c m n with
  | case1 r c m n h => rcases h with rfl | rfl <;> simp
  | case2 r c m n _ h => simp [h.1, h.2]
  | case3 r c m n _ _ _ h₁ h₂ =>
    rw [List.length_append, h₁, h₂, ← add_mul, Nat.add_sub_of_le (Nat.div_le_self ..)]
  | case4 r c m n _ _ _ h₁ h₂ =>
    rw [List.length_append, h₁, h₂, ← mul_add, Nat.add_sub_of_le (Nat.div_le_self ..)]

/-- Cold misses of the recursive `m` by `n` transpose at arbitrary word bases `a` and `b`,
counting a read followed by a write for each visited cell. This counts accesses even when
the bases overlap; copying into a separate output realizes transposition. -/
def Config.transposeMisses (C : Config) (a b m n : ℕ) : ℕ :=
  C.cacheMisses ((transposeCopies a b m n).flatMap fun p => [p.1, p.2])

private theorem transpose_upper (C : Config) (a b m n k : ℕ) (hk : 0 < k)
    (h : C.lineWords ^ 2 ≤ k * C.cacheWords) :
    C.transposeMisses a b m n * C.lineWords ≤ 96 * k * (C.lineWords + m * n) := by
  let t := C.lineWords / (8 * k)
  have hL := C.lineWords_pos
  have hl : C.lineWords < 8 * k * (t + 1) := Nat.lt_mul_div_succ _ (by omega)
  by_cases hp : t = 0
  · have ht : C.lineWords ≤ 8 * k := by rw [hp] at hl; omega
    have hq : C.transposeMisses a b m n ≤ 2 * (m * n) := by
      let xs := (transposeCopies a b m n).flatMap fun p => [p.1, p.2]
      have hr := congrArg List.length (C.run_legal xs).2
      simp only [Config.lineRequests, List.length_map] at hr
      apply (List.countP_le_length (p := CacheEvent.isMiss) (l := (C.run xs).1)).trans
      rw [hr]
      simp only [xs, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul, transposeCopies, List.length_map, order_length]
      exact le_of_eq (mul_comm ..)
    exact (Nat.mul_le_mul hq ht).trans (by nlinarith)
  have ht : 8 * k * t ≤ C.lineWords := Nat.mul_div_le ..
  have htL : 2 * t ≤ C.lineWords := by nlinarith [Nat.le_mul_of_pos_left t hk]
  have hcap : 8 * t ≤ C.lineCapacity := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    apply Nat.le_of_mul_le_mul_left _ hk
    nlinarith [Nat.mul_le_mul_right C.lineWords ht]
  have hb := tiled C a b n m 0 0 m n t [] (Nat.pos_of_ne_zero hp) htL hcap (.inl rfl) (.inl rfl)
  have hz : C.cacheMisses [] = 0 := by
    simp [Config.cacheMisses, Config.run, Config.lineRequests, furthestInFuture_nil, misses]
  rw [List.nil_append, hz, zero_mul, zero_add] at hb
  have hq : C.transposeMisses a b m n * t ≤ 6 * max t (m * n) := by
    rw [Config.transposeMisses, transposeCopies, List.flatMap_map]; exact hb
  have hs : C.lineWords ≤ 16 * k * t := by nlinarith [Nat.le_mul_of_pos_right k (by omega : 0 < t)]
  calc
    _ ≤ C.transposeMisses a b m n * (16 * k * t) := Nat.mul_le_mul_left _ hs
    _ = 16 * k * (C.transposeMisses a b m n * t) := by ring
    _ ≤ 16 * k * (6 * (C.lineWords + m * n)) := Nat.mul_le_mul_left _ (hq.trans (by omega))
    _ = _ := by ring

/-- For any family of ideal caches tall along `l` (`L² = O(Z)`), the cache misses of
longer-side recursive transposition of an `m` by `n` row-major matrix are `O(1 + mn/L)`.
The dimensions and row-major input and output bases can vary arbitrarily along `l`, even
with a zero dimension. The estimate with an arbitrary tall-cache constant is derived here.

Source: [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*
(§1, model)][frigo1999cacheoblivious] (not read; unverified). -/
theorem transposeMisses_isBigO {ι : Type*} {l : Filter ι} {C : ι → Config} (h : TallCache l C)
    (a b m n : ι → ℕ) :
    (fun i => ((C i).transposeMisses (a i) (b i) (m i) (n i) : ℝ)) =O[l]
      fun i => 1 + ((m i : ℝ) * n i) / (C i).lineWords := by
  obtain ⟨c, hc, hev⟩ := (tallCache_iff l C).mp h
  obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹
  have hk' : 0 < k := by exact_mod_cast (inv_pos.mpr hc).trans hk
  apply IsBigO.of_bound (96 * (k : ℝ))
  filter_upwards [hev] with i hi
  have hL : 0 < ((C i).lineWords : ℝ) := by exact_mod_cast (C i).lineWords_pos
  have hC : (C i).lineWords ^ 2 ≤ k * (C i).cacheWords := by
    have hb := mul_le_mul_of_nonneg_left hi (inv_pos.mpr hc).le
    rw [inv_mul_cancel_left₀ hc.ne'] at hb
    exact_mod_cast hb.trans (mul_le_mul_of_nonneg_right hk.le (by positivity))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply le_of_mul_le_mul_right _ hL
  rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hL.ne']
  exact_mod_cast transpose_upper (C i) (a i) (b i) (m i) (n i) k hk' hC

-- A requested line was either initially present or fetched by a miss in this run.
private theorem fetched {k : ℕ} {c d : List ℕ} {es : List (CacheEvent ℕ)}
    (h : (cacheLTS k).MTr c es d) (x : ℕ) (hx : x ∈ es.map CacheEvent.request) :
    x ∈ c ∨ x ∈ (es.filter CacheEvent.isMiss).map CacheEvent.request := by
  induction h with
  | refl => simp at hx
  | @stepL c e c' es d he _ ih =>
    cases e with
    | hit y =>
      obtain ⟨hy, hp⟩ := he
      simp only [List.map_cons, CacheEvent.request_hit, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .inl hy
      simpa using (ih hx).imp_left hp.mem_iff.mp
    | miss y v =>
      have hsub : c' ⊆ y :: c := by
        cases v with
        | none =>
          obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, hp⟩⟩ := he
          · simp
          · exact hp.subset
        | some v =>
          obtain ⟨_, _, _, _, hp⟩ := he
          intro z hz
          exact List.mem_cons.mpr ((List.mem_cons.mp (hp.mem_iff.mp hz)).imp_right
            List.mem_of_mem_erase)
      simp only [List.map_cons, CacheEvent.request_miss, List.mem_cons] at hx
      simp only [List.filter_cons, CacheEvent.isMiss_miss, ↓reduceIte, List.map_cons,
        CacheEvent.request_miss, List.mem_cons]
      rcases hx with rfl | hx
      · exact .inr (.inl rfl)
      rcases ih hx with hm | hm
      · exact (List.mem_cons.mp (hsub hm)).elim (fun h => .inr (.inl h)) Or.inl
      · exact .inr (.inr hm)

/-- In an initially empty ideal cache, every trace `xs` touching all `N` words starting
at `a`, in any order and possibly with repeats and other accesses, incurs at least `⌈N/L⌉`
misses. This compulsory cost is independent of the cache capacity. -/
theorem Config.ceilDiv_le_cacheMisses (C : Config) (xs : List ℕ) (a N : ℕ)
    (h : ∀ u < N, a + u ∈ xs) : N ⌈/⌉ C.lineWords ≤ C.cacheMisses xs := by
  obtain ⟨he, hr⟩ := C.run_legal xs
  let fs := ((C.run xs).1.filter CacheEvent.isMiss).map CacheEvent.request
  have hf : fs.toFinset.card ≤ C.cacheMisses xs := by
    simpa only [fs, List.length_map, cacheMisses, misses, List.countP_eq_length_filter] using
      fs.toFinset_card_le
  let f := fun i => (C.lineOf (a + i), (a + i) % C.lineWords)
  have hinj : Function.Injective f := by
    intro i j hij
    obtain ⟨hq, hr⟩ := Prod.mk.inj hij
    unfold Config.lineOf at hq
    have h₁ := Nat.div_add_mod (a + i) C.lineWords
    rw [hq, hr, Nat.div_add_mod] at h₁
    omega
  have hm : Set.MapsTo f ↑(Finset.range N) ↑(fs.toFinset ×ˢ Finset.range C.lineWords) := by
    intro i hi
    have hi' := List.mem_map_of_mem (f := C.lineOf) (h i (Finset.mem_range.mp hi))
    change C.lineOf (a + i) ∈ C.lineRequests xs at hi'
    rw [← hr] at hi'
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ((fetched he _ hi').resolve_left
      (by simp)), Finset.mem_range.mpr (Nat.mod_lt _ C.lineWords_pos)⟩
  have hcard := Finset.card_le_card_of_injOn f hm hinj.injOn
  rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm] at hcard
  exact (ceilDiv_le_iff_le_mul C.lineWords_pos).mpr (hcard.trans (Nat.mul_le_mul_left _ hf))

private theorem cell_of_offset {m n : ℕ} (u : ℕ) (hu : u < m * n) :
    ∃ i < m, ∃ j < n, u = i * n + j := by
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu
  exact ⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hu, u % n, Nat.mod_lt _ hn, by
    rw [mul_comm, Nat.div_add_mod]⟩

private theorem mem_copies (a b m n i j : ℕ) (hi : i < m) (hj : j < n) :
    (a + i * n + j, b + j * m + i) ∈ transposeCopies a b m n := by
  exact List.mem_map.mpr ⟨(i, j), (mem_order ..).mpr (by omega), rfl⟩

private theorem copied_word (ops : List (ℕ × ℕ)) (f : ℕ → ℕ) (x y : ℕ)
    (hw : ∀ p ∈ ops, p.2 ≠ x ∧ (p.2 = y → p.1 = x))
    (hy : f y = f x ∨ (x, y) ∈ ops) :
    ops.foldl (fun g p => Function.update g p.2 (g p.1)) f y = f x := by
  induction ops generalizing f with
  | nil => simpa using hy
  | cons p ops ih =>
    obtain ⟨hne, he⟩ := hw p List.mem_cons_self
    let g := Function.update f p.2 (f p.1)
    have hg : g x = f x := Function.update_of_ne (Ne.symm hne) ..
    apply Eq.trans _ hg
    apply ih g (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    rw [hg]
    by_cases hp : p.2 = y
    · left; simp [g, hp, he hp]
    rw [show g y = f y from Function.update_of_ne (Ne.symm hp) ..]
    exact hy.imp_right fun h => (List.mem_cons.mp h).resolve_left (by rintro rfl; contradiction)

/-- On any cache and length-prefixed input, the fixed program obtained by unrolling the
longer-side recursion for shape `m` by `n` and bases `a`, `b` completes within `2mn` steps,
incurring exactly `transposeMisses`. If the two arrays are disjoint, each output cell
`(j,i)` holds the initial word at input cell `(i,j)` for every `i < m`, `j < n`. The
cache and data values play no role in generating the instructions. Derived here. -/
theorem transpose_execution (C : Config) (input : List ℕ) (a b m n : ℕ) :
    let p := copyProgram (transposeCopies a b m n)
    let s := ramInit (input.length :: input)
    ∃ steps, (CacheAlgorithm.oblivious p).trace C input (2 * (m * n)) = some steps ∧
      (C.executionCosts steps).2 = C.transposeMisses a b m n ∧
      ((a + m * n ≤ b ∨ b + m * n ≤ a) → ∀ i < m, ∀ j < n,
        (ramExecN p (2 * (m * n)) s).regs (b + j * m + i) = s.regs (a + i * n + j)) := by
  obtain ⟨steps, ht, hc, hr⟩ := CacheAlgorithm.trace_oblivious_copies (transposeCopies a b m n)
    C input
  have hlen : (transposeCopies a b m n).length = m * n := by
    rw [transposeCopies, List.length_map, order_length]
  rw [hlen] at ht hr
  refine ⟨steps, ht, hc, ?_⟩
  intro hsep i hi j hj
  rw [hr]
  apply copied_word _ _ _ _ _ (.inr (mem_copies a b m n i j hi hj))
  intro p hp
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hp
  obtain ⟨_, hu, _, hv⟩ := (mem_order ..).mp huv
  simp only [zero_add] at hu hv
  constructor
  · change b + v * m + u ≠ a + i * n + j
    have hx : i * n + j < m * n := by nlinarith [Nat.mul_le_mul_right n hi]
    have hy : v * m + u < m * n := by nlinarith [Nat.mul_le_mul_right m hv]
    omega
  · change b + v * m + u = b + j * m + i → a + u * n + v = a + i * n + j
    intro he
    have hvj : v = j := by
      rcases lt_trichotomy v j with h | h | h
      · nlinarith [Nat.mul_le_mul_right m h]
      · exact h
      · nlinarith [Nat.mul_le_mul_right m h]
    subst v
    rw [show u = i by omega]

/-- **Compulsory misses for out-of-place transposition.** On any ideal cache, for any RAM
program (even one chosen for this cache), suppose every run completing within `fuel` on an
`m` by `n` payload leaves the row-major transpose at `b > mn`, beyond the input. Then on
every such input of length `mn` with a completed trace, that execution incurs at least
`⌈mn/L⌉` misses. Together with the upper bound this proves optimality for `m,n ≥ 1` under
the tall-cache assumption. Derived here by changing a single unaccessed input word. -/
theorem transpose_misses_lower (C : Config) (p : List RAMInstr) (fuel b m n : ℕ) (hb : m * n < b)
    (hcorrect : ∀ xs : List ℕ, xs.length = m * n → ∀ ts : List RAMStepAccesses,
      (CacheAlgorithm.oblivious p).trace C xs fuel = some ts → ∀ i < m, ∀ j < n,
        (ramExecN p fuel (ramInit (xs.length :: xs))).regs (b + j * m + i) = xs.getD (i * n + j) 0)
    (input : List ℕ) (hlen : input.length = m * n) (steps : List RAMStepAccesses)
    (h : (CacheAlgorithm.oblivious p).trace C input fuel = some steps) :
    (m * n) ⌈/⌉ C.lineWords ≤ (C.executionCosts steps).2 := by
  rw [Config.executionCosts_snd]
  apply C.ceilDiv_le_cacheMisses _ 1
  intro u hu
  rw [add_comm]
  by_contra hmiss
  obtain ⟨i, hi, j, hj, he⟩ := cell_of_offset u hu
  let v := input.getD u 0 + 1
  obtain ⟨ht, hr⟩ := CacheAlgorithm.trace_set_of_not_mem p C input fuel u v steps h hmiss
  have h₁ := hcorrect input hlen steps h i hi j hj
  have h₂ := hcorrect (input.set u v) (by simpa using hlen) steps ht i hi j hj
  rw [List.length_set, hr _ (by omega), h₁, ← he,
    List.getD_eq_getElem?_getD (l := input.set u v), List.getElem?_set_self (by omega)] at h₂
  exact Nat.succ_ne_self (input.getD u 0) h₂.symm

/-- For a family of ideal caches tall along `l` (`L² = O(Z)`) and dimensions `m` and `n`
both eventually positive along `l`, the miss count of longer-side recursive row-major
transpose is `Θ(1 + mn/L)` for arbitrary input and output bases. Derived here.

Source: [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*
(§1, model)][frigo1999cacheoblivious] (not read; unverified). -/
theorem transposeMisses_isTheta {ι : Type*} {l : Filter ι} {C : ι → Config} (h : TallCache l C)
    (a b m n : ι → ℕ) (hp : ∀ᶠ i in l, 0 < m i ∧ 0 < n i) :
    (fun i => ((C i).transposeMisses (a i) (b i) (m i) (n i) : ℝ)) =Θ[l]
      fun i => 1 + ((m i : ℝ) * n i) / (C i).lineWords := by
  refine (transposeMisses_isBigO h a b m n).antisymm (IsBigO.of_bound 2 ?_)
  filter_upwards [hp] with i hi
  let Q := (C i).transposeMisses (a i) (b i) (m i) (n i)
  have hL := (C i).lineWords_pos
  have hq : m i * n i ≤ (C i).lineWords * Q := by
    apply (ceilDiv_le_iff_le_mul hL).mp
    apply Config.ceilDiv_le_cacheMisses _ _ (a i)
    intro u hu
    obtain ⟨r, hr, c, hc, rfl⟩ := cell_of_offset u hu
    exact List.mem_flatMap.mpr ⟨_, mem_copies (a i) (b i) _ _ _ _ hr hc, by simp [add_assoc]⟩
  have h1 : 1 ≤ Q := Nat.pos_of_ne_zero (fun he => by
    rw [he, mul_zero] at hq; exact (Nat.mul_pos hi.1 hi.2).not_ge hq)
  have hl : (0 : ℝ) < (C i).lineWords := by exact_mod_cast hL
  have hd : (m i : ℝ) * n i / (C i).lineWords ≤ Q := by
    apply (div_le_iff₀ hl).mpr
    rw [mul_comm (Q : ℝ)]
    exact_mod_cast hq
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  change _ ≤ 2 * (Q : ℝ)
  linarith [show (1 : ℝ) ≤ Q by exact_mod_cast h1]

end Cslib.Algorithms.Lean.IdealCache
