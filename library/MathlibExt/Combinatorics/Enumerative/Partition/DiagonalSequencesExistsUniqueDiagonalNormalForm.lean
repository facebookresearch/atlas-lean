/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequences
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Existence and uniqueness of the diagonal normal form

For every partition of `n ≥ 1`, its diagonal sequence is the list sequence of a unique
diagonal normal form, and the staircase size plus the weighted multiplicities sum to `n`.

## References

* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
  INTEGERS 25 (2025), Article A60 (arXiv:2412.06856), Corollary 1.
* The proofs of `tailBlocks_succ` and `le_tailBlocks_getD` follow `blocks_succ` and
  `le_blocks_getD` in `MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences`.
-/

namespace MetaMathlibExt

namespace exists_unique_diagonalNormalForm

open Finset YoungDiagram

private theorem diag_zero {n : ℕ} (p : Nat.Partition n) :
    diagonalSequence p.parts 0 = 0 := by
  simp [diagonalSequence]

private theorem diag_one {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    diagonalSequence p.parts 1 = 1 := by
  have h00 : ((0, 0) : ℕ × ℕ) ∈ ofPartition p := by
    have hne : (ofPartition p).cells.Nonempty :=
      card_pos.mp (by rw [show (ofPartition p).cells.card = n from card_ofPartition p]; exact hn)
    obtain ⟨c, hc⟩ := hne
    exact (ofPartition p).up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((mem_cells _).mp hc)
  rw [show (1 : ℕ) = 0 + 1 from rfl, diagonalSequence_succ_eq_card, card_eq_one]
  refine ⟨(0, 0), ?_⟩
  ext a
  simp only [mem_filter, mem_antidiagonal, mem_singleton]
  constructor
  · rintro ⟨hsum, -⟩
    exact Prod.ext_iff.mpr ⟨by omega, by omega⟩
  · rintro rfl
    exact ⟨rfl, h00⟩

private theorem cell_mem_bound {n : ℕ} (p : Nat.Partition n) {c : ℕ × ℕ}
    (hc : c ∈ ofPartition p) : c.1 < n ∧ c.2 < n := by
  have hcol : (ofPartition p).colLen 0 ≤ n :=
    calc (ofPartition p).colLen 0 = #((ofPartition p).col 0) := colLen_eq_card _
      _ ≤ (ofPartition p).card := card_le_card (filter_subset _ _)
      _ = n := card_ofPartition p
  have hrow : (ofPartition p).rowLen 0 ≤ n :=
    calc (ofPartition p).rowLen 0 = #((ofPartition p).row 0) := rowLen_eq_card _
      _ ≤ (ofPartition p).card := card_le_card (filter_subset _ _)
      _ = n := card_ofPartition p
  have hleft := (ofPartition p).up_left_mem le_rfl (Nat.zero_le _) hc
  have hup := (ofPartition p).up_left_mem (Nat.zero_le _) le_rfl hc
  exact ⟨lt_of_lt_of_le (mem_iff_lt_colLen.mp hleft) hcol,
    lt_of_lt_of_le (mem_iff_lt_rowLen.mp hup) hrow⟩

private theorem diag_eq_zero_of_large {n : ℕ} (p : Nat.Partition n) (k : ℕ)
    (hk : 2 * n ≤ k) : diagonalSequence p.parts (k + 1) = 0 := by
  rw [diagonalSequence_succ_eq_card, card_eq_zero, filter_eq_empty_iff]
  intro a ha
  have hsum := (mem_antidiagonal.mp ha)
  intro hmem
  obtain ⟨h1, h2⟩ := cell_mem_bound p hmem
  omega

private theorem diag_eq_zero_of_gt {n : ℕ} (p : Nat.Partition n) (k : ℕ)
    (hk : 2 * n < k) : diagonalSequence p.parts k = 0 := by
  cases k with
  | zero => omega
  | succ m => exact diag_eq_zero_of_large p m (by omega)

private theorem diag_sum {n : ℕ} (p : Nat.Partition n) :
    ∑ k ∈ Icc 1 (2 * n), diagonalSequence p.parts k = n := by
  have hmaps : ∀ c ∈ (ofPartition p).cells, c.1 + c.2 + 1 ∈ Icc 1 (2 * n) := by
    rintro ⟨i, j⟩ hc
    obtain ⟨hi, hj⟩ := cell_mem_bound p ((mem_cells _).mp hc)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hmain : ∑ k ∈ Icc 1 (2 * n), diagonalSequence p.parts k =
      ∑ _c ∈ (ofPartition p).cells, 1 := by
    rw [← sum_fiberwise_of_maps_to (g := fun c : ℕ × ℕ => c.1 + c.2 + 1) hmaps
      (fun _ => 1)]
    apply sum_congr rfl
    intro k hk
    have hkpos := (mem_Icc.mp hk).1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hfilter : ((ofPartition p).cells.filter fun c => c.1 + c.2 + 1 = j + 1) =
        (antidiagonal j).filter (fun c => c ∈ ofPartition p) := by
      ext c
      simp only [mem_filter, YoungDiagram.mem_cells, mem_antidiagonal,
        Nat.add_right_cancel_iff, and_comm]
    rw [hfilter, sum_const, smul_eq_mul, mul_one, Nat.succ_eq_add_one,
      diagonalSequence_succ_eq_card]
  rw [hmain, sum_const, smul_eq_mul, mul_one]
  exact card_ofPartition p

private theorem height_exists {n : ℕ} (p : Nat.Partition n) :
    ∃ k, diagonalSequence p.parts (k + 1) ≠ k + 1 := by
  refine ⟨2 * n, ?_⟩
  rw [diag_eq_zero_of_large p (2 * n) le_rfl]
  omega

private def height {n : ℕ} (p : Nat.Partition n) : ℕ :=
  Nat.find (height_exists p)

private theorem height_spec {n : ℕ} (p : Nat.Partition n) :
    diagonalSequence p.parts (height p + 1) ≠ height p + 1 :=
  Nat.find_spec (height_exists p)

private theorem height_min {n : ℕ} (p : Nat.Partition n) (k : ℕ)
    (hk : k < height p) : diagonalSequence p.parts (k + 1) = k + 1 := by
  by_contra hc
  exact Nat.find_min (height_exists p) hk hc

private theorem height_pos {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    0 < height p := by
  rcases Nat.eq_zero_or_pos (height p) with h0 | hpos
  · have h2 := height_spec p
    rw [h0] at h2
    norm_num at h2
    exact False.elim (h2 (diag_one hn p))
  · exact hpos

private theorem height_full {n : ℕ} (p : Nat.Partition n) (j : ℕ)
    (hj : j ∈ Icc 1 (height p)) : diagonalSequence p.parts j = j := by
  obtain ⟨h1j, hjq⟩ := mem_Icc.mp hj
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact height_min p t (by omega)

private theorem height_step_le {n : ℕ} (p : Nat.Partition n) :
    diagonalSequence p.parts (height p + 1) ≤ diagonalSequence p.parts (height p) := by
  obtain ⟨⟨hle, hiff⟩, -⟩ := diagonalSequence_succ_le_and_antitone p (height p)
  by_cases h : diagonalSequence p.parts (height p + 1) =
      diagonalSequence p.parts (height p) + 1
  · exfalso
    have hfull := (hiff.mp h) (height p + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    exact height_spec p hfull
  · omega

private theorem height_antitone_succ {n : ℕ} (p : Nat.Partition n) (m : ℕ)
    (hm : height p ≤ m) :
    diagonalSequence p.parts (m + 1) ≤ diagonalSequence p.parts m := by
  induction m, hm using Nat.le_induction with
  | base => exact height_step_le p
  | succ m hm ih =>
    obtain ⟨-, hanti⟩ := diagonalSequence_succ_le_and_antitone p m
    exact hanti ih

private theorem height_antitone {n : ℕ} (p : Nat.Partition n) (a b : ℕ)
    (ha : height p ≤ a) (hab : a ≤ b) :
    diagonalSequence p.parts b ≤ diagonalSequence p.parts a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (height_antitone_succ p b (le_trans ha hab)).trans ih

private theorem diag_le_height {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) (k : ℕ) :
    diagonalSequence p.parts k ≤ height p := by
  have h1q : 1 ≤ height p := height_pos hn p
  rcases Nat.lt_or_ge k (height p) with hk | hk
  · cases k with
    | zero => rw [diag_zero]; exact Nat.zero_le _
    | succ t =>
      have h := height_full p (t + 1) (mem_Icc.mpr ⟨by omega, le_of_lt hk⟩)
      omega
  · have hq := height_full p (height p) (mem_Icc.mpr ⟨h1q, le_rfl⟩)
    exact (height_antitone p (height p) k le_rfl hk).trans_eq hq

private theorem normalForm_eq (q : ℕ) (s : ℕ → ℕ) :
    diagonalNormalForm q s = List.range' 1 q ++
      (List.range q).reverse.flatMap fun j => List.replicate (s (j + 1)) (j + 1) :=
  rfl

private theorem tailBlocks_succ (q : ℕ) (s : ℕ → ℕ) :
    (List.range (q + 1)).reverse.flatMap (fun j => List.replicate (s (j + 1)) (j + 1)) =
      List.replicate (s (q + 1)) (q + 1) ++
        (List.range q).reverse.flatMap fun j => List.replicate (s (j + 1)) (j + 1) := by
  simp [List.range_succ]

private theorem mem_tailBlocks_le (q : ℕ) (s : ℕ → ℕ) (x : ℕ)
    (hx : x ∈ (List.range q).reverse.flatMap
      fun j => List.replicate (s (j + 1)) (j + 1)) : x ≤ q := by
  rw [List.mem_flatMap] at hx
  obtain ⟨j, hj, hmem⟩ := hx
  rw [List.mem_reverse, List.mem_range] at hj
  rw [List.mem_replicate] at hmem
  omega

private theorem getD_tailBlocks_le (q : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    (((List.range q).reverse.flatMap
      fun j => List.replicate (s (j + 1)) (j + 1))).getD t 0 ≤ q := by
  by_cases ht : t < (((List.range q).reverse.flatMap
    fun j => List.replicate (s (j + 1)) (j + 1))).length
  · rw [List.getD_eq_getElem _ _ ht]
    exact mem_tailBlocks_le q s _ (List.getElem_mem ht)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt ht)]
    exact Nat.zero_le _

private theorem length_tailBlocks (q : ℕ) (s : ℕ → ℕ) :
    (((List.range q).reverse.flatMap
      fun j => List.replicate (s (j + 1)) (j + 1))).length = ∑ v ∈ Icc 1 q, s v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [tailBlocks_succ, List.length_append, List.length_replicate, ih,
      sum_Icc_succ_top (by omega : 1 ≤ q + 1) s]
    omega

private theorem length_normalForm (q : ℕ) (s : ℕ → ℕ) :
    (diagonalNormalForm q s).length = q + ∑ v ∈ Icc 1 q, s v := by
  rw [normalForm_eq, List.length_append, List.length_range', length_tailBlocks]

private theorem le_tailBlocks_getD (q : ℕ) (s : ℕ → ℕ) (h m : ℕ) (hh : 0 < h) :
    h ≤ (((List.range q).reverse.flatMap
      fun j => List.replicate (s (j + 1)) (j + 1))).getD m 0 ↔
      h ≤ q ∧ m < ∑ j ∈ Icc h q, s j := by
  induction q generalizing m with
  | zero => simp [hh.ne']
  | succ q ih =>
    rw [tailBlocks_succ]
    by_cases hm : m < s (q + 1)
    · rw [List.getD_append _ _ _ _ (by simpa using hm), List.getD_replicate _ hm]
      refine ⟨fun hq => ⟨hq, ?_⟩, And.left⟩
      rw [sum_Icc_succ_top hq]
      omega
    · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hm),
        List.length_replicate, ih]
      by_cases hq : h ≤ q
      · rw [sum_Icc_succ_top (by omega : h ≤ q + 1)]
        omega
      · by_cases heq : h = q + 1
        · subst heq
          simp [hm]
        · omega

private theorem nf_get_succ (q : ℕ) (s : ℕ → ℕ) (j : ℕ) (hj : j < q) :
    diagonalOfList (diagonalNormalForm q s) (j + 1) = j + 1 := by
  rw [diagonalOfList, normalForm_eq, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by simpa using hj),
    List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_range' (by simpa using hj)]
  omega

private theorem nf_get_head (q : ℕ) (s : ℕ → ℕ) (k : ℕ) (h1 : 1 ≤ k)
    (hkq : k ≤ q) : diagonalOfList (diagonalNormalForm q s) k = k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  exact nf_get_succ q s j (by omega)

private theorem nf_get_tail (q : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    diagonalOfList (diagonalNormalForm q s) (q + 1 + t) =
      (((List.range q).reverse.flatMap
        fun j => List.replicate (s (j + 1)) (j + 1))).getD t 0 := by
  rw [show q + 1 + t = q + t + 1 from by omega, diagonalOfList, normalForm_eq,
    List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by simp [List.length_range']),
    List.length_range']
  congr 1
  omega

private theorem count_tailBlocks (q : ℕ) (s : ℕ → ℕ) (v : ℕ)
    (hv : v ∈ Icc 1 q) :
    (((List.range q).reverse.flatMap
      fun j => List.replicate (s (j + 1)) (j + 1))).count v = s v := by
  induction q with
  | zero =>
    rw [mem_Icc] at hv
    omega
  | succ q ih =>
    rw [tailBlocks_succ, List.count_append, List.count_replicate]
    by_cases heq : v = q + 1
    · subst heq
      have hnotmem : q + 1 ∉ (List.range q).reverse.flatMap
          fun j => List.replicate (s (j + 1)) (j + 1) := by
        intro hmem
        have := mem_tailBlocks_le q s _ hmem
        omega
      rw [List.count_eq_zero_of_not_mem hnotmem]
      simp
    · have hvq : v ∈ Icc 1 q := by
        rw [mem_Icc] at hv ⊢
        omega
      rw [ih hvq]
      have hne : (q + 1) ≠ v := fun h => heq h.symm
      simp [hne]

private theorem card_filter_getD_eq_count (l : List ℕ) (v : ℕ) :
    ((Finset.range l.length).filter (fun t => l.getD t 0 = v)).card =
      l.count v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter, List.count_cons, ← ih, Finset.card_filter,
      List.length_cons, sum_range_succ']
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) ?_
    · rw [List.getD_cons_succ]
    · have h0 : (a :: t).getD 0 0 = a := rfl
      rw [h0]
      by_cases h : a = v
      · subst h
        simp
      · simp [h]

private theorem nf_eq_zero_of_large (q : ℕ) (s : ℕ → ℕ) (k : ℕ)
    (hk : (diagonalNormalForm q s).length < k) :
    diagonalOfList (diagonalNormalForm q s) k = 0 := by
  rw [diagonalOfList,
    List.getD_eq_default _ _ (by rw [List.length_cons]; omega)]

private def mult {n : ℕ} (p : Nat.Partition n) (v : ℕ) : ℕ :=
  ((Icc (height p + 1) (2 * n)).filter
    (fun k => diagonalSequence p.parts k = v)).card

private theorem card_filter_ge_eq_sum {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (h : ℕ) :
    ((Icc (height p + 1) (2 * n)).filter
        (fun k => h ≤ diagonalSequence p.parts k)).card =
      ∑ j ∈ Icc h (height p), mult p j := by
  have eLHS : ((Icc (height p + 1) (2 * n)).filter
          (fun k => h ≤ diagonalSequence p.parts k)).card =
        ∑ t ∈ Icc (height p + 1) (2 * n),
          (if h ≤ diagonalSequence p.parts t then 1 else 0) :=
    Finset.card_filter _ _
  have eRHS : (∑ j ∈ Icc h (height p), mult p j) =
        ∑ j ∈ Icc h (height p), ∑ t ∈ Icc (height p + 1) (2 * n),
          (if diagonalSequence p.parts t = j then 1 else 0) := by
    apply sum_congr rfl
    intro j _
    rw [mult, Finset.card_filter]
  rw [eLHS, eRHS, sum_comm]
  apply sum_congr rfl
  intro t _
  have hdt : diagonalSequence p.parts t ≤ height p := diag_le_height hn p t
  rw [sum_ite_eq]
  by_cases hle : h ≤ diagonalSequence p.parts t
  · have hmem : diagonalSequence p.parts t ∈ Icc h (height p) :=
      mem_Icc.mpr ⟨hle, hdt⟩
    simp [hle, hmem]
  · have hmem : diagonalSequence p.parts t ∉ Icc h (height p) := by
      intro hcon
      exact hle (mem_Icc.mp hcon).1
    simp [hle, hmem]

private theorem filter_ge_eq_Icc {n : ℕ} (p : Nat.Partition n) (h : ℕ) :
    ((Icc (height p + 1) (2 * n)).filter
        (fun k => h ≤ diagonalSequence p.parts k)) =
      Icc (height p + 1) (height p +
        ((Icc (height p + 1) (2 * n)).filter
          (fun k => h ≤ diagonalSequence p.parts k)).card) := by
  ext t
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hq1t, htL⟩, hdt⟩
    have hsub : Icc (height p + 1) t ⊆
        (Icc (height p + 1) (2 * n)).filter
          (fun k => h ≤ diagonalSequence p.parts k) := by
      intro u hu
      obtain ⟨hq1u, hut⟩ := mem_Icc.mp hu
      have hqu : height p ≤ u := by omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1u, le_trans hut htL⟩,
        le_trans hdt (height_antitone p u t hqu hut)⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    refine ⟨hq1t, by omega⟩
  · rintro ⟨hq1t, htqm⟩
    have hmL : ((Icc (height p + 1) (2 * n)).filter
          (fun k => h ≤ diagonalSequence p.parts k)).card ≤ 2 * n - height p := by
      have hsub := filter_subset (fun k => h ≤ diagonalSequence p.parts k)
        (Icc (height p + 1) (2 * n))
      have hcard := card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    have htL : t ≤ 2 * n := by omega
    refine ⟨⟨hq1t, htL⟩, ?_⟩
    by_contra hc
    have hsub : (Icc (height p + 1) (2 * n)).filter
          (fun k => h ≤ diagonalSequence p.parts k) ⊆
        Icc (height p + 1) (t - 1) := by
      intro u hu
      obtain ⟨huIcc, hdu⟩ := mem_filter.mp hu
      obtain ⟨hq1u, -⟩ := mem_Icc.mp huIcc
      refine mem_Icc.mpr ⟨hq1u, ?_⟩
      by_contra hcon
      have htu : t ≤ u := by omega
      have hqt : height p ≤ t := by omega
      have hle := height_antitone p t u hqt htu
      exact hc (le_trans hdu hle)
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega

private theorem le_diag_iff_lt_card {n : ℕ} (p : Nat.Partition n)
    (h k : ℕ) (hh : 1 ≤ h) (hk : height p < k) :
    h ≤ diagonalSequence p.parts k ↔
      k - (height p + 1) <
        ((Icc (height p + 1) (2 * n)).filter
          (fun t => h ≤ diagonalSequence p.parts t)).card := by
  by_cases hkL : k ≤ 2 * n
  · have hkIcc : k ∈ Icc (height p + 1) (2 * n) :=
      mem_Icc.mpr ⟨by omega, hkL⟩
    have heq := filter_ge_eq_Icc p h
    constructor
    · intro hle
      have hmem : k ∈ (Icc (height p + 1) (2 * n)).filter
          (fun t => h ≤ diagonalSequence p.parts t) :=
        mem_filter.mpr ⟨hkIcc, hle⟩
      rw [heq, mem_Icc] at hmem
      obtain ⟨-, hkm⟩ := hmem
      omega
    · intro hlt
      have hmem : k ∈ Icc (height p + 1) (height p +
          ((Icc (height p + 1) (2 * n)).filter
            (fun t => h ≤ diagonalSequence p.parts t)).card) :=
        mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← heq] at hmem
      exact (mem_filter.mp hmem).2
  · have hkL' : 2 * n < k := not_le.mp hkL
    have hd0 : diagonalSequence p.parts k = 0 := diag_eq_zero_of_gt p k hkL'
    have hmL : ((Icc (height p + 1) (2 * n)).filter
          (fun t => h ≤ diagonalSequence p.parts t)).card ≤ 2 * n - height p := by
      have hsub := filter_subset (fun t => h ≤ diagonalSequence p.parts t)
        (Icc (height p + 1) (2 * n))
      have hcard := card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    constructor
    · intro hle
      omega
    · intro _
      omega

private theorem seq_eq {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    diagonalSequence p.parts =
      diagonalOfList (diagonalNormalForm (height p) (mult p)) := by
  funext k
  rcases Nat.lt_or_ge k 1 with hk0 | hk1
  · have hk0' : k = 0 := by omega
    subst hk0'
    rw [diag_zero]
    rfl
  · rcases Nat.lt_or_ge k (height p + 1) with hkq | hkq
    · have hkq' : k ≤ height p := by omega
      rw [height_full p k (mem_Icc.mpr ⟨hk1, hkq'⟩),
        nf_get_head _ _ k hk1 hkq']
    · have hkgt : height p < k := by omega
      have htail : diagonalOfList (diagonalNormalForm (height p) (mult p)) k =
          (((List.range (height p)).reverse.flatMap
            fun j => List.replicate (mult p (j + 1)) (j + 1))).getD
            (k - height p - 1) 0 := by
        have hkk : k = height p + 1 + (k - height p - 1) := by omega
        conv_lhs => rw [hkk]
        exact nf_get_tail _ _ _
      rw [htail]
      have hiff : ∀ h : ℕ, h ≤ diagonalSequence p.parts k ↔
          h ≤ (((List.range (height p)).reverse.flatMap
            fun j => List.replicate (mult p (j + 1)) (j + 1))).getD
            (k - height p - 1) 0 := by
        intro h
        rcases Nat.eq_zero_or_pos h with rfl | hh
        · simp
        · rcases Nat.lt_or_ge h (height p + 1) with hle | hle
          · have hle' : h ≤ height p := by omega
            have hsub : k - (height p + 1) = k - height p - 1 := by omega
            rw [le_diag_iff_lt_card p h k hh hkgt,
              le_tailBlocks_getD _ _ _ _ hh, hsub,
              card_filter_ge_eq_sum hn p h]
            simp [hle']
          · have hgt : height p < h := by omega
            have hd : ¬ h ≤ diagonalSequence p.parts k :=
              not_le.mpr (lt_of_le_of_lt (diag_le_height hn p k) hgt)
            have hg : ¬ h ≤ (((List.range (height p)).reverse.flatMap
              fun j => List.replicate (mult p (j + 1)) (j + 1))).getD
                (k - height p - 1) 0 :=
              not_le.mpr (lt_of_le_of_lt (getD_tailBlocks_le _ _ _) hgt)
            exact (iff_false_intro hd).trans (iff_false_intro hg).symm
      have h1 := (hiff (diagonalSequence p.parts k)).mp le_rfl
      have h2 := (hiff ((((List.range (height p)).reverse.flatMap
        fun j => List.replicate (mult p (j + 1)) (j + 1))).getD
        (k - height p - 1) 0)).mpr le_rfl
      exact le_antisymm h1 h2

private theorem sum_Icc_id (q : ℕ) : ∑ k ∈ Icc 1 q, k = q * (q + 1) / 2 := by
  have hIcc : Icc 1 q = Ico 1 (q + 1) :=
    (Finset.Ico_add_one_right_eq_Icc 1 q).symm
  have hsub : q + 1 - 1 = q := by omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, hsub]
  have hrange : (∑ k ∈ Finset.range q, (1 + k)) = ∑ i ∈ Finset.range (q + 1), i := by
    rw [Finset.sum_range_succ', add_zero]
    exact Finset.sum_congr rfl fun k _ => add_comm 1 k
  rw [hrange, Finset.sum_range_id, hsub, mul_comm (q + 1) q]

private theorem sum_normalForm (q : ℕ) (s : ℕ → ℕ) :
    (diagonalNormalForm q s).sum = q * (q + 1) / 2 + ∑ k ∈ Icc 1 q, k * s k := by
  have hrange : ∀ q : ℕ, (List.range' 1 q).sum = ∑ k ∈ Icc 1 q, k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range'_concat, List.sum_append, List.sum_singleton, ih,
        sum_Icc_succ_top (by omega : 1 ≤ q + 1) _]
      omega
  have htail : ∀ q : ℕ, (((List.range q).reverse.flatMap
      fun j => List.replicate (s (j + 1)) (j + 1))).sum = ∑ k ∈ Icc 1 q, k * s k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [tailBlocks_succ, List.sum_append, List.sum_replicate, ih,
        sum_Icc_succ_top (by omega : 1 ≤ q + 1) _]
      simp only [smul_eq_mul]
      ac_rfl
  rw [normalForm_eq, List.sum_append, hrange, htail, sum_Icc_id]

private theorem sum_getD_eq_sum (l : List ℕ) (M : ℕ) (hM : l.length ≤ M) :
    ∑ i ∈ Finset.range M, l.getD i 0 = l.sum := by
  induction l generalizing M with
  | nil => simp
  | cons a t ih =>
    cases M with
    | zero =>
      rw [List.length_cons] at hM
      omega
    | succ M =>
      have hM' : t.length ≤ M := by
        rw [List.length_cons] at hM
        omega
      rw [sum_range_succ']
      simp only [List.getD_cons_succ]
      have h0 : (a :: t).getD 0 0 = a := rfl
      rw [h0, ih _ hM', List.sum_cons]
      omega

private theorem sum_nf_range (q : ℕ) (s : ℕ → ℕ) (M : ℕ)
    (hM : (diagonalNormalForm q s).length ≤ M) :
    ∑ k ∈ Icc 1 M, diagonalOfList (diagonalNormalForm q s) k =
      (diagonalNormalForm q s).sum := by
  have hIcc : Icc 1 M = Ico 1 (M + 1) :=
    (Finset.Ico_add_one_right_eq_Icc 1 M).symm
  have hsub : M + 1 - 1 = M := by omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, hsub]
  have hget : ∀ i : ℕ, diagonalOfList (diagonalNormalForm q s) (1 + i) =
      (diagonalNormalForm q s).getD i 0 := by
    intro i
    rw [add_comm (1 : ℕ) i, diagonalOfList, List.getD_cons_succ]
  simp only [hget]
  exact sum_getD_eq_sum _ _ hM

private theorem sum_diag_eq_of_ge {n : ℕ} (p : Nat.Partition n) (M : ℕ)
    (hM : 2 * n ≤ M) : ∑ k ∈ Icc 1 M, diagonalSequence p.parts k = n := by
  have hsub : Icc 1 (2 * n) ⊆ Icc 1 M := Icc_subset_Icc le_rfl hM
  have hzero : ∀ x ∈ Icc 1 M, x ∉ Icc 1 (2 * n) →
      diagonalSequence p.parts x = 0 := by
    intro x hxM hx
    have hx1 := (mem_Icc.mp hxM).1
    have hx2n : 2 * n < x := by
      by_contra hc
      exact hx (mem_Icc.mpr ⟨hx1, not_lt.mp hc⟩)
    exact diag_eq_zero_of_gt p x hx2n
  exact (sum_subset hsub hzero).symm.trans (diag_sum p)

private theorem sum_eq {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    height p * (height p + 1) / 2 +
        ∑ k ∈ Icc 1 (height p), k * mult p k = n := by
  set M := max (diagonalNormalForm (height p) (mult p)).length (2 * n)
    with hMdef
  have hlen : (diagonalNormalForm (height p) (mult p)).length ≤ M := by
    rw [hMdef]
    exact le_max_left _ _
  have h2n : 2 * n ≤ M := by
    rw [hMdef]
    exact le_max_right _ _
  have h1 := sum_nf_range (height p) (mult p) M hlen
  have h2 := sum_diag_eq_of_ge p M h2n
  have h3 := seq_eq hn p
  rw [h3] at h2
  rw [h1, sum_normalForm] at h2
  exact h2

private theorem nf_next_ne (q' : ℕ) (s' : ℕ → ℕ) :
    diagonalOfList (diagonalNormalForm q' s') (q' + 1) ≠ q' + 1 := by
  have hval : diagonalOfList (diagonalNormalForm q' s') (q' + 1) =
      (((List.range q').reverse.flatMap
        fun j => List.replicate (s' (j + 1)) (j + 1))).getD 0 0 := by
    have hkk : q' + 1 = q' + 1 + 0 := by omega
    rw [hkk]
    exact nf_get_tail _ _ _
  rw [hval]
  exact ne_of_lt (lt_of_le_of_lt (getD_tailBlocks_le _ _ _) (Nat.lt_succ_self _))

private theorem eq_height {n : ℕ} (p : Nat.Partition n) (q' : ℕ)
    (s' : ℕ → ℕ)
    (heq : diagonalSequence p.parts =
      diagonalOfList (diagonalNormalForm q' s')) : q' = height p := by
  apply le_antisymm
  · by_contra hc
    have hlt : height p < q' := not_le.mp hc
    have h1 : diagonalSequence p.parts (height p + 1) = height p + 1 := by
      rw [heq]
      exact nf_get_head q' s' (height p + 1) (by omega) (by omega)
    exact height_spec p h1
  · by_contra hc
    have hlt : q' < height p := not_le.mp hc
    have h1 : diagonalSequence p.parts (q' + 1) = q' + 1 :=
      height_min p q' hlt
    have h2 : diagonalSequence p.parts (q' + 1) ≠ q' + 1 := by
      rw [heq]
      exact nf_next_ne q' s'
    exact h2 h1

private theorem mult_eq_card_of_ge {n : ℕ} (p : Nat.Partition n) (v M : ℕ)
    (hv : 1 ≤ v) (hM : 2 * n ≤ M) :
    mult p v = ((Icc (height p + 1) M).filter
      (fun k => diagonalSequence p.parts k = v)).card := by
  rw [mult, Finset.card_filter, Finset.card_filter]
  have hsub : Icc (height p + 1) (2 * n) ⊆ Icc (height p + 1) M :=
    Icc_subset_Icc le_rfl hM
  apply sum_subset hsub
  intro x hxM hx
  have hx2n : 2 * n < x := by
    by_contra hc
    exact hx (mem_Icc.mpr ⟨(mem_Icc.mp hxM).1, not_lt.mp hc⟩)
  rw [diag_eq_zero_of_gt p x hx2n]
  have hne : (0 : ℕ) ≠ v := by omega
  simp [hne]

private theorem card_range_eq_card_Icc (q' : ℕ) (s' : ℕ → ℕ) (v : ℕ) :
    ((Finset.range (((List.range q').reverse.flatMap
        fun j => List.replicate (s' (j + 1)) (j + 1))).length).filter
        (fun t => (((List.range q').reverse.flatMap
          fun j => List.replicate (s' (j + 1)) (j + 1))).getD t 0 = v)).card =
      ((Icc (q' + 1) (q' + (((List.range q').reverse.flatMap
        fun j => List.replicate (s' (j + 1)) (j + 1))).length)).filter
        (fun k => diagonalOfList (diagonalNormalForm q' s') k = v)).card := by
  rw [Finset.card_filter, Finset.card_filter]
  have hIcc : Icc (q' + 1) (q' + (((List.range q').reverse.flatMap
      fun j => List.replicate (s' (j + 1)) (j + 1))).length) =
      Ico (q' + 1) (q' + (((List.range q').reverse.flatMap
      fun j => List.replicate (s' (j + 1)) (j + 1))).length + 1) :=
    (Finset.Ico_add_one_right_eq_Icc _ _).symm
  have hsub : q' + (((List.range q').reverse.flatMap
      fun j => List.replicate (s' (j + 1)) (j + 1))).length + 1 - (q' + 1) =
      (((List.range q').reverse.flatMap
      fun j => List.replicate (s' (j + 1)) (j + 1))).length := by omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, hsub]
  apply sum_congr rfl
  intro t _
  rw [nf_get_tail]

private theorem count_eq_card_of_ge (q' : ℕ) (s' : ℕ → ℕ) (v M : ℕ)
    (hv : v ∈ Icc 1 q') (hM : (diagonalNormalForm q' s').length ≤ M) :
    s' v = ((Icc (q' + 1) M).filter
      (fun k => diagonalOfList (diagonalNormalForm q' s') k = v)).card := by
  have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
  have hcount : s' v = ((Finset.range (((List.range q').reverse.flatMap
      fun j => List.replicate (s' (j + 1)) (j + 1))).length).filter
      (fun t => (((List.range q').reverse.flatMap
        fun j => List.replicate (s' (j + 1)) (j + 1))).getD t 0 = v)).card := by
    rw [card_filter_getD_eq_count]
    exact (count_tailBlocks q' s' v hv).symm
  rw [hcount, card_range_eq_card_Icc]
  have hlen : q' + (((List.range q').reverse.flatMap
      fun j => List.replicate (s' (j + 1)) (j + 1))).length =
      (diagonalNormalForm q' s').length := by
    rw [length_normalForm, length_tailBlocks]
  have hsub : Icc (q' + 1) (q' + (((List.range q').reverse.flatMap
      fun j => List.replicate (s' (j + 1)) (j + 1))).length) ⊆
      Icc (q' + 1) M := by
    apply Icc_subset_Icc le_rfl
    omega
  rw [Finset.card_filter, Finset.card_filter]
  apply sum_subset hsub
  intro x hxM hx
  have hxB : q' + (((List.range q').reverse.flatMap
      fun j => List.replicate (s' (j + 1)) (j + 1))).length < x := by
    by_contra hc
    exact hx (mem_Icc.mpr ⟨(mem_Icc.mp hxM).1, not_lt.mp hc⟩)
  have h0 : diagonalOfList (diagonalNormalForm q' s') x = 0 := by
    apply nf_eq_zero_of_large
    omega
  rw [h0]
  have hne : (0 : ℕ) ≠ v := by omega
  simp [hne]

private theorem eq_mult {n : ℕ} (p : Nat.Partition n) (q' : ℕ)
    (s' : ℕ → ℕ)
    (heq : diagonalSequence p.parts =
      diagonalOfList (diagonalNormalForm q' s')) (k : ℕ)
    (hk : k ∈ Icc 1 (height p)) : s' k = mult p k := by
  have hqq : q' = height p := eq_height p q' s' heq
  subst hqq
  set M := max (2 * n) (diagonalNormalForm (height p) s').length with hMdef
  have h2n : 2 * n ≤ M := by
    rw [hMdef]
    exact le_max_left _ _
  have hlen : (diagonalNormalForm (height p) s').length ≤ M := by
    rw [hMdef]
    exact le_max_right _ _
  have e1 := mult_eq_card_of_ge p k M (mem_Icc.mp hk).1 h2n
  have e2 := count_eq_card_of_ge (height p) s' k M hk hlen
  rw [e1, e2, heq]

end exists_unique_diagonalNormalForm

open exists_unique_diagonalNormalForm in
/-- **Existence and uniqueness of the diagonal normal form.** Write $v^{(m)}$ for $m$ copies of
$v$. For every partition $\alpha$ of $n \ge 1$ there are an integer $q > 0$ and natural numbers
$s_1, \dots, s_q$ such that the diagonal sequence of $\alpha$, indexed from $0$, is
$(0, 1, 2, \dots, q, q^{(s_q)}, (q-1)^{(s_{q-1})}, \dots, 1^{(s_1)}, 0, 0, \dots)$ and
$q(q+1)/2 + \sum_{k=1}^{q} k s_k = n$. Moreover $q$ and $s_1, \dots, s_q$ are unique: if
$q' > 0$ and $s'_1, \dots, s'_{q'}$ give the same diagonal sequence, then $q' = q$ and
$s'_k = s_k$ for $1 \le k \le q$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 1. -/
public theorem exists_unique_diagonalNormalForm {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) :
    ∃ q, 0 < q ∧ ∃ s : ℕ → ℕ,
      diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s) ∧
      q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n ∧
      ∀ q' (s' : ℕ → ℕ), 0 < q' →
        diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q' s') →
        q' = q ∧ ∀ k ∈ Finset.Icc 1 q, s' k = s k := by
  refine ⟨height p, height_pos hn p, mult p, seq_eq hn p, sum_eq hn p, ?_⟩
  intro q' s' _ heq
  exact ⟨eq_height p q' s' heq, fun k hk => eq_mult p q' s' heq k hk⟩

end MetaMathlibExt
