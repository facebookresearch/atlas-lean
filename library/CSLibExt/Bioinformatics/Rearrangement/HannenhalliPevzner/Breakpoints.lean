/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Cycles
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Breakpoints and adjacencies

The breakpoints `sbreaks n π` of a signed permutation are the black edges of its breakpoint graph
that are not gray edges: with `fixCount n π` the number of positions fixed by the step, which are
the two ends of each black edge that is also a gray edge, `2 * sbreaks n π + fixCount n π = 2n + 2`
(`two_mul_sbreaks_add_fixCount`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

/-- The unsigned breakpoint count of a list is the number of its adjacent pairs that do not differ
by one. -/
theorem gapCount_eq_sum (l : List ℤ) :
    gapCount l = ∑ p ∈ Finset.range (l.length - 1),
      if (l.getD (p + 1) 0 - l.getD p 0).natAbs = 1 then 0 else 1 := by
  induction l with
  | nil => simp [gapCount]
  | cons a t ih =>
    cases t with
    | nil => simp [gapCount]
    | cons b t =>
      simp only [gapCount, List.length_cons]
      rw [show t.length + 1 + 1 - 1 = (t.length + 1 - 1) + 1 by omega,
        Finset.sum_range_succ' _ (t.length + 1 - 1)]
      rw [ih]
      simp only [List.length_cons, List.getD_cons_succ, List.getD_cons_zero]
      omega

/-- The two entries of the doubling of the entry `k` of a list. -/
theorem dbl_getElem?_pair (π : List ℤ) (k : ℕ) (hk : k < π.length) :
    (dbl π)[2 * k]? = some (dblFirst π[k]) ∧ (dbl π)[2 * k + 1]? = some (dblLast π[k]) := by
  induction π generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [dbl_cons, dblOne_eq_first_last]
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < xs.length := by simpa using hk
      have e1 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [e1, show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega]
      rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
      simpa using ih k hk'

/-- The two positions `2k + 1` and `2k + 2` of the unsigned image hold the two values `2m - 1` and
`2m` of an entry, in one of the two orders. -/
theorem image_pair {n : ℕ} {π : List ℤ} (h : SValid n π) {k : ℕ} (hk : k < n) :
    ∃ m, 1 ≤ m ∧ ((img n π (2 * k + 1) = 2 * m - 1 ∧ img n π (2 * k + 2) = 2 * m) ∨
      (img n π (2 * k + 1) = 2 * m ∧ img n π (2 * k + 2) = 2 * m - 1)) := by
  have hlen : k < π.length := by rw [SValid_length n π h]; exact hk
  have hmem := SValid_imp_memRange n π h π[k] (List.getElem_mem hlen)
  obtain ⟨e1, e2⟩ := dbl_getElem?_pair π k hlen
  have i1 : img n π (2 * k + 1) = (dblFirst π[k]).toNat := by
    unfold img
    rw [List.getD_eq_getElem?_getD, image_getElem?_succ h (2 * k)]
    simp [e1, show 2 * k < 2 * n by omega]
  have i2 : img n π (2 * k + 2) = (dblLast π[k]).toNat := by
    unfold img
    rw [List.getD_eq_getElem?_getD, show 2 * k + 2 = (2 * k + 1) + 1 by rfl,
      image_getElem?_succ h (2 * k + 1)]
    simp [e2, show 2 * k + 1 < 2 * n by omega]
  refine ⟨π[k].natAbs, hmem.1, ?_⟩
  rw [i1, i2]
  unfold dblFirst dblLast
  split_ifs with hx
  · left; omega
  · right; omega

/-- The adjacent positions `2s` and `2s + 1` of the unsigned image hold consecutive values exactly
when they hold the two ends of a gray edge. -/
theorem adj_iff {n : ℕ} {π : List ℤ} (h : SValid n π) {s : ℕ} (hs : s ≤ n) :
    (img n π (2 * s + 1) = img n π (2 * s) + 1 ∨ img n π (2 * s) = img n π (2 * s + 1) + 1) ↔
      img n π (2 * s + 1) = blk (img n π (2 * s)) := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  constructor
  · intro hadj
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have h0 : img n π 0 = 0 := by
        unfold img
        rw [List.getD_eq_getElem?_getD, image_getElem?_zero]
        rfl
      have hb : blk 0 = 1 := by decide
      simp only [Nat.mul_zero, h0, hb, Nat.zero_add] at hadj ⊢
      omega
    · rw [blk_eq]
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      obtain ⟨m, hm, hpair⟩ := image_pair h (k := k) (by omega)
      have hne : img n π (2 * k + 1) ≠ img n π (2 * (k + 1) + 1) := by
        intro e
        have := (List.Nodup.getElem_inj_iff (image_nodup h)).mp
          (by simpa [img, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show 2 * k + 1 < (image n π).length by
              rw [image_length h]; omega),
            List.getElem?_eq_getElem (show 2 * (k + 1) + 1 < (image n π).length by
              rw [image_length h]; omega)] using e)
        omega
      rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hadj hne ⊢
      rcases hpair with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rw [a2] at hadj ⊢
        rw [a1] at hne
        split_ifs <;> omega
      · rw [a2] at hadj ⊢
        rw [a1] at hne
        split_ifs <;> omega
  · intro e
    rw [e, blk_eq]
    split_ifs <;> omega

theorem sum_range_odd_even (f : ℕ → ℕ) (n : ℕ) :
    ∑ p ∈ Finset.range (2 * n + 1), f p =
      ∑ s ∈ Finset.range (n + 1), f (2 * s) + ∑ k ∈ Finset.range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun s => f (2 * s)) (n + 1),
      Finset.sum_range_succ (fun k => f (2 * k + 1)) n]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    omega

theorem sum_range_two_mul (f : ℕ → ℕ) (m : ℕ) :
    ∑ x ∈ Finset.range (2 * m), f x = ∑ s ∈ Finset.range m, (f (2 * s) + f (2 * s + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    omega

theorem getD_map_ofNat (l : List ℕ) (p : ℕ) :
    (l.map Int.ofNat).getD p 0 = ((l.getD p 0 : ℕ) : ℤ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[p]? <;> simp

/-- The unsigned image as a list of integers. -/
theorem image_map_ofNat {n : ℕ} {π : List ℤ} (h : SValid n π) :
    (image n π).map Int.ofNat = 0 :: dbl π ++ [((2 * n + 1 : ℕ) : ℤ)] := by
  have hd := dbl_valid h
  unfold UValid at hd
  unfold image
  rw [List.map_map]
  have hnn : ∀ x ∈ (0 :: dbl π ++ [((2 * n + 1 : ℕ) : ℤ)]), 0 ≤ x := by
    intro x hx
    have hx' : x = 0 ∨ x ∈ dbl π ∨ x = ((2 * n + 1 : ℕ) : ℤ) := by simpa [or_assoc] using hx
    rcases hx' with rfl | hx | rfl
    · exact le_rfl
    · have := hd.mem_iff.mp hx
      simp only [List.mem_map] at this
      obtain ⟨k, -, rfl⟩ := this
      exact Int.natCast_nonneg k
    · exact Int.natCast_nonneg _
  rw [List.map_congr_left (g := id)]
  · simp
  · intro x hx
    simp only [Function.comp_apply, id]
    exact Int.toNat_of_nonneg (hnn x hx)

/-- The breakpoints are the adjacent positions of the unsigned image whose values do not differ
by one. -/
theorem sbreaks_eq_sum {n : ℕ} {π : List ℤ} (h : SValid n π) :
    sbreaks n π = ∑ p ∈ Finset.range (2 * n + 1),
      if (img n π (p + 1) = img n π p + 1 ∨ img n π p = img n π (p + 1) + 1) then 0 else 1 := by
  rw [sbreaks_eq_ubreaks_dbl_of_valid n π h]
  unfold ubreaks
  rw [show (0 :: dbl π ++ [Int.ofNat (2 * n + 1)]) = (image n π).map Int.ofNat from
    (image_map_ofNat h).symm, gapCount_eq_sum, List.length_map, image_length h,
    show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  apply Finset.sum_congr rfl
  intro p _
  unfold img
  rw [getD_map_ofNat, getD_map_ofNat]
  have : ((((image n π).getD (p + 1) 0 : ℕ) : ℤ) - (((image n π).getD p 0 : ℕ) : ℤ)).natAbs = 1 ↔
      ((image n π).getD (p + 1) 0 = (image n π).getD p 0 + 1 ∨
        (image n π).getD p 0 = (image n π).getD (p + 1) 0 + 1) := by
    omega
  simp only [this]

/-- A black edge `{2s, 2s + 1}` is a gray edge exactly when `2s` is fixed by the step. -/
theorem fixed_iff {n : ℕ} {π : List ℤ} (h : SValid n π) {s : ℕ} (hs : s ≤ n) :
    cycleStep n π (2 * s) = 2 * s ↔ img n π (2 * s + 1) = blk (img n π (2 * s)) := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have hlt : 2 * s < 2 * n + 2 := by omega
  have hb : blk (2 * s) = 2 * s + 1 := by rw [blk_eq]; split_ifs <;> omega
  have hlt1 : 2 * s + 1 < 2 * n + 2 := by omega
  rw [cycleStep_eq]
  simp only [Function.comp_apply, hb, gray]
  have hv : blk (img n π (2 * s + 1)) < 2 * n + 2 := blk_lt hN (img_lt h hlt1)
  constructor
  · intro e
    have := congrArg (img n π) e
    rw [img_pos h hv] at this
    rw [← this, blk_blk]
  · intro e
    rw [e, blk_blk, pos_img h hlt]

/-- The two ends of a black edge are fixed together. -/
theorem fixed_blk_iff {n : ℕ} {π : List ℤ} (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) :
    cycleStep n π (blk x) = blk x ↔ cycleStep n π x = x := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have hG := matching_gray h
  have hb := blk_lt hN hx
  rw [cycleStep_eq]
  simp only [Function.comp_apply, blk_blk]
  constructor
  · intro e
    have := congrArg (gray n π) e
    rw [hG.inv _ hx] at this
    exact this.symm
  · intro e
    have := congrArg (gray n π) e
    rw [hG.inv _ hb] at this
    exact this.symm

/-- **Breakpoints and cycles.** The breakpoints are the black edges that are not gray edges, and
each black edge that is a gray edge gives two fixed positions of the step. -/
theorem two_mul_sbreaks_add_fixCount {n : ℕ} {π : List ℤ} (h : SValid n π) :
    2 * sbreaks n π + fixCount n π = 2 * n + 2 := by
  classical
  have hN : (2 * n + 2) % 2 = 0 := by omega
  rw [sbreaks_eq_sum h, sum_range_odd_even]
  -- the odd gaps are the two ends of an entry
  have hodd : ∑ k ∈ Finset.range n,
      (if (img n π (2 * k + 1 + 1) = img n π (2 * k + 1) + 1 ∨
        img n π (2 * k + 1) = img n π (2 * k + 1 + 1) + 1) then 0 else 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    obtain ⟨m, hm, hpair⟩ := image_pair h hk'
    simp only [show 2 * k + 1 + 1 = 2 * k + 2 from rfl]
    have hc : (img n π (2 * k + 2) = img n π (2 * k + 1) + 1 ∨
        img n π (2 * k + 1) = img n π (2 * k + 2) + 1) := by
      rcases hpair with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega
    simp only [hc, ↓reduceIte]
  rw [hodd, Nat.add_zero]
  -- the fixed positions
  have hfix : fixCount n π = ∑ x ∈ Finset.range (2 * (n + 1)),
      (if cycleStep n π x = x then 1 else 0) := by
    unfold fixCount fixPts
    rw [Finset.card_filter, show 2 * (n + 1) = 2 * n + 2 by omega]
  rw [hfix, sum_range_two_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have key : ∀ s ∈ Finset.range (n + 1),
      (2 * (if img n π (2 * s + 1) = img n π (2 * s) + 1 ∨
        img n π (2 * s) = img n π (2 * s + 1) + 1 then 0 else 1)) +
      ((if cycleStep n π (2 * s) = 2 * s then 1 else 0) +
        (if cycleStep n π (2 * s + 1) = 2 * s + 1 then 1 else 0)) = 2 := by
    intro s hs
    have hs' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hadj := adj_iff h hs'
    have hf := fixed_iff h hs'
    have hlt : 2 * s < 2 * n + 2 := by omega
    have hb : blk (2 * s) = 2 * s + 1 := by rw [blk_eq]; split_ifs <;> omega
    have hf2 := fixed_blk_iff h hlt
    rw [hb] at hf2
    by_cases ha : (img n π (2 * s + 1) = img n π (2 * s) + 1 ∨
        img n π (2 * s) = img n π (2 * s + 1) + 1)
    · have h1 := hf.mpr (hadj.mp ha)
      have h2 := hf2.mpr h1
      simp only [ha, h1, h2, ↓reduceIte]
    · have h1 : ¬ cycleStep n π (2 * s) = 2 * s := fun e => ha (hadj.mpr (hf.mp e))
      have h2 : ¬ cycleStep n π (2 * s + 1) = 2 * s + 1 := fun e => h1 (hf2.mp e)
      simp only [ha, h1, h2, ↓reduceIte]
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- **The cycle formula.** `b - c = n + 1 - (number of orbits of the step) / 2`: twice the
breakpoints plus the number of orbits is twice the cycles plus `2n + 2`. -/
theorem bc_formula {n : ℕ} {π : List ℤ} (h : SValid n π) :
    2 * sbreaks n π + numOrbits n π = 2 * cycles n π + (2 * n + 2) := by
  have h1 := two_mul_sbreaks_add_fixCount h
  have h2 := two_mul_cycles_add_fix h
  omega

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
