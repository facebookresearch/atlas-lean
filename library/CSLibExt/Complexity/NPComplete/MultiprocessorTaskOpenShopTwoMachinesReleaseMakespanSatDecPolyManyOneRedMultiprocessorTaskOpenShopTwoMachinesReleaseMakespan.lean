/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SAT reduces to two-machine multiprocessor-task open shop with release dates

`satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesReleaseMakespan` uses
PARTITION and a job forced to occupy the middle unit of the first machine's schedule.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage
  processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

section Helpers

open BitstringEncoding Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev shop (as : List ℕ) (b : ℕ) :
    MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanInstance :=
  ((2, [[0], [1]], [1, b] :: [0, b + 1] :: as.map (fun a => [a, 0]), 2 * b + 1),
    b :: 0 :: as.map (fun _ => 0))

private theorem formed (as : List ℕ) (b : ℕ) : WellFormed (shop as b) := by
  have h : MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed 2 [[0], [1]] := by
    unfold MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed
    decide
  simp [WellFormed, MultiprocessorTaskOpenShopTwoMachinesTotalCompletion.WellFormed, h]

private abbrev Idx (as : List ℕ) := Fin (as.map (fun a => [a, 0])).length.succ.succ

private def item (as : List ℕ) (j : ℕ) (hj : j < as.length) : Idx as :=
  ⟨j + 2, by simpa using hj⟩

private theorem duration (as : List ℕ) (b j : ℕ) (hj : j < as.length) (s : Fin 2) :
    processingTime (shop as b).1 (item as j hj) s = [as.getD j 0, 0].getD s 0 := by
  simp [processingTime, shop, item, List.get_eq_getElem, hj]

private def apart (x a y c : ℕ) : Prop :=
  Disjoint (Finset.Ico x (x + a)) (Finset.Ico y (y + c))

private theorem apart_iff (x a y c : ℕ) :
    apart x a y c ↔ a = 0 ∨ c = 0 ∨ x + a ≤ y ∨ y + c ≤ x := by
  simp only [apart, Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h
    have := h (a := max x y)
    omega
  · intro h z hz
    omega

-- The two stages use distinct machines. It suffices to check each row and each column.
private theorem schedule {n : ℕ} (p σ : Fin n → Fin 2 → ℕ)
    (row : ∀ i, apart (σ i 0) (p i 0) (σ i 1) (p i 1))
    (col : ∀ i j, i < j → ∀ s, apart (σ i s) (p i s) (σ j s) (p j s)) :
    IsMPTOpenShopSchedule [[0], [1]] p σ := by
  constructor
  · intro i s t h
    change Fin 2 at s t
    have hs : s = 0 ∨ s = 1 := by omega
    have ht : t = 0 ∨ t = 1 := by omega
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · contradiction
    · exact row i
    · exact Disjoint.symm (row i)
    · contradiction
  · intro i s j t hne hshare
    have he : s = t := by
      have aux : ∀ s t : Fin 2, (∃ k, k ∈ ([[0], [1]] : List (List ℕ)).get s ∧
          k ∈ ([[0], [1]] : List (List ℕ)).get t) → s = t := by
        intro s t
        have hs : s = 0 ∨ s = 1 := by omega
        have ht : t = 0 ∨ t = 1 := by omega
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
      exact aux s t hshare
    subst t
    rcases lt_trichotomy i j with h | rfl | h
    · exact col i j h s
    · contradiction
    · exact Disjoint.symm (col j i h s)

-- Disjoint half-open intervals contained in [lo, hi) have total length at most hi - lo.
private theorem capacity {idx : Finset ℕ} {t a : ℕ → ℕ} {lo hi : ℕ}
    (hlo : ∀ j ∈ idx, lo ≤ t j) (hhi : ∀ j ∈ idx, t j + a j ≤ hi)
    (hsep : ∀ j ∈ idx, ∀ k ∈ idx, j < k → apart (t j) (a j) (t k) (a k)) :
    idx.sum a ≤ hi - lo := by
  let slots (j : ℕ) := Finset.Ico (t j) (t j + a j)
  have hd : (idx : Set ℕ).PairwiseDisjoint slots := by
    intro j hj k hk hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hsep j hj k hk h
    · exact Disjoint.symm (hsep k hk j hj h)
  have hsub : idx.biUnion slots ⊆ Finset.Ico lo hi := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hz
    exact Finset.mem_Ico.mpr ⟨(hlo j hj).trans h₁, h₂.trans_le (hhi j hj)⟩
  simpa [Finset.card_biUnion hd, slots] using Finset.card_le_card hsub

private theorem map_range_getD (as : List ℕ) :
    (List.range as.length).map (fun j => as.getD j 0) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero,
      List.map_map, Function.comp_def, List.getD_cons_succ, ih]

private theorem sum_range_getD (as : List ℕ) :
    (Finset.range as.length).sum (fun j => as.getD j 0) = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero, List.sum_cons, ih, Nat.add_comm]

private theorem backward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible (shop as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  obtain ⟨σ, ⟨row, col⟩, release, finish⟩ := h
  let u : Idx as := ⟨0, by simp⟩
  let v : Idx as := ⟨1, by simp⟩
  have bound (i : Idx as) (s : Fin 2) :
      σ i s + processingTime (shop as b).1 i s ≤ 2 * b + 1 :=
    (Finset.le_sup (f := fun t => σ i t + processingTime (shop as b).1 i t)
      (Finset.mem_univ s)).trans (finish i)
  have m₀ : 0 ∈ ([[0], [1]] : List (List ℕ)).get 0 := by decide
  have m₁ : 1 ∈ ([[0], [1]] : List (List ℕ)).get 1 := by decide
  -- The long operation of v cannot fit after the second operation of u.
  -- Hence u must perform its unit operation immediately upon release.
  have mid : σ u 0 = b := by
    have h₀ : b ≤ σ u 0 := release u 0
    have h₁ : b ≤ σ u 1 := release u 1
    have h₂ : σ u 0 + 1 ≤ 2 * b + 1 := bound u 0
    have h₃ : σ u 1 + b ≤ 2 * b + 1 := bound u 1
    have h₄ : σ v 1 + (b + 1) ≤ 2 * b + 1 := bound v 1
    have h₅ : apart (σ u 0) 1 (σ u 1) b := row u 0 1 (by decide : (0 : Fin 2) ≠ 1)
    have h₆ : apart (σ u 1) b (σ v 1) (b + 1) :=
      col u 1 v 1 (by simp [u, v]) ⟨1, m₁, m₁⟩
    rw [apart_iff] at h₅ h₆
    omega
  let t (j : ℕ) := if hj : j < as.length then σ (item as j hj) 0 else 0
  let a (j : ℕ) := as.getD j 0
  have dur (j : ℕ) (hj : j < as.length) :
      processingTime (shop as b).1 (item as j hj) 0 = a j := duration as b j hj 0
  have hdeadline (j : ℕ) (hj : j < as.length) : t j + a j ≤ 2 * b + 1 := by
    simpa only [t, dite_eq_left hj, dur] using bound (item as j hj) 0
  have hsplit (j : ℕ) (hj : j < as.length) :
      t j + a j ≤ b ∨ b + 1 ≤ t j := by
    have hh : apart (σ u 0) 1 (σ (item as j hj) 0)
        (processingTime (shop as b).1 (item as j hj) 0) :=
      col u 0 (item as j hj) 0 (by simp [u, item]) ⟨0, m₀, m₀⟩
    rw [mid, dur, apart_iff] at hh
    simp only [t, dite_eq_left hj]
    omega
  have hsep (j : ℕ) (hj : j < as.length) (k : ℕ) (hk : k < as.length) (hjk : j < k) :
      apart (t j) (a j) (t k) (a k) := by
    simp only [t, dite_eq_left hj, dite_eq_left hk, ← dur j hj, ← dur k hk]
    exact col _ 0 _ 0 (by simp [item, ne_of_lt hjk]) ⟨0, m₀, m₀⟩
  let before (j : ℕ) := t j + a j ≤ b
  let all := Finset.range as.length
  let left := all.filter before
  let right := all.filter (fun j => ¬before j)
  have hl j (hj : j ∈ left) : j < as.length ∧ before j := by
    simpa [left, all] using hj
  have hr j (hj : j ∈ right) : j < as.length ∧ ¬before j := by
    simpa [right, all] using hj
  have hls : left.sum a ≤ b := by
    simpa using capacity (idx := left) (lo := 0) (hi := b)
      (fun _ _ => Nat.zero_le _) (fun j hj => (hl j hj).2)
      (fun j hj k hk => hsep j (hl j hj).1 k (hl k hk).1)
  have hrs : right.sum a ≤ b := by
    have hcap := capacity (idx := right) (lo := b + 1) (hi := 2 * b + 1)
      (fun j hj => (hsplit j (hr j hj).1).resolve_left (hr j hj).2)
      (fun j hj => hdeadline j (hr j hj).1)
      (fun j hj k hk => hsep j (hr j hj).1 k (hr k hk).1)
    omega
  have he : left.sum a + right.sum a = 2 * b := by
    rw [Finset.sum_filter_add_sum_filter_not all before a]
    exact (sum_range_getD as).trans hsum
  let picked := (List.range as.length).filter (fun j => decide (before j))
  have hset : picked.toFinset = left := by
    ext j
    simp [picked, left, all]
  have hnodup : picked.Nodup := List.nodup_range.filter _
  have hsub := (List.filter_sublist (p := fun j => decide (before j))
    (l := List.range as.length)).map a
  rw [map_range_getD as] at hsub
  refine ⟨picked.map a, hsub, ?_⟩
  rw [← List.sum_toFinset a hnodup, hset]
  omega

private theorem placeSublist {s as : List ℕ} (hs : s.Sublist as) {l r b d : ℕ}
    (hr : b ≤ r) (hl : l + s.sum ≤ b) (hrest : r + (as.sum - s.sum) ≤ d) :
    ∃ t : List ℕ, t.length = as.length ∧
      (∀ j < as.length, (l ≤ t.getD j 0 ∧ t.getD j 0 + as.getD j 0 ≤ b) ∨
        (r ≤ t.getD j 0 ∧ t.getD j 0 + as.getD j 0 ≤ d)) ∧
      ∀ j < as.length, ∀ k < as.length, j < k →
        t.getD j 0 + as.getD j 0 ≤ t.getD k 0 ∨
          t.getD k 0 + as.getD k 0 ≤ t.getD j 0 := by
  induction hs generalizing l r with
  | slnil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons s as a hs ih =>
    have hsmall := hs.sum_le_sum (fun _ _ => Nat.zero_le _)
    simp only [List.sum_cons] at hrest
    obtain ⟨t, ht, hwin, hpair⟩ :=
      ih (l := l) (r := r + a) (by omega) hl (by omega)
    refine ⟨r :: t, by simp [ht], ?_, ?_⟩
    · rintro (_ | j) hj
      · exact Or.inr ⟨le_rfl, by simpa using (show r + a ≤ d by omega)⟩
      · simp only [List.getD_cons_succ]
        rcases hwin j (by simpa using hj) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h.2⟩
    · rintro (_ | j) hj (_ | k) hk hjk
      · omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rcases hwin k (by simpa using hk) with h | h
        · exact Or.inr (h.2.trans hr)
        · exact Or.inl h.1
      · omega
      · simpa only [List.getD_cons_succ] using
          hpair j (by simpa using hj) k (by simpa using hk) (by omega)
  | @cons_cons s as a hs ih =>
    simp only [List.sum_cons] at hl hrest
    obtain ⟨t, ht, hwin, hpair⟩ :=
      ih (l := l + a) (r := r) hr (by omega) (by omega)
    refine ⟨l :: t, by simp [ht], ?_, ?_⟩
    · rintro (_ | j) hj
      · exact Or.inl ⟨le_rfl, by simpa using (show l + a ≤ b by omega)⟩
      · simp only [List.getD_cons_succ]
        rcases hwin j (by simpa using hj) with h | h
        · exact Or.inl ⟨by omega, h.2⟩
        · exact Or.inr h
    · rintro (_ | j) hj (_ | k) hk hjk
      · omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rcases hwin k (by simpa using hk) with h | h
        · exact Or.inl h.1
        · exact Or.inl (by omega)
      · omega
      · simpa only [List.getD_cons_succ] using
          hpair j (by simpa using hj) k (by simpa using hk) (by omega)

private theorem forward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible (shop as b) := by
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨t, _, hwin, hpair⟩ :=
    placeSublist hs (l := 0) (r := b + 1) (b := b) (d := 2 * b + 1)
      (by omega) (by omega) (by omega)
  let σ (i : Idx as) (k : Fin 2) :=
    if i.val = 0 then b + k.val else if i.val = 1 then 0 else t.getD (i.val - 2) 0
  let u : Idx as := ⟨0, by simp⟩
  let v : Idx as := ⟨1, by simp⟩
  have casesJob (i : Idx as) : i = u ∨ i = v ∨ ∃ j hj, i = item as j hj := by
    obtain ⟨_ | _ | j, hi⟩ := i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, by simpa using hi, rfl⟩)
  have casesStage (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  have pu (k : Fin 2) : processingTime (shop as b).1 u k = [1, b].getD k 0 := rfl
  have pv (k : Fin 2) : processingTime (shop as b).1 v k = [0, b + 1].getD k 0 := rfl
  have su (k : Fin 2) : σ u k = b + k.val := rfl
  have sv (k : Fin 2) : σ v k = 0 := rfl
  have pi (j : ℕ) (hj : j < as.length) (k : Fin 2) :
      processingTime (shop as b).1 (item as j hj) k = [as.getD j 0, 0].getD k 0 :=
    duration as b j hj k
  have si (j : ℕ) (hj : j < as.length) (k : Fin 2) :
      σ (item as j hj) k = t.getD j 0 := by simp [σ, item]
  refine ⟨σ, schedule _ _ ?_ ?_, ?_, ?_⟩
  · intro i
    rcases casesJob i with rfl | rfl | ⟨j, hj, rfl⟩ <;>
      simp [apart_iff, pu, pv, pi, su]
  · intro i j hij k
    change i.val < j.val at hij
    rcases casesJob i with rfl | rfl | ⟨m, hm, rfl⟩ <;>
      rcases casesJob j with rfl | rfl | ⟨n, hn, rfl⟩ <;>
      simp only [u, v, item, Nat.add_lt_add_iff_right] at hij <;> try omega
    · rcases casesStage k with rfl | rfl <;> simp [apart_iff, pu, pv, su, sv]
    · have := hwin n hn
      simp at this
      rcases casesStage k with rfl | rfl <;>
        simp [apart_iff, pu, su, pi, si]
      omega
    · rcases casesStage k with rfl | rfl <;> simp [apart_iff, pv, pi]
    · have := hpair m hm n hn hij
      simp at this
      rcases casesStage k with rfl | rfl <;> simp [apart_iff, pi, si]
      omega
  · intro i k
    rcases casesJob i with rfl | rfl | ⟨j, hj, rfl⟩
    · exact Nat.le_add_right b k.val
    · exact Nat.zero_le _
    · simp [shop, item, hj]
  · intro i
    apply Finset.sup_le
    intro k _
    change σ i k + processingTime (shop as b).1 i k ≤ 2 * b + 1
    rcases casesJob i with rfl | rfl | ⟨j, hj, rfl⟩
    · rcases casesStage k with rfl | rfl <;> simp [su, pu] <;> omega
    · rcases casesStage k with rfl | rfl <;> simp [sv, pv]
      omega
    · have := hwin j hj
      simp at this
      rcases casesStage k with rfl | rfl <;> simp [si, pi] <;> omega

private theorem feasible (as : List ℕ) :
    MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible
      (shop (as.map (· * 2)) as.sum) ↔ Partition.PartitionFeasible as := by
  have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
    simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
  rw [Partition.feasible_iff_doubled_sublist]
  exact ⟨backward hsum, forward hsum⟩

-- A carry propagates from the low end of a binary payload.
private def step (carry bit : Bool) : Bool × List Bool :=
  (carry && bit, [xor carry bit])

private def lastBit (carry : Bool) : List Bool := if carry then [true] else []

private theorem inc (n : ℕ) :
    scan step lastBit true (encodeNat n) = encodeNat (n + 1) := by
  have copy (x : List Bool) : scan step lastBit false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rfl
    rw [TM2Recursive.encodeNat_eq_cons h, TM2Recursive.encodeNat_eq_cons (Nat.succ_ne_zero n)]
    rcases Nat.mod_two_eq_zero_or_one n with he | he
    · rw [show (n + 1) / 2 = n / 2 by omega]
      simp [he, show (n + 1) % 2 = 1 by omega, scan, step, copy]
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega]
      simp [he, show (n + 1) % 2 = 0 by omega, scan, step, ih (n / 2) (by omega)]

private def rows := blocks [] (fun bit => [true, true, true, bit])
  (fun _ => [true, false, true, false, false])

private def zeros := blocks [] (fun _ => []) (fun _ => [false])

private theorem rowBits (p : List Bool) :
    p.flatMap (fun bit => [true, true, true, bit]) ++ [true, false, true, false, false] =
      delimit (delimit p ++ [false]) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

private theorem rows_encode (as : List ℕ) :
    rows (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (as.map fun a => [a, 0]) := by
  induction as with
  | nil => rw [rows, List.flatMap_nil, blocks_nil]; rfl
  | cons a as ih =>
    simp only [rows, List.flatMap_cons, blocks_frame, List.nil_append, rowBits,
      List.map_cons] at ih ⊢
    rw [ih]
    rfl

private theorem zeros_encode (as : List ℕ) :
    zeros (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (as.map fun _ => (0 : ℕ)) := by
  induction as with
  | nil => rw [zeros, List.flatMap_nil, blocks_nil]; rfl
  | cons a as ih =>
    simp only [zeros, List.flatMap_cons, blocks_frame, List.nil_append,
      List.map_cons] at ih ⊢
    have empty (l : List Bool) : l.flatMap (fun _ => ([] : List Bool)) = [] := by
      induction l <;> simp_all only [List.flatMap_cons, List.nil_append, List.flatMap_nil]
    rw [ih, empty]
    rfl

private def header := delimit (encodeNat 2) ++ delimit (bitEncode ([[0], [1]] : List (List ℕ)))

-- Read the total from the first frame and the doubled weights from the suffix.
private def convert (x : List Bool) : List Bool :=
  let p := field true false x
  let r := field false true x
  let first := delimit (encodeNat 1) ++ delimit p
  let second := [false] ++ delimit (scan step lastBit true p)
  let jobs := delimit first ++ (delimit second ++ rows r)
  let deadline := [true] ++ p
  delimit (header ++ (delimit jobs ++ deadline)) ++ (delimit p ++ ([false] ++ zeros r))

private theorem convert_encode (as : List ℕ) (b : ℕ) :
    convert (encodeSS as b) = bitEncode (shop as b) := by
  have hd : encodeNat (2 * b + 1) = true :: encodeNat b := by
    rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * b + 1 ≠ 0)]
    simp [show (2 * b + 1) / 2 = b by omega]
  simp only [convert, encodeSS, field_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
    List.nil_append, inc, rows_encode, zeros_encode, List.singleton_append, ← hd]
  change delimit (header ++ (delimit
    (delimit (delimit (encodeNat 1) ++ delimit (encodeNat b)) ++
      (delimit (false :: delimit (encodeNat (b + 1))) ++ bitEncode (as.map fun a => [a, 0]))) ++
        encodeNat (2 * b + 1))) ++ _ = _
  unfold header
  rw [List.append_assoc]
  have h₁ : bitEncode ([1, b] : List ℕ) = delimit (encodeNat 1) ++ delimit (encodeNat b) := by
    change delimit (encodeNat 1) ++ (delimit (encodeNat b) ++ []) = _
    rw [List.append_nil]
  have h₂ : bitEncode ([0, b + 1] : List ℕ) = false :: delimit (encodeNat (b + 1)) := by
    change false :: (delimit (encodeNat (b + 1)) ++ []) = _
    rw [List.append_nil]
  rw [← h₁, ← h₂]
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (c : β) :
      bitEncode (a, c) = delimit (bitEncode a) ++ bitEncode c := rfl
  have cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
      bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
  simp only [shop, pair, cons, BinaryNatEncoding.bitEncode_nat]
  rfl

private theorem polyConst (c : List Bool) : ComplexityTheory.IsPolyTime fun _ : List Bool => c := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) () =
      fun _ => c := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

private theorem polyConvert : ComplexityTheory.IsPolyTime convert := by
  have p := polyField true false
  have r := polyField false true
  have first := polyAppend (polyConst (delimit (encodeNat 1))) (p.comp polyDelimit)
  have second := polyAppend (polyConst [false])
    ((p.comp (polyScan step lastBit true)).comp polyDelimit)
  have jobs := polyAppend (first.comp polyDelimit)
    (polyAppend (second.comp polyDelimit) (r.comp (polyBlocks [] (fun bit =>
      [true, true, true, bit]) (fun _ => [true, false, true, false, false]))))
  exact polyAppend ((polyAppend (polyConst header)
    (polyAppend (jobs.comp polyDelimit) (polyAppend (polyConst [true]) p))).comp polyDelimit)
    (polyAppend (p.comp polyDelimit) (polyAppend (polyConst [false])
      (r.comp (polyBlocks [] (fun _ => []) (fun _ => [false])))))

private theorem correct (as : List ℕ) :
    Partition.partitionDec (bitEncode as) =
      multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec
        (convert (Partition.reduceToSubsetSum (bitEncode as))) := by
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp only [Partition.reduceToSubsetSum, bitDecode_bitEncode, convert_encode,
    multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, decide_eq_true_eq,
    formed, true_and, feasible]

-- Even a malformed SUBSET-SUM input is mapped to a canonical PARTITION instance.
private theorem reduction :
    Cslib.Complexity.PolyManyOneRed subsetSumDec
      multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec := by
  refine ⟨convert ∘ Partition.reduceToSubsetSum ∘ Partition.reduceFromSubsetSum,
    Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
      (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyConvert), ?_⟩
  intro x
  rw [Partition.reduceFromSubsetSum_correct]
  simp only [Function.comp_apply, Partition.reduceFromSubsetSum]
  split <;> exact correct _

end Helpers

/-- **SAT reduces to `OMPT2|r_i|C_max`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust, *Complexity results for scheduling
problems*; Lawler, Lenstra, and Rinnooy Kan (1981, 1982); Brucker (2007), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec
    := by
  exact Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.Karp.subsetSumDec_npHard reduction Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan
