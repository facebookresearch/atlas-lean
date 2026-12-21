/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespanDefs
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Batteries.Data.List.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to two-machine single-server equal-processing-time makespan

This module proves `satDec_polyManyOneRed_twoMachineSingleServerEqualProcessingMakespan`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan

section Helpers

open BitstringEncoding ComplexityTheory Computability
open TwoMachineSingleServerUnitWeightedTardiness (IsSingleServerSchedule)
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIte)

-- Two setups of size B keep the server separated between the two machines.
-- The zero setups allow both machines to have the same number of jobs.
private def setupTimes (B : ℕ) (as : List ℕ) : List ℕ :=
  B :: B :: (as.map (2 * ·) ++ List.replicate (as.length + 2) 0)

private def instanceOf (B : ℕ) (as : List ℕ) :
    TwoMachineSingleServerEqualProcessingMakespanInstance :=
  (2 * B, setupTimes B as, (2 * as.length + 5) * B + as.sum)

private theorem sum_double (as : List ℕ) : (as.map (2 * ·)).sum = 2 * as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih, Nat.mul_add]

private theorem sum_setup (B : ℕ) (as : List ℕ) :
    (setupTimes B as).sum = 2 * B + 2 * as.sum := by
  simp [setupTimes, sum_double]
  omega

private theorem length_setup (B : ℕ) (as : List ℕ) :
    (setupTimes B as).length = 2 * (as.length + 2) := by
  simp [setupTimes]
  omega

private theorem load_le {n K p : ℕ} {s t : Fin n → ℕ} {μ : Fin n → Fin 2}
    (h : IsSingleServerSchedule 2 s (fun _ => p) μ t)
    (ht : ∀ j, t j + s j + p ≤ K) (m : Fin 2) :
    ∑ j ∈ Finset.univ.filter (fun j => μ j = m), (s j + p) ≤ K := by
  let J := Finset.univ.filter (fun j => μ j = m)
  let block (j : Fin n) := Finset.Ico (t j) (t j + s j + p)
  have hd : (J : Set (Fin n)).PairwiseDisjoint block := by
    intro j hj k hk hne
    exact h.2 j k hne ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  have hs : J.biUnion block ⊆ Finset.Ico 0 K := by
    intro a ha
    obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp haj).2.trans_le (ht j)⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at hc
  have hlen (j : Fin n) : (block j).card = s j + p := by
    simp only [block, Nat.card_Ico]
    omega
  simpa only [hlen, Nat.card_Ico, Nat.sub_zero] using hc

private theorem partition_of_schedule (B : ℕ) (as : List ℕ) (hB : as.sum < B)
    (h : TwoMachineSingleServerEqualProcessingMakespanFeasible (instanceOf B as)) :
    Partition.PartitionFeasible as := by
  classical
  let jobs := setupTimes B as
  change ∃ μ : Fin jobs.length → Fin 2, ∃ t : Fin jobs.length → ℕ,
    IsSingleServerSchedule 2 jobs.get (fun _ => 2 * B) μ t ∧
      ∀ j, t j + jobs.get j + 2 * B ≤ (2 * as.length + 5) * B + as.sum at h
  obtain ⟨μ, t, hs, ht⟩ := h
  let J (m : Fin 2) : Finset (Fin jobs.length) := Finset.univ.filter (fun j => μ j = m)
  have hw (m : Fin 2) :
      ∑ j ∈ J m, (jobs.get j + 2 * B) ≤ (2 * as.length + 5) * B + as.sum :=
    load_le hs ht m
  -- The deadline caps the number of jobs on either machine at half the total.
  have hc (m : Fin 2) : (J m).card ≤ as.length + 2 := by
    have hl := hw m
    rw [Finset.sum_add_distrib] at hl
    simp only [Finset.sum_const, smul_eq_mul] at hl
    by_contra! hn
    have hm := Nat.mul_le_mul_right (2 * B) (show as.length + 3 ≤ (J m).card by omega)
    nlinarith only [hl, hm, hB, Nat.zero_le (∑ j ∈ J m, jobs.get j)]
  have fiber (f : Fin jobs.length → ℕ) :
      (∑ j ∈ J 0, f j) + (∑ j ∈ J 1, f j) = ∑ j, f j := by
    have hsum := Finset.sum_fiberwise Finset.univ μ f
    simpa only [J, Fin.sum_univ_two] using hsum
  have hcards := fiber (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
    jobs, length_setup] at hcards
  have card_eq (m : Fin 2) : (J m).card = as.length + 2 := by
    have hm : m = 0 ∨ m = 1 := by
      have hv := m.isLt
      rcases (show m.val = 0 ∨ m.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have h₀ := hc 0
    have h₁ := hc 1
    rcases hm with rfl | rfl <;> omega
  have hweights (m : Fin 2) : ∑ j ∈ J m, jobs.get j ≤ B + as.sum := by
    have hl := hw m
    rw [Finset.sum_add_distrib] at hl
    simp only [Finset.sum_const, smul_eq_mul, card_eq] at hl
    nlinarith only [hl]
  have htotal : (∑ j, jobs.get j) = jobs.sum := by
    rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
    rw [List.map_get_finRange]
  have he := fiber jobs.get
  rw [htotal, show jobs.sum = _ from sum_setup B as] at he
  -- The two setup loads add to twice the maximum that either machine can carry.
  have hzero : (∑ j ∈ J 0, jobs.get j) = B + as.sum := by
    have h₀ := hweights 0
    have h₁ := hweights 1
    omega
  let selected := ((List.finRange jobs.length).filter fun j => μ j == 0).map jobs.get
  have hsub : selected.Sublist jobs := by
    rw [← List.map_get_finRange jobs]
    exact List.filter_sublist.map _
  have hsum : selected.sum = B + as.sum := by
    change (((List.finRange jobs.length).filter fun j => μ j == 0).map jobs.get).sum = _
    rw [← hzero, ← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
    congr 1
    ext j
    simp [J]
  obtain ⟨large, small, hselected, hlarge, hsmall⟩ :=
    List.sublist_append_iff.mp (show selected.Sublist
      ([B, B] ++ (as.map (2 * ·) ++ List.replicate (as.length + 2) 0)) from hsub)
  rw [hselected] at hsum
  obtain ⟨weights, padding, rfl, hwsub, hpsub⟩ := List.sublist_append_iff.mp hsmall
  obtain ⟨chosen, hchosen, rfl⟩ := List.sublist_map_iff.mp hwsub
  obtain ⟨k, _, rfl⟩ := List.sublist_replicate_iff.mp hpsub
  obtain ⟨i, hi, rfl⟩ := List.sublist_replicate_iff.mp
    (show large.Sublist (List.replicate 2 B) from hlarge)
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, sum_double, mul_zero,
    add_zero] at hsum
  have hbound := hchosen.sum_le_sum (fun _ _ => Nat.zero_le _)
  have hi' : i = 1 := by
    have hiCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hiCases with rfl | rfl | rfl <;> simp only [zero_mul, one_mul, Nat.two_mul] at hsum <;>
      omega
  subst i
  exact ⟨chosen, hchosen, by omega⟩

private def startAt (p : ℕ) (xs : List ℕ) (j : ℕ) : ℕ :=
  j * p + (xs.take j).sum

private theorem start_mono (p : ℕ) (xs : List ℕ) : Monotone (startAt p xs) :=
  fun _ _ h => Nat.add_le_add (Nat.mul_le_mul_right p h) (List.monotone_sum_take xs h)

private theorem start_next (p : ℕ) (xs : List ℕ) (j : Fin xs.length) :
    startAt p xs j + xs.get j + p = startAt p xs (j + 1 : ℕ) := by
  simp only [startAt, Nat.add_mul, one_mul, List.sum_take_succ xs j j.isLt, List.get_eq_getElem]
  omega

private theorem disjoint_of_before {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  exact (not_lt_of_ge ((Finset.mem_Ico.mp hk').1.trans' h)) (Finset.mem_Ico.mp hk).2

-- In each round the left setup finishes before the right setup begins.
private theorem left_setup_first (B : ℕ) (xs ys : List ℕ)
    (hlen : xs.length = ys.length) (hsum : xs.sum = ys.sum) (hB : xs.sum ≤ B)
    {j : ℕ} (hj : j < xs.length + 2) :
    ((0 :: xs ++ [B]).take (j + 1)).sum ≤ ((B :: ys ++ [0]).take j).sum := by
  cases j with
  | zero => simp
  | succ j =>
    change ((0 :: (xs ++ [B])).take (j + 1 + 1)).sum ≤
      ((B :: (ys ++ [0])).take (j + 1)).sum
    rw [List.take_succ_cons, List.take_succ_cons, List.sum_cons, List.sum_cons, zero_add]
    by_cases h : j < xs.length
    · rw [List.take_append_of_le_length (by omega : j + 1 ≤ xs.length)]
      have hh := (List.take_sublist (j + 1) xs).sum_le_sum (fun _ _ => Nat.zero_le _)
      omega
    · have he : j = xs.length := by omega
      subst j
      have ha : xs.length + 1 = (xs ++ [B]).length := by simp
      rw [ha, List.take_length, hlen, List.take_append_of_le_length le_rfl, List.take_length]
      simp [hsum, Nat.add_comm]

private theorem schedule_two_lanes (B : ℕ) (xs ys : List ℕ)
    (hlen : xs.length = ys.length) (hsum : xs.sum = ys.sum) (hB : xs.sum ≤ B) :
    TwoMachineSingleServerEqualProcessingMakespanFeasible
      (2 * B, (0 :: xs ++ [B]) ++ (B :: ys ++ [0]),
        (2 * xs.length + 5) * B + xs.sum) := by
  let a := 0 :: xs ++ [B]
  let b := B :: ys ++ [0]
  let p := 2 * B
  have ha : a.length = xs.length + 2 := by simp [a]
  have hb : b.length = xs.length + 2 := by simp [b, ← hlen]
  have sa : a.sum = B + xs.sum := by simp [a, Nat.add_comm]
  have sb : b.sum = B + xs.sum := by simp [b, hsum]
  let e : Fin a.length ⊕ Fin b.length ≃ Fin (a ++ b).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  let lane : Fin a.length ⊕ Fin b.length → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  let start : Fin a.length ⊕ Fin b.length → ℕ :=
    Sum.elim (fun i => startAt p a i) (fun i => startAt p b i)
  have ea (i : Fin a.length) : (a ++ b).get (e (.inl i)) = a.get i := by
    change (a ++ b)[(i : ℕ)] = a[i]
    exact List.getElem_append_left i.isLt
  have eb (i : Fin b.length) : (a ++ b).get (e (.inr i)) = b.get i := by
    change (a ++ b)[a.length + (i : ℕ)] = b[i]
    simp [List.getElem_append_right]
  have same (l : List ℕ) (i j : Fin l.length) (hne : i ≠ j) :
      Disjoint (Finset.Ico (startAt p l i) (startAt p l i + l.get i + p))
        (Finset.Ico (startAt p l j) (startAt p l j + l.get j + p)) := by
    have sep (i j : Fin l.length) (h : i < j) :
        startAt p l i + l.get i + p ≤ startAt p l j := by
      rw [start_next]
      exact start_mono _ _ (by exact h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_of_before (sep i j h)
    · exact (disjoint_of_before (sep j i h)).symm
  have weaken {s x t y : ℕ}
      (h : Disjoint (Finset.Ico s (s + x + p)) (Finset.Ico t (t + y + p))) :
      Disjoint (Finset.Ico s (s + x)) (Finset.Ico t (t + y)) := by
    apply h.mono
    · exact Finset.Ico_subset_Ico_right (Nat.le_add_right ..)
    · exact Finset.Ico_subset_Ico_right (Nat.le_add_right ..)
  -- The right setup in each round also finishes before the next left setup.
  have cross (i : Fin a.length) (j : Fin b.length) :
      Disjoint (Finset.Ico (startAt p a i) (startAt p a i + a.get i))
        (Finset.Ico (startAt p b j) (startAt p b j + b.get j)) := by
    by_cases h : (i : ℕ) ≤ j
    · apply disjoint_of_before
      have hh := left_setup_first B xs ys hlen hsum hB (j := i) (ha ▸ i.isLt)
      change (a.take ((i : ℕ) + 1)).sum ≤ (b.take i).sum at hh
      rw [List.sum_take_succ a i i.isLt] at hh
      change _ + a.get i ≤ _ at hh
      exact le_trans (by simp only [startAt]; omega) (start_mono _ _ h)
    · apply Disjoint.symm
      apply disjoint_of_before
      have hh := (List.take_sublist ((j : ℕ) + 1) b).sum_le_sum (fun _ _ => Nat.zero_le _)
      rw [List.sum_take_succ b j j.isLt, sb] at hh
      have hh' : startAt p b j + b.get j ≤ startAt p a ((j : ℕ) + 1) := by
        simp only [startAt, Nat.add_mul, one_mul, List.get_eq_getElem]
        dsimp [p]
        omega
      exact hh'.trans (start_mono _ _ (by omega))
  have finish (l : List ℕ) (hl : l.length = xs.length + 2) (hs : l.sum = B + xs.sum)
      (i : Fin l.length) : startAt p l i + l.get i + p ≤ (2 * xs.length + 5) * B + xs.sum := by
    rw [start_next]
    refine (start_mono p l (show (i : ℕ) + 1 ≤ l.length by exact i.isLt)).trans ?_
    rw [startAt, List.take_length, hl, hs]
    dsimp [p]
    nlinarith
  refine ⟨lane ∘ e.symm, start ∘ e.symm, ⟨?_, ?_⟩, ?_⟩
  · intro i j hne
    change Disjoint
      (Finset.Ico (start (e.symm i)) (start (e.symm i) + (a ++ b).get i))
      (Finset.Ico (start (e.symm j)) (start (e.symm j) + (a ++ b).get j))
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have hij : i ≠ j := fun h => hne (congrArg e h)
    cases i <;> cases j <;> simp only [Equiv.symm_apply_apply,
      start, Sum.elim_inl, Sum.elim_inr, ea, eb] at *
    · exact weaken (same a _ _ (by simpa using hij))
    · exact cross _ _
    · exact (cross _ _).symm
    · exact weaken (same b _ _ (by simpa using hij))
  · intro i j hne hm
    change Disjoint
      (Finset.Ico (start (e.symm i)) (start (e.symm i) + (a ++ b).get i + p))
      (Finset.Ico (start (e.symm j)) (start (e.symm j) + (a ++ b).get j + p))
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have hij : i ≠ j := fun h => hne (congrArg e h)
    cases i <;> cases j <;> simp only [Function.comp_apply, Equiv.symm_apply_apply,
      lane, start, Sum.elim_inl, Sum.elim_inr, ea, eb] at *
    · exact same a _ _ (by simpa using hij)
    · contradiction
    · contradiction
    · exact same b _ _ (by simpa using hij)
  · intro i
    change start (e.symm i) + (a ++ b).get i + p ≤ _
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i <;> simp only [Equiv.symm_apply_apply, start, Sum.elim_inl,
      Sum.elim_inr, ea, eb]
    · exact finish a ha sa _
    · exact finish b hb sb _

private theorem schedule_perm {p K : ℕ} {xs ys : List ℕ} (h : xs.Perm ys) :
    TwoMachineSingleServerEqualProcessingMakespanFeasible (p, ys, K) →
    TwoMachineSingleServerEqualProcessingMakespanFeasible (p, xs, K) := by
  rintro ⟨μ, t, hs, ht⟩
  classical
  have he (i : Fin xs.length) : ys.get (h.idxBij i) = xs.get i :=
    h.getElem_idxBij_eq_getElem i
  refine ⟨μ ∘ h.idxBij, t ∘ h.idxBij, ⟨?_, ?_⟩, ?_⟩
  · intro i j hn
    simpa only [Function.comp_apply, he] using hs.1 _ _ (h.idxBij_injective.ne hn)
  · intro i j hn hm
    simpa only [Function.comp_apply, he] using hs.2 _ _ (h.idxBij_injective.ne hn) hm
  · intro i
    simpa only [Function.comp_apply, he] using ht (h.idxBij i)

private theorem sublist_split {xs ys : List ℕ} (h : xs.Sublist ys) :
    ∃ zs, ys.Perm (xs ++ zs) := by
  induction h with
  | slnil => exact ⟨[], .nil⟩
  | cons z _ ih =>
    obtain ⟨zs, hz⟩ := ih
    exact ⟨z :: zs, (hz.cons z).trans (List.perm_middle.symm)⟩
  | cons_cons z _ ih =>
    obtain ⟨zs, hz⟩ := ih
    exact ⟨zs, hz.cons z⟩

private theorem schedule_of_partition (B : ℕ) (as : List ℕ) (hB : as.sum < B)
    (h : Partition.PartitionFeasible as) :
    TwoMachineSingleServerEqualProcessingMakespanFeasible (instanceOf B as) := by
  obtain ⟨chosen, hc, hsum⟩ := h
  obtain ⟨other, ho⟩ := sublist_split hc
  have hl := ho.length_eq
  have hs := ho.sum_eq
  simp only [List.length_append] at hl
  simp only [List.sum_append] at hs
  let xs := chosen.map (2 * ·) ++ List.replicate other.length 0
  let ys := other.map (2 * ·) ++ List.replicate chosen.length 0
  have hxl : xs.length = as.length := by simpa [xs] using hl.symm
  have hyl : ys.length = as.length := by simpa [ys, Nat.add_comm] using hl.symm
  have hxs : xs.sum = as.sum := by
    simp [xs, sum_double]
    omega
  have hys : ys.sum = as.sum := by
    simp [ys, sum_double]
    omega
  have hp : (setupTimes B as).Perm ((0 :: xs ++ [B]) ++ (B :: ys ++ [0])) := by
    have hm := ho.map (2 * ·)
    simp only [List.map_append] at hm
    have hz : List.replicate (as.length + 2) (0 : ℕ) =
        0 :: (List.replicate other.length 0 ++ List.replicate chosen.length 0) ++ [0] := by
      rw [← List.replicate_add, ← List.replicate_one (a := (0 : ℕ)), ← List.replicate_succ,
        ← List.replicate_add]
      congr 1
      omega
    rw [setupTimes, hz]
    refine (((hm.append_right _).cons B).cons B).trans ?_
    simp only [xs, ys, List.cons_append, List.append_assoc]
    apply List.perm_iff_count.mpr
    intro w
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  apply schedule_perm hp
  simpa only [hxl, hxs] using
    schedule_two_lanes B xs ys (hxl.trans hyl.symm) (hxs.trans hys.symm) (hxs ▸ hB.le)

private abbrev Bits := List Bool

private def binaryValue : Bits → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binaryValue bs

private theorem binaryValue_encode (n : ℕ) : binaryValue (encodeNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    nth_rw 1 [TM2Recursive.encodeNat_eq_cons hn]
    rw [binaryValue, ih (n / 2) (by omega)]
    have hd := Nat.mod_add_div n 2
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · simp only [hm, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [hm, decide_true, ↓reduceIte]
      omega

private theorem binaryValue_lt (bs : Bits) : binaryValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [binaryValue, List.length_cons, pow_succ, Bool.false_eq_true,
      ↓reduceIte] <;> omega

private theorem encode_prefix (bs : Bits) (n : ℕ) (hn : 0 < n) :
    encodeNat (binaryValue bs + 2 ^ bs.length * n) = bs ++ encodeNat n := by
  induction bs with
  | nil => simp [binaryValue]
  | cons b bs ih =>
    let m := binaryValue bs + 2 ^ bs.length * n
    have hm : 0 < m := by
      have hpow : 0 < (2 : ℕ) ^ bs.length := by positivity
      have := Nat.mul_pos hpow hn
      omega
    have he : binaryValue (b :: bs) + 2 ^ (b :: bs).length * n =
        (if b then 1 else 0) + 2 * m := by
      simp only [binaryValue, List.length_cons, pow_succ, m]
      ring
    rw [he]
    have hpos : (if b then 1 else 0) + 2 * m ≠ 0 := by omega
    nth_rw 1 [TM2Recursive.encodeNat_eq_cons hpos]
    have hd : ((if b then 1 else 0) + 2 * m) / 2 = m := by
      cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hb : decide (((if b then 1 else 0) + 2 * m) % 2 = 1) = b := by
      cases b <;> simp
    rw [hd, hb]
    exact congrArg (b :: ·) ih

private theorem binaryValue_zeros (bs : Bits) :
    binaryValue (bs.map fun _ => false) = 0 := by
  induction bs <;> simp_all [binaryValue]

private def sumPayload (x : Bits) : Bits :=
  field true false (Partition.reduceToSubsetSum x)

private theorem sumPayload_of_decode {x : Bits} {as : List ℕ}
    (h : bitDecode x = some as) : sumPayload x = encodeNat as.sum := by
  simp [sumPayload, Partition.reduceToSubsetSum, h, encodeSS, field_delimit]

private def weightsRaw (x : Bits) : Bits :=
  field false true (Partition.reduceToSubsetSum x)

private def zerosRaw : Bits → Bits :=
  scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ()

private theorem zerosRaw_eq (x : Bits) : zerosRaw x = x.map fun _ => false := by
  induction x <;> simp_all [zerosRaw, scan]

private def largePayload (x : Bits) : Bits :=
  zerosRaw (sumPayload x) ++ [false, false, true]

private def processingPayload (x : Bits) : Bits :=
  false :: largePayload x

-- The sum machine can count frames by summing one unit per job and two extra units.
private def countInput (x : Bits) : Bits :=
  (delimit [true] ++ delimit [true]) ++ marks (delimit [true]) x

-- With B four times the first power of two above the sum's bit positions,
-- the deadline has the sum in its low bits and 2 * (n + 2) + 1 starting at B.
private def deadlinePayload (x : Bits) : Bits :=
  sumPayload x ++ [false, false, true] ++ sumPayload (countInput x)

private def setupsRaw (x : Bits) : Bits :=
  delimit (largePayload x) ++ delimit (largePayload x) ++
    weightsRaw x ++ ([false, false] ++ marks [false] x)

private def reduce (x : Bits) : Bits :=
  if (undelimitBlocks x).isSome then
    delimit (processingPayload x) ++ delimit (setupsRaw x) ++ deadlinePayload x
  else []

private theorem poly_reduce : IsPolyTime reduce := by
  have hs : IsPolyTime sumPayload :=
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)
  have hw : IsPolyTime weightsRaw :=
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField false true)
  have hz : IsPolyTime zerosRaw := polyScan _ _ _
  have hB : IsPolyTime largePayload := polyAppend (hs.comp hz) (isPolyTime_const _)
  have hp : IsPolyTime processingPayload := polyAppend (isPolyTime_const [false]) hB
  have hn : IsPolyTime countInput := polyAppend (isPolyTime_const _) (polyBlocks _ _ _)
  have hK : IsPolyTime deadlinePayload :=
    polyAppend (polyAppend hs (isPolyTime_const _)) (hn.comp hs)
  have hS : IsPolyTime setupsRaw :=
    polyAppend (polyAppend (polyAppend (hB.comp polyDelimit) (hB.comp polyDelimit)) hw)
      (polyAppend (isPolyTime_const _) (polyBlocks _ _ _))
  exact polyIte polyUndelimitBlocksIsSome
    (polyAppend (polyAppend (hp.comp polyDelimit) (hS.comp polyDelimit)) hK) (isPolyTime_const [])

private theorem encode_list (as : List ℕ) :
    bitEncode as = (as.map fun a => delimit (encodeNat a)).flatten := by
  change ((as.map (bitEncode (α := ℕ))).map delimit).flatten = _
  simp [List.map_map, Function.comp_def]

private theorem count_and_padding (ps : List Bits) :
    countInput (ps.map delimit).flatten = bitEncode (List.replicate (ps.length + 2) (1 : ℕ)) ∧
    [false, false] ++ marks [false] (ps.map delimit).flatten =
      bitEncode (List.replicate (ps.length + 2) (0 : ℕ)) := by
  rw [countInput, marks_frames, marks_frames]
  simp only [encode_list, List.map_replicate]
  constructor <;> rfl

private theorem reduce_of_decode {x : Bits} {as : List ℕ} (hd : bitDecode x = some as) :
    ∃ B, as.sum < B ∧ reduce x = bitEncode (instanceOf B as) := by
  have hparse := hd
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hparse
  obtain ⟨ps, hp, he⟩ := Option.map_eq_some_iff.mp hparse
  have hx : x = (ps.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hp
  have hlen : ps.length = as.length := by rw [← he, List.length_map]
  have ⟨hcount, hpad⟩ := count_and_padding ps
  rw [← hx, hlen] at hcount hpad
  have hn : sumPayload (countInput x) = encodeNat (as.length + 2) := by
    rw [sumPayload_of_decode (hcount ▸ bitDecode_bitEncode _)]
    simp
  let low := encodeNat as.sum
  let B := 2 ^ (low.length + 2)
  have hb : as.sum < B := by
    have ht := binaryValue_lt low
    rw [show binaryValue low = as.sum from binaryValue_encode _] at ht
    simp only [B, pow_add]
    omega
  have hl : largePayload x = encodeNat B := by
    rw [largePayload, sumPayload_of_decode hd, zerosRaw_eq]
    let zs := (low ++ [false, false]).map fun _ => false
    have h := encode_prefix zs 1 (by decide)
    have hv : binaryValue zs = 0 := binaryValue_zeros _
    have hz : zs.length = low.length + 2 := by simp [zs]
    rw [hv, hz, zero_add, mul_one, show encodeNat 1 = [true] by decide] at h
    change low.map (fun _ => false) ++ [false, false, true] = encodeNat B
    rw [h]
    simp [zs, List.map_append, List.append_assoc]
  have hproc : processingPayload x = encodeNat (2 * B) := by
    rw [processingPayload, hl]
    have he := encode_prefix [false] B (by omega)
    simpa only [binaryValue, List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte,
      Nat.mul_zero, Nat.zero_add, Nat.reduceAdd, pow_one, List.singleton_append] using he.symm
  have hdead : deadlinePayload x = encodeNat ((2 * as.length + 5) * B + as.sum) := by
    rw [deadlinePayload, sumPayload_of_decode hd, hn, List.append_assoc]
    have hhigh : encodeNat (4 * (2 * as.length + 5)) =
        [false, false, true] ++ encodeNat (as.length + 2) := by
      have he := encode_prefix [false, false, true] (as.length + 2) (by omega)
      change encodeNat (4 + 8 * (as.length + 2)) = _ at he
      rw [show 4 + 8 * (as.length + 2) = 4 * (2 * as.length + 5) by omega] at he
      exact he
    have henc := encode_prefix low (4 * (2 * as.length + 5)) (by omega)
    rw [show binaryValue low = as.sum from binaryValue_encode _, hhigh] at henc
    change low ++ _ = _
    rw [← henc]
    congr 1
    simp only [B, pow_add]
    ring
  have hw : weightsRaw x = bitEncode (as.map (2 * ·)) := by
    simp only [weightsRaw, Partition.reduceToSubsetSum, hd, encodeSS, field_delimit,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, encode_list, Nat.mul_comm]
    generalize as.map (fun a => a * 2) = weights
    induction weights with
    | nil => rfl
    | cons a weights ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
  have hsetup : setupsRaw x = bitEncode (setupTimes B as) := by
    rw [setupsRaw, hl, hw, hpad]
    simp [setupTimes, encode_list, List.map_append, List.flatten_append, List.append_assoc]
  refine ⟨B, hb, ?_⟩
  rw [reduce, hp]
  simp only [Option.isSome_some, ↓reduceIte, hproc, hdead, hsetup]
  exact List.append_assoc _ _ _

private theorem reduce_correct (x : Bits) :
    Partition.partitionDec x = twoMachineSingleServerEqualProcessingMakespanDec (reduce x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    have hp : undelimitBlocks x = none := by
      rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat, Option.map_eq_none_iff] at hd
      exact hd
    simp [Partition.partitionDec, hd, reduce, hp, twoMachineSingleServerEqualProcessingMakespanDec,
      show bitDecode (α := TwoMachineSingleServerEqualProcessingMakespanInstance) [] = none by rfl]
  | some as =>
    obtain ⟨B, hB, hr⟩ := reduce_of_decode hd
    rw [hr, Bool.eq_iff_iff]
    have hp : WellFormed (instanceOf B as) := by
      unfold WellFormed instanceOf
      omega
    simp only [Partition.partitionDec, hd, twoMachineSingleServerEqualProcessingMakespanDec,
      bitDecode_bitEncode, decide_eq_true_eq, hp, true_and]
    exact ⟨schedule_of_partition B as hB, partition_of_schedule B as hB⟩

private theorem partitionHardness : NPHard twoMachineSingleServerEqualProcessingMakespanDec :=
  NPHard.of_polyManyOneRed Partition.partition_npComplete.2 ⟨reduce, poly_reduce, reduce_correct⟩

end Helpers

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, makespan
(`P2;S1|p_i=p|C_max`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Brucker, Dhaenens-Flipo, Knust, Kravchenko and Werner
(2002). -/
public theorem satDec_polyManyOneRed_twoMachineSingleServerEqualProcessingMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineSingleServerEqualProcessingMakespanDec
    := by
  exact partitionHardness _ cook_levin_SAT_np_complete.1

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan
