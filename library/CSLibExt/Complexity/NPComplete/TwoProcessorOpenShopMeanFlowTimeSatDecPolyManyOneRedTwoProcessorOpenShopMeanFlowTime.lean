/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeDefs

import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Data.List.SublistSum
import CSLibExt.Logics.Propositional.CookReckhowProperties
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to two-processor open-shop mean flow time

`satDec_polyManyOneRed_twoProcessorOpenShopMeanFlowTime` reduces SAT via SUBSET SUM and
PARTITION. An anchor job splits the second processor's time into two windows of equal length.
The bound on total completion time forces the item tasks to fill both windows before the final
task starts. Conversely, an equal partition gives a schedule that meets the bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime

open OpenShopScheduling (OpenShopSchedulingInstance)
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open BitstringEncoding ComplexityTheory
open scoped BigOperators

private theorem interval_capacity {ι : Type*} (S : Finset ι)
    (s l : ι → ℕ) (a b : ℕ) (ha : ∀ j ∈ S, a ≤ s j)
    (hb : ∀ j ∈ S, s j + l j ≤ b)
    (hd : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → s j < s k → s j + l j ≤ s k)
    (hi : Function.Injective s) :
    ∑ j ∈ S, l j ≤ b - a := by
  classical
  let I := fun j => Finset.Ico (s j) (s j + l j)
  have hsub : S.biUnion I ⊆ Finset.Ico a b := by
    intro t ht
    obtain ⟨j, hj, ht⟩ := Finset.mem_biUnion.mp ht
    rw [Finset.mem_Ico] at ht ⊢
    exact ⟨(ha j hj).trans ht.1, ht.2.trans_le (hb j hj)⟩
  have hdisj : (S : Set ι).PairwiseDisjoint I := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro t ht hu
    have ht := Finset.mem_Ico.mp ht
    have hu := Finset.mem_Ico.mp hu
    rcases lt_or_gt_of_ne (fun e => hjk (hi e)) with h | h
    · exact (ht.2.trans_le (hd j hj k hk hjk h)).not_ge hu.1
    · exact (hu.2.trans_le (hd k hk j hj hjk.symm h)).not_ge ht.1
  simpa [I, Finset.card_biUnion hdisj] using Finset.card_le_card hsub

private theorem constant_length_lower_bound {n : ℕ} (s : Fin n → ℕ) (q a : ℕ)
    (hi : Function.Injective s) (ha : ∀ j, a ≤ s j)
    (hd : ∀ j k, s j < s k → s j + q ≤ s k) :
    (∑ j : Fin n, (a + q * (j.val + 1))) ≤ ∑ j, (s j + q) := by
  let S := Finset.univ.image s
  have hcard : S.card = n := by simp [S, Finset.card_image_of_injective _ hi]
  let e := S.orderIsoOfFin hcard
  let f : Fin n ≃ S := Equiv.ofBijective (fun j => ⟨s j, Finset.mem_image_of_mem s (by simp)⟩)
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨j, rfl⟩⟩
  let r : Fin n ≃ Fin n := e.toEquiv.trans f.symm
  have hv (i : Fin n) : s (r i) = (e i).val := congrArg Subtype.val (f.apply_symm_apply (e i))
  have hl (k : ℕ) (hk : k < n) : a + q * k ≤ s (r ⟨k, hk⟩) := by
    induction k with
    | zero => simpa using ha (r ⟨0, hk⟩)
    | succ k ih =>
      have hk' : k < n := by omega
      have hh := hd (r ⟨k, hk'⟩) (r ⟨k + 1, hk⟩) (by
        rw [hv, hv]
        exact e.strictMono (Nat.lt_succ_self k))
      simpa only [Nat.mul_succ, Nat.add_assoc] using
        (Nat.add_le_add_right (ih hk') q).trans hh
  calc
    _ ≤ ∑ i, (s (r i) + q) := Finset.sum_le_sum fun i _ => by
      simpa only [Nat.mul_succ, Nat.add_assoc] using Nat.add_le_add_right (hl i.val i.isLt) q
    _ = _ := r.sum_comp (fun j => s j + q)

private theorem sum_item_bound (n a q : ℕ) :
    (∑ j : Fin n, (a + (2 * q) * (j.val + 1))) = n * a + q * (n * (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [ih]
    ring

private def unit (n B : ℕ) : ℕ := (n + 2) * (B + 1)

private def shortCost (n B : ℕ) : ℕ :=
  B + 1 + (2 * B + 1) + (n * B + unit n B * (n * (n + 1)))

private def long (n B : ℕ) : ℕ := shortCost n B + 1
private def budget (n B : ℕ) : ℕ := long n B + shortCost n B

private def jobLength {n : ℕ} (w : Fin n → ℕ) (B : ℕ) (p : Fin 2) :
    Fin (n + 2) → ℕ :=
  Fin.cases (if p = 0 then B else 1)
    (Fin.cases (if p = 0 then 0 else long n B)
      (fun j => if p = 0 then 2 * unit n B else w j))

private theorem one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private abbrev anchor {n : ℕ} : Fin (n + 2) := 0
private def finalJob {n : ℕ} : Fin (n + 2) := (0 : Fin (n + 1)).succ
private abbrev item {n : ℕ} (j : Fin n) : Fin (n + 2) := j.succ.succ

@[simp] private theorem length_anchor {n : ℕ} (w : Fin n → ℕ) (B : ℕ) (p : Fin 2) :
    jobLength w B p anchor = if p = 0 then B else 1 := rfl

@[simp] private theorem length_final {n : ℕ} (w : Fin n → ℕ) (B : ℕ) (p : Fin 2) :
    jobLength w B p finalJob = if p = 0 then 0 else long n B := rfl

@[simp] private theorem length_item {n : ℕ} (w : Fin n → ℕ) (B : ℕ) (p : Fin 2) (j : Fin n) :
    jobLength w B p (item j) = if p = 0 then 2 * unit n B else w j := rfl

private def finish {n : ℕ} (w : Fin n → ℕ) (B : ℕ)
    (s : Fin 2 → Fin (n + 2) → ℕ) (p : Fin 2) (j : Fin (n + 2)) : ℕ :=
  s p j + jobLength w B p j

private def completion {n : ℕ} (w : Fin n → ℕ) (B : ℕ)
    (s : Fin 2 → Fin (n + 2) → ℕ) (j : Fin (n + 2)) : ℕ :=
  max (finish w B s 0 j) (finish w B s 1 j)

private theorem sum_jobs {n : ℕ} (f : Fin (n + 2) → ℕ) :
    ∑ j, f j = f anchor + f finalJob + ∑ j : Fin n, f (item j) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (Nat.add_assoc _ _ _).symm

private theorem interval_order {a b l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (hd : Disjoint (Set.Ico a (a + l)) (Set.Ico b (b + m))) :
    a + l ≤ b ∨ b + m ≤ a := by
  by_contra! h
  have h1 : max a b ∈ Set.Ico a (a + l) := ⟨le_max_left .., max_lt (by omega) h.1⟩
  have h2 : max a b ∈ Set.Ico b (b + m) := ⟨le_max_right .., max_lt h.2 (by omega)⟩
  exact Set.disjoint_left.mp hd h1 h2

-- The final task must follow every other task on processor 1. Charging its start
-- time and the earliest possible completions on processor 0 leaves no idle time
-- in the two windows on processor 1.
private theorem extract_partition {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    (w : Fin n → ℕ) (hweight : ∑ j, w j = 2 * B)
    (s : Fin 2 → Fin (n + 2) → ℕ) (hi : ∀ p, Function.Injective (s p))
    (hm : ∀ p j k, s p j < s p k → finish w B s p j ≤ s p k)
    (ha : Disjoint (Set.Ico (s 0 anchor) (finish w B s 0 anchor))
      (Set.Ico (s 1 anchor) (finish w B s 1 anchor)))
    (hc : ∑ j, completion w B s j ≤ budget n B) :
    ∃ S : Finset (Fin n), ∑ j ∈ S, w j = B := by
  let C := completion w B s
  have h0 (j) : finish w B s 0 j ≤ C j := le_max_left ..
  have h1 (j) : finish w B s 1 j ≤ C j := le_max_right ..
  have hR : long n B ≤ C finalJob := by simpa [finish] using
    (Nat.le_add_left (long n B) (s 1 finalJob)).trans (h1 finalJob)
  have hlast (j : Fin (n + 2)) (hj : j ≠ finalJob) : s 1 j < s 1 finalJob := by
    by_contra! h
    have hh : s 1 finalJob < s 1 j :=
      lt_of_le_of_ne h (fun he => hj ((hi 1 he).symm))
    have hg := (hm 1 finalJob j hh).trans
      ((Nat.le_add_right _ _).trans (h1 j))
    have hs : C finalJob + C j ≤ ∑ k, C k := by
      have := Finset.sum_le_sum_of_subset (f := C) (s := {finalJob, j}) (t := Finset.univ)
        (Finset.subset_univ _)
      simpa only [Finset.sum_insert (Finset.notMem_singleton.mpr hj.symm),
        Finset.sum_singleton] using this
    simp only [finish, length_final, one_ne_zero, ite_false] at hg
    change ∑ j, C j ≤ budget n B at hc
    unfold budget at hc
    unfold long at hR hc hg
    omega
  have hload : 2 * B + 1 ≤ s 1 finalJob := by
    let S : Finset (Fin (n + 2)) := Finset.univ.erase finalJob
    have h := interval_capacity S (s 1) (jobLength w B 1) 0 (s 1 finalJob)
      (fun _ _ => Nat.zero_le _)
      (fun j hj => hm 1 j finalJob (hlast j (Finset.mem_erase.mp hj).1))
      (fun j _ k _ _ hjk => hm 1 j k hjk) (hi 1)
    have hs := Finset.sum_erase_add (s := Finset.univ) (f := jobLength w B 1)
      (a := finalJob) (Finset.mem_univ _)
    have htotal : ∑ j, jobLength w B 1 j = 1 + long n B + 2 * B := by
      rw [sum_jobs]
      change 1 + long n B + (∑ j, w j) = _
      rw [hweight]
    rw [htotal] at hs
    change (∑ j ∈ S, jobLength w B 1 j) + long n B = _ at hs
    rw [Nat.sub_zero] at h
    omega
  have hD : s 1 finalJob + long n B ≤ C finalJob := by simpa [finish] using h1 finalJob
  have hsep (j k : Fin n) (h : s 0 (item j) < s 0 (item k)) :
      s 0 (item j) + 2 * unit n B ≤ s 0 (item k) := by
    simpa [finish] using hm 0 (item j) (item k) h
  have hitems (a : ℕ) (h : ∀ j : Fin n, a ≤ s 0 (item j)) :
      n * a + unit n B * (n * (n + 1)) ≤ ∑ j : Fin n, C (item j) := by
    rw [← sum_item_bound]
    refine (constant_length_lower_bound (fun j : Fin n => s 0 (item j)) _ a ?_ h hsep).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · intro j k he
      exact Fin.succ_injective _ (Fin.succ_injective _ (hi 0 he))
    · simpa [finish] using h0 (item j)
  have hsum : C anchor + C finalJob + ∑ j : Fin n, C (item j) ≤ budget n B := by
    rw [← sum_jobs]
    exact hc
  have hfirst (j : Fin n) : s 0 anchor < s 0 (item j) := by
    by_contra! h
    have hh : s 0 (item j) < s 0 anchor := lt_of_le_of_ne h fun he => by
      have he' := hi 0 he
      exact Fin.succ_ne_zero _ he'
    have hA : s 0 (item j) + 2 * unit n B ≤ s 0 anchor := hm 0 (item j) anchor hh
    have hEnd : s 0 anchor + B ≤ C anchor := h0 anchor
    have hh' := hitems 0 (fun _ => Nat.zero_le _)
    unfold budget shortCost at hsum
    have hq : n * B + 1 < 2 * unit n B := by unfold unit; nlinarith
    omega
  have hstrong := hitems (s 0 anchor + B) fun j => by
    simpa [finish] using hm 0 anchor (item j) (hfirst j)
  have ho := interval_order hB (by decide : 0 < (1 : ℕ)) (by simpa [finish] using ha)
  have hmin : B + 1 ≤ C anchor := by
    have hl := h0 anchor
    have hr := h1 anchor
    change s 0 anchor + B ≤ C anchor at hl
    change s 1 anchor + 1 ≤ C anchor at hr
    omega
  have hz : s 0 anchor = 0 := by
    have hmul : n * (s 0 anchor + B) = n * s 0 anchor + n * B := Nat.mul_add ..
    unfold budget shortCost at hsum
    have : n * s 0 anchor = 0 := by omega
    exact (Nat.mul_eq_zero.mp this).resolve_left (Nat.ne_of_gt hn)
  have hA : s 1 anchor = B := by
    have hl := h1 anchor
    change s 1 anchor + 1 ≤ C anchor at hl
    rw [hz, Nat.zero_add] at hstrong
    unfold budget shortCost at hsum
    omega
  have hF : s 1 finalJob = 2 * B + 1 := by
    rw [hz, Nat.zero_add] at hstrong
    unfold budget shortCost at hsum
    omega
  let S : Finset (Fin n) := Finset.univ.filter fun j => s 1 (item j) < s 1 anchor
  have hi' : Function.Injective (fun j : Fin n => s 1 (item j)) := by
    intro j k h
    exact Fin.succ_injective _ (Fin.succ_injective _ (hi 1 h))
  have hm' (j k : Fin n) (h : s 1 (item j) < s 1 (item k)) :
      s 1 (item j) + w j ≤ s 1 (item k) := by
    simpa [finish] using hm 1 (item j) (item k) h
  have hleft := interval_capacity S (fun j => s 1 (item j)) w 0 B
    (fun _ _ => Nat.zero_le _) (fun j hj => by
      have hh := (Finset.mem_filter.mp hj).2
      simpa [finish, hA] using hm 1 (item j) anchor hh)
    (fun j _ k _ _ => hm' j k) hi'
  have hright := interval_capacity Sᶜ (fun j => s 1 (item j)) w (B + 1) (2 * B + 1)
    (fun j hj => by
      have hh : s 1 anchor < s 1 (item j) := by
        have hh' : ¬s 1 (item j) < s 1 anchor := by simpa [S] using hj
        exact lt_of_le_of_ne (Nat.le_of_not_gt hh') fun he =>
          Fin.succ_ne_zero _ (hi 1 he).symm
      simpa [finish, hA] using hm 1 anchor (item j) hh)
    (fun j _ => by
      have hh : item j ≠ finalJob := fun he => Fin.succ_ne_zero _ (Fin.succ_injective _ he)
      have he : s 1 (item j) + w j ≤ s 1 finalJob := hm 1 (item j) finalJob (hlast _ hh)
      rwa [hF] at he)
    (fun j _ k _ _ => hm' j k) hi'
  have hs := Finset.sum_add_sum_compl S w
  exact ⟨S, by omega⟩

private def prefixWork {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ k ∈ S.filter (· < j), w k

private theorem prefix_add_le {n : ℕ} (S U : Finset (Fin n)) (w : Fin n → ℕ) (j : Fin n)
    (hj : j ∈ S) (hU : ∀ k ∈ S, k ≤ j → k ∈ U) :
    prefixWork S w j + w j ≤ ∑ k ∈ U, w k := by
  have h : insert j (S.filter (· < j)) ⊆ U := by
    intro k hk
    rcases Finset.mem_insert.mp hk with he | hk
    · subst k
      exact hU j hj le_rfl
    · exact hU k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2.le
  have hs := Finset.sum_le_sum_of_subset (f := w) h
  rwa [Finset.sum_insert (by simp), Nat.add_comm] at hs

private theorem job_cases {n : ℕ} (j : Fin (n + 2)) :
    j = anchor ∨ j = finalJob ∨ ∃ k : Fin n, j = item k := by
  refine Fin.cases (Or.inl rfl) (fun k => ?_) j
  exact Fin.cases (Or.inr (Or.inl rfl)) (fun i => Or.inr (Or.inr ⟨i, rfl⟩)) k

private theorem disjoint_of_end_le {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (Set.Ico a b) (Set.Ico c d) :=
  Set.disjoint_left.mpr fun _ ht hu => (ht.2.trans_le h).not_ge hu.1

private def packStarts {n : ℕ} (w : Fin n → ℕ) (B : ℕ) (S : Finset (Fin n)) :
    Fin 2 → Fin (n + 2) → ℕ :=
  fun p => if p = 0 then
      Fin.cases 0 (Fin.cases (B + 2 * unit n B * n) (fun j => B + 2 * unit n B * j.val))
    else
      Fin.cases B (Fin.cases (2 * B + 1) (fun j =>
        if j ∈ S then prefixWork S w j else B + 1 + prefixWork Sᶜ w j))

-- Run the item tasks in index order on processor 0 and in two batches on
-- processor 1. The first item belongs to the early batch.
private theorem build_schedule {n B : ℕ} (first : Fin n) (hf : first.val = 0)
    (hB : 0 < B) (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (hweight : ∑ j, w j = 2 * B)
    (S : Finset (Fin n)) (hfirst : first ∈ S) (hS : ∑ j ∈ S, w j = B) :
    ∃ s : Fin 2 → Fin (n + 2) → ℕ,
      (∀ p, Function.Injective (s p)) ∧
      (∀ p j k, s p j < s p k → finish w B s p j ≤ s p k) ∧
      (∀ j, Disjoint (Set.Ico (s 0 j) (finish w B s 0 j))
        (Set.Ico (s 1 j) (finish w B s 1 j))) ∧
      ∑ j, completion w B s j ≤ budget n B := by
  let s := packStarts w B S
  let q := 2 * unit n B
  have hq : 0 < q := by simp [q, unit]
  have hbig : B + 1 ≤ q := by dsimp [q, unit]; nlinarith
  have hc : ∑ j ∈ Sᶜ, w j = B := by
    have := Finset.sum_add_sum_compl S w
    omega
  have sA0 : s 0 anchor = 0 := rfl
  have sD0 : s 0 finalJob = B + q * n := rfl
  have sI0 (j : Fin n) : s 0 (item j) = B + q * j.val := rfl
  have sA1 : s 1 anchor = B := rfl
  have sD1 : s 1 finalJob = 2 * B + 1 := rfl
  have sI1 (j : Fin n) : s 1 (item j) =
      if j ∈ S then prefixWork S w j else B + 1 + prefixWork Sᶜ w j := rfl
  have fA0 : finish w B s 0 anchor = B := by simp [finish, sA0]
  have fD0 : finish w B s 0 finalJob = B + q * n := by simp [finish, sD0]
  have fI0 (j : Fin n) : finish w B s 0 (item j) = B + q * (j.val + 1) := by
    simp [finish, sI0, q, Nat.mul_succ, Nat.add_assoc]
  have fA1 : finish w B s 1 anchor = B + 1 := by simp [finish, sA1]
  have fD1 : finish w B s 1 finalJob = 2 * B + 1 + long n B := by simp [finish, sD1]
  have fI1 (j : Fin n) : finish w B s 1 (item j) = s 1 (item j) + w j := by simp [finish]
  have hL (j) (hj : j ∈ S) : finish w B s 1 (item j) ≤ B := by
    rw [fI1, sI1, ite_eq_left hj, ← hS]
    exact prefix_add_le S S w j hj (fun _ h _ => h)
  have hR (j) (hj : j ∉ S) : finish w B s 1 (item j) ≤ 2 * B + 1 := by
    have := prefix_add_le Sᶜ Sᶜ w j (by simpa) (fun _ h _ => h)
    rw [fI1, sI1, ite_eq_right hj]
    omega
  have hstart (j) (hj : j ∉ S) : B + 1 ≤ s 1 (item j) := by
    rw [sI1, ite_eq_right hj]
    omega
  have hlimit (j : Fin n) : finish w B s 0 (item j) ≤ s 0 finalJob := by
    rw [fI0, sD0]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left q (by omega)) B
  have horder0 (j k : Fin (n + 2)) (hne : j ≠ k) :
      (finish w B s 0 j ≤ s 0 k ∧ s 0 j < s 0 k) ∨
      (finish w B s 0 k ≤ s 0 j ∧ s 0 k < s 0 j) := by
    have hA (i : Fin n) : finish w B s 0 anchor ≤ s 0 (item i) ∧
        s 0 anchor < s 0 (item i) := by rw [fA0, sA0, sI0]; omega
    have hD (i : Fin n) : finish w B s 0 (item i) ≤ s 0 finalJob ∧
        s 0 (item i) < s 0 finalJob := by
      refine ⟨hlimit i, ?_⟩
      rw [sI0, sD0]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left i.isLt hq) B
    rcases job_cases j with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases job_cases k with rfl | rfl | ⟨u, rfl⟩
    · contradiction
    · left; rw [fA0, sA0, sD0]; omega
    · exact Or.inl (hA u)
    · right; rw [fA0, sA0, sD0]; omega
    · contradiction
    · exact Or.inr (hD u)
    · exact Or.inr (hA i)
    · exact Or.inl (hD i)
    · have h (a b : Fin n) (hab : a < b) :
          finish w B s 0 (item a) ≤ s 0 (item b) ∧ s 0 (item a) < s 0 (item b) := by
        rw [fI0, sI0, sI0]
        have hh : a.val < b.val := hab
        exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left q hh) B,
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hh hq) B⟩
      exact (lt_or_gt_of_ne (fun he => hne (congrArg item he))).imp (h i u) (h u i)
  have horder1 (j k : Fin (n + 2)) (hne : j ≠ k) :
      finish w B s 1 j ≤ s 1 k ∨ finish w B s 1 k ≤ s 1 j := by
    have hA (i : Fin n) : finish w B s 1 anchor ≤ s 1 (item i) ∨
        finish w B s 1 (item i) ≤ s 1 anchor := by
      by_cases hi : i ∈ S
      · exact Or.inr (by simpa [sA1] using hL i hi)
      · exact Or.inl (by simpa [fA1] using hstart i hi)
    have hD (i : Fin n) : finish w B s 1 (item i) ≤ s 1 finalJob := by
      rw [sD1]
      by_cases hi : i ∈ S
      · exact (hL i hi).trans (by omega)
      · exact hR i hi
    rcases job_cases j with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases job_cases k with rfl | rfl | ⟨u, rfl⟩
    · contradiction
    · left; rw [fA1, sD1]; omega
    · exact hA u
    · right; rw [fA1, sD1]; omega
    · contradiction
    · exact Or.inr (hD u)
    · exact (hA i).symm
    · exact Or.inl (hD i)
    · have h (a b : Fin n) (hab : a < b) :
          finish w B s 1 (item a) ≤ s 1 (item b) ∨
          finish w B s 1 (item b) ≤ s 1 (item a) := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · left
          have hp := prefix_add_le S (S.filter (· < b)) w a ha
            (fun j hj hja => Finset.mem_filter.mpr ⟨hj, hja.trans_lt hab⟩)
          simpa [fI1, sI1, ha, hb, prefixWork] using hp
        · exact Or.inl ((hL a ha).trans (by have := hstart b hb; omega))
        · exact Or.inr ((hL b hb).trans (by have := hstart a ha; omega))
        · left
          have hp := prefix_add_le Sᶜ (Sᶜ.filter (· < b)) w a (by simpa)
            (fun j hj hja => Finset.mem_filter.mpr ⟨hj, hja.trans_lt hab⟩)
          rw [fI1, sI1, sI1, ite_eq_right ha, ite_eq_right hb]
          change prefixWork Sᶜ w a + w a ≤ prefixWork Sᶜ w b at hp
          omega
      rcases lt_or_gt_of_ne (fun he => hne (congrArg item he)) with hlt | hgt
      · exact h i u hlt
      · exact (h u i hgt).symm
  have hpos (j : Fin (n + 2)) : 0 < jobLength w B 1 j := by
    rcases job_cases j with rfl | rfl | ⟨i, rfl⟩
    · simp
    · simp [long]
    · simpa using hw i
  have hord (p : Fin 2) : ∀ j k : Fin (n + 2), j ≠ k →
      (finish w B s p j ≤ s p k ∧ s p j < s p k) ∨
      (finish w B s p k ≤ s p j ∧ s p k < s p j) := by
    have hp : ∀ p : Fin 2, p = 0 ∨ p = 1 := by decide
    rcases hp p with rfl | rfl
    · exact horder0
    · intro j k h
      have hj := hpos j
      have hk := hpos k
      rcases horder1 j k h with he | he
      · exact Or.inl ⟨he, by dsimp [finish] at he; omega⟩
      · exact Or.inr ⟨he, by dsimp [finish] at he; omega⟩
  refine ⟨s, fun p j k he => ?_, fun p j k hlt => ?_, fun j => ?_, ?_⟩
  · by_contra hne
    rcases hord p j k hne with h | h <;> omega
  · rcases hord p j k (fun e => hlt.ne (congrArg (s p) e)) with h | h
    · exact h.1
    · omega
  · rcases job_cases j with rfl | rfl | ⟨i, rfl⟩
    · exact disjoint_of_end_le (by rw [fA0, sA1])
    · simp only [fD0, sD0, Set.Ico_self, Set.empty_disjoint]
    · apply Disjoint.symm
      apply disjoint_of_end_le
      by_cases hi : i ∈ S
      · rw [sI0]
        exact (hL i hi).trans (by omega)
      · have hne : i ≠ first := fun he => hi (he ▸ hfirst)
        have hv : 1 ≤ i.val := by
          have : i.val ≠ first.val := fun he => hne (Fin.ext he)
          omega
        have hmul := Nat.mul_le_mul_left q hv
        rw [sI0]
        exact (hR i hi).trans (by omega)
  · have hA' : completion w B s anchor ≤ B + 1 := by simp [completion, fA0, fA1]
    have hD' : completion w B s finalJob ≤ 2 * B + 1 + long n B := by
      have hn : 1 ≤ n := by have := first.isLt; omega
      have hm := Nat.mul_le_mul_left (unit n B * n) (show 2 ≤ n + 1 by omega)
      have he : q * n ≤ unit n B * (n * (n + 1)) := by dsimp [q]; nlinarith
      rw [completion, fD0, fD1, max_le_iff]
      constructor
      · unfold long shortCost
        omega
      · rfl
    have hI' (i : Fin n) :
        completion w B s (item i) ≤ B + q * (i.val + 1) := by
      have hmul := Nat.mul_le_mul_left q (show 1 ≤ i.val + 1 by omega)
      have he : finish w B s 1 (item i) ≤ 2 * B + 1 := by
        by_cases hi : i ∈ S
        · exact (hL i hi).trans (by omega)
        · exact hR i hi
      rw [completion, max_le_iff, fI0]
      simp only [le_refl, true_and]
      omega
    rw [sum_jobs]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hI' j
    dsimp [q] at hs
    rw [sum_item_bound] at hs
    unfold budget shortCost
    omega

private def jobs (ws : List ℕ) (B : ℕ) : List (List ℕ) :=
  [B, 1] :: [0, long ws.length B] :: ws.map (fun w => [2 * unit ws.length B, w])

private abbrev instanceOf (ws : List ℕ) (B : ℕ) : OpenShopSchedulingInstance :=
  (2, jobs ws B, budget ws.length B)

private theorem jobs_eq (ws : List ℕ) (B : ℕ) :
    jobs ws B = List.ofFn (fun j => [jobLength ws.get B 0 j, jobLength ws.get B 1 j]) := by
  rw [List.ofFn_succ, List.ofFn_succ]
  have hmap :
      ws.map (fun w => [2 * unit ws.length B, w]) =
        List.ofFn (fun j : Fin ws.length => [2 * unit ws.length B, ws.get j]) := by
    calc
      _ = (List.ofFn ws.get).map (fun w => [2 * unit ws.length B, w]) :=
        congrArg (List.map (fun w => [2 * unit ws.length B, w])) (List.ofFn_get ws).symm
      _ = _ := List.map_ofFn ..
  rw [jobs, hmap]
  rfl

private theorem wf_instance (ws : List ℕ) (B : ℕ) : WellFormed (instanceOf ws B) := by
  refine ⟨rfl, ?_, by simp [jobs]⟩
  intro job hj
  change job ∈ jobs ws B at hj
  simp only [jobs, List.mem_cons, List.mem_map] at hj
  rcases hj with rfl | rfl | ⟨_, _, rfl⟩ <;> rfl

private theorem feasible_iff (ws : List ℕ) (B : ℕ) (hn : 0 < ws.length) (hB : 0 < B)
    (hw : ∀ w ∈ ws, 0 < w) (ht : ws.sum = 2 * B) :
    TwoProcessorOpenShopMeanFlowTimeFeasible (instanceOf ws B) ↔
      ∃ S : Finset (Fin ws.length), ∑ j ∈ S, ws.get j = B := by
  let i := instanceOf ws B
  change TwoProcessorOpenShopMeanFlowTimeFeasible i ↔ _
  let n := ws.length
  let w : Fin n → ℕ := ws.get
  have hjobs : i.2.1 = List.ofFn (fun j => [jobLength w B 0 j, jobLength w B 1 j]) :=
    jobs_eq ws B
  have hn' : i.2.1.length = n + 2 := by rw [hjobs, List.length_ofFn]
  let e : Fin (n + 2) ≃ Fin i.2.1.length := finCongr hn'.symm
  have hlen (p : Fin 2) (j : Fin (n + 2)) : taskLength i p (e j) = jobLength w B p j := by
    unfold taskLength
    have hget : i.2.1.get (e j) = [jobLength w B 0 j, jobLength w B 1 j] := by
      simp only [List.get_eq_getElem, hjobs, List.getElem_ofFn]
      exact congrArg (fun i : Fin (n + 2) => [jobLength w B 0 i, jobLength w B 1 i])
        (Fin.ext rfl)
    rw [hget]
    fin_cases p <;> rfl
  have hweight : (∑ j, w j) = 2 * B := by
    exact (Fin.sum_univ_getElem ws).trans ht
  have hsup (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
    have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [h]
    simp
  constructor
  · rintro ⟨σ, ⟨hi, hm, hd, _⟩, hs⟩
    let s : Fin 2 → Fin (n + 2) → ℕ := fun p j => σ p (e j)
    apply extract_partition hn hB w hweight s (fun p => (hi p).comp e.injective)
    · intro p j k hk
      simpa only [finish, s, hlen] using hm p (e k) (e j) hk
    · simpa only [finish, s, hlen] using hd (e anchor) (0 : Fin 2) (1 : Fin 2) one_ne_zero.symm
    · rw [← e.sum_comp (fun j : Fin i.2.1.length =>
        Finset.univ.sup (fun p => σ p j + taskLength i p j))] at hs
      simpa only [completion, finish, s, hsup, hlen] using hs
  · rintro ⟨S₀, hS₀⟩
    let first : Fin n := ⟨0, hn⟩
    obtain ⟨S, hfirst, hS⟩ : ∃ S : Finset (Fin n), first ∈ S ∧ ∑ j ∈ S, w j = B := by
      by_cases h : first ∈ S₀
      · exact ⟨S₀, h, hS₀⟩
      · refine ⟨S₀ᶜ, by simpa using h, ?_⟩
        have he := Finset.sum_add_sum_compl S₀ w
        change ∑ j ∈ S₀, w j = B at hS₀
        rw [hS₀, hweight] at he
        change (∑ j ∈ S₀ᶜ, w j) = B
        omega
    obtain ⟨s, hi, hm, hd, hs⟩ := build_schedule first rfl hB w
      (fun j => hw _ (List.get_mem _ _)) hweight S hfirst hS
    let σ : Fin 2 → Fin i.2.1.length → ℕ := fun p j => s p (e.symm j)
    have hfin (p : Fin 2) (j : Fin i.2.1.length) :
        σ p j + taskLength i p j = finish w B s p (e.symm j) := by
      simpa [σ, finish] using congrArg (σ p j + ·) (hlen p (e.symm j))
    refine ⟨σ, ⟨fun p => (hi p).comp e.symm.injective, ?_, ?_, ?_⟩, ?_⟩
    · intro p j k hk
      rw [hfin]
      exact hm p _ _ hk
    · intro j p q hpq
      rw [hfin, hfin]
      fin_cases p <;> fin_cases q
      · contradiction
      · exact hd (e.symm j)
      · exact (hd (e.symm j)).symm
      · contradiction
    · intro p j
      rw [hfin]
      have he : finish w B s p (e.symm j) ≤ completion w B s (e.symm j) := by
        fin_cases p
        · exact le_max_left ..
        · exact le_max_right ..
      exact he.trans ((Finset.single_le_sum (f := completion w B s)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e.symm j))).trans hs)
    · rw [← e.sum_comp (fun j : Fin i.2.1.length =>
        Finset.univ.sup (fun p => σ p j + taskLength i p j))]
      simpa only [hsup, hfin, Equiv.symm_apply_apply, completion] using hs

private theorem sublist_sum_iff (ws : List ℕ) (B : ℕ) :
    (∃ S : Finset (Fin ws.length), ∑ j ∈ S, ws.get j = B) ↔
      ∃ ys : List ℕ, ys.Sublist ws ∧ ys.sum = B := by
  have h := List.exists_sublist_map_sum_eq_iff (List.finRange ws.length)
    (List.nodup_finRange _) ws.get B
  rw [← List.ofFn_eq_map, List.ofFn_get] at h
  simpa only [List.mem_finRange, implies_true, true_and] using h.symm

private def positive (as : List ℕ) : List ℕ := as.filter (0 < ·)

private theorem positive_sum (as : List ℕ) : (positive as).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases h : 0 < a
    · simpa [positive, h] using congrArg (a + ·) ih
    · have : a = 0 := by omega
      subst a
      simpa [positive] using ih

private theorem positive_preserves (as : List ℕ) :
    Partition.PartitionFeasible (positive as) ↔ Partition.PartitionFeasible as := by
  rw [Partition.PartitionFeasible, Partition.PartitionFeasible, positive_sum]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr.trans List.filter_sublist, h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨positive r, hr.filter _, by rwa [positive_sum]⟩

private def paddedWeights (as : List ℕ) : List ℕ :=
  let d := as.sum + 1
  d :: d :: as.map (· * 2)

private theorem map_double_sum (as : List ℕ) : (as.map (· * 2)).sum = as.sum * 2 := by
  simpa using List.sum_map_mul_right as id 2

private theorem padded_preserves (as : List ℕ) :
    (∃ r : List ℕ, r.Sublist (paddedWeights as) ∧ r.sum = 2 * as.sum + 1) ↔
      Partition.PartitionFeasible as := by
  rw [Partition.feasible_iff_doubled_sublist]
  constructor
  · rintro ⟨r, hr, hsum⟩
    simp only [paddedWeights] at hr
    rcases List.sublist_cons_iff.mp hr with hr | ⟨u, rfl, hu⟩
    · rcases List.sublist_cons_iff.mp hr with hr | ⟨u, rfl, hu⟩
      · have hh := hr.sum_le_sum (fun _ _ => Nat.zero_le _)
        rw [map_double_sum] at hh
        omega
      · exact ⟨u, hu, by simp only [List.sum_cons] at hsum; omega⟩
    · rcases List.sublist_cons_iff.mp hu with hu | ⟨v, rfl, _⟩
      · exact ⟨u, hu, by simp only [List.sum_cons] at hsum; omega⟩
      · simp only [List.sum_cons] at hsum
        omega
  · rintro ⟨r, hr, hs⟩
    refine ⟨(as.sum + 1) :: r, (hr.cons _).cons_cons _, ?_⟩
    simp [hs]
    omega

private theorem gadget_correct (as : List ℕ) :
    twoProcessorOpenShopMeanFlowTimeDec
        (bitEncode (instanceOf (paddedWeights (positive as)) (2 * (positive as).sum + 1))) =
      Partition.partitionDec (bitEncode as) := by
  let ys := positive as
  let B := 2 * ys.sum + 1
  let ws := paddedWeights ys
  have hw (x : ℕ) (hx : x ∈ ws) : 0 < x := by
    simp only [ws, paddedWeights, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
    · omega
    · omega
    · exact Nat.mul_pos ((List.mem_filter.mp hy).2 |> of_decide_eq_true) (by decide)
  have ht : ws.sum = 2 * B := by
    simp only [ws, B, paddedWeights, List.sum_cons, map_double_sum]
    omega
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp only [twoProcessorOpenShopMeanFlowTimeDec, bitDecode_bitEncode, decide_eq_true_eq,
    wf_instance, true_and]
  rw [feasible_iff ws B (by simp [ws, paddedWeights]) (by simp [B]) hw ht, sublist_sum_iff,
    padded_preserves, positive_preserves]

open Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

open BinaryNatEncoding (bitEncode_nat)

@[simp] private theorem encode_empty {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := by rw [bitEncode_eq_flatMap]; rfl

private def mkJob (a b : Bits) : Bits := delimit (delimit a ++ delimit b)

private theorem mkJob_encode (a b : ℕ) :
    mkJob (encodeNat a) (encodeNat b) = delimit (bitEncode [a, b]) := by
  rw [← bitEncode_nat, ← bitEncode_nat, bitEncode_cons, bitEncode_cons]
  simp only [mkJob, encode_empty, List.append_nil]

private noncomputable def creditPolynomial : Polynomial ℕ :=
  Polynomial.C 4 * (Polynomial.X + 1) ^ 2

private def credit (q r : Bits) : Bits :=
  List.replicate (4 * (q.length + r.length + 1) ^ 2) false

private theorem credit_length (q r : Bits) :
    (credit q r).length = 4 * (q.length + r.length + 1) ^ 2 := by
  simp [credit]

-- The padding shrinks when an item frame is consumed, paying for the new job frame.
-- The length guard also bounds steps on strings outside this representation.
private def stage (q r out : Bits) : Bits :=
  delimit r ++ (delimit q ++ (delimit (credit q r) ++ out))

private def finished (x : Bits) : Bits := afterFrame (afterFrame (afterFrame x))

private def consumeJob (q unread out : Bits) : Bits :=
  stage q (afterFrame unread) (out ++ mkJob q (firstFrame unread))

private def next (state : Bits) : Bits :=
  let candidate := consumeJob (firstFrame (afterFrame state)) (firstFrame state) (finished state)
  if candidate.length ≤ state.length then candidate else state

private theorem polyStage {q r out : Bits → Bits}
    (hq : IsPolyTime q) (hr : IsPolyTime r) (ho : IsPolyTime out) :
    IsPolyTime (fun x => stage (q x) (r x) (out x)) := by
  have he (a b : Bits) :
      List.replicate (creditPolynomial.eval (a ++ b).length) false = credit a b := by
    simp [creditPolynomial, credit]
  have hc : IsPolyTime (fun x => credit (q x) (r x)) := by
    have hpoly := (polyAppend hq hr).comp (polySize creditPolynomial)
    change IsPolyTime (fun x => List.replicate (creditPolynomial.eval (q x ++ r x).length)
      false) at hpoly
    simpa only [he] using hpoly
  exact polyPack hr (polyPack hq (polyPack hc ho))

private theorem polyFinished : IsPolyTime finished :=
  polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)

private theorem polyJob {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => mkJob (a x) (b x)) :=
  (polyPack ha (hb.comp polyDelimit)).comp polyDelimit

private theorem polyNext : IsPolyTime next := by
  have hq := polyAfterFrame.comp polyFirstFrame
  have hstep : IsPolyTime (fun s => consumeJob (firstFrame (afterFrame s))
      (firstFrame s) (finished s)) :=
    polyStage hq (polyFirstFrame.comp polyAfterFrame)
      (polyAppend polyFinished (polyJob hq (polyFirstFrame.comp polyFirstFrame)))
  have hid := Cslib.Complexity.isPolyTime_id (α := Bits)
  unfold next
  simpa only [Function.comp_apply, id_eq, decide_eq_true_eq] using
    polyIte ((polyPair hid hstep).comp polyLengthLe) hstep hid

private theorem next_frame (q p r out : Bits) :
    next (stage q (delimit p ++ r) out) = stage q r (out ++ mkJob q p) := by
  have h : (stage q r (out ++ mkJob q p)).length ≤
      (stage q (delimit p ++ r) out).length := by
    simp only [stage, mkJob, List.length_append, length_delimit, credit_length]
    have hp : 1 ≤ 2 * p.length + 1 := by omega
    have hmul := Nat.mul_le_mul_left (q.length + r.length + 1) hp
    nlinarith
  simp only [next, consumeJob, stage, finished, afterFrame_delimit, firstFrame_delimit]
  exact ite_eq_left h

private theorem iterate_jobs (q : ℕ) (ws : List ℕ) (out : Bits) (k : ℕ)
    (hk : ws.length ≤ k) :
    finished (next^[k] (stage (encodeNat q) (bitEncode ws) out)) =
      out ++ bitEncode (ws.map fun w => [q, w]) := by
  induction ws generalizing out k with
  | nil =>
    have he : next (stage (encodeNat q) (bitEncode ([] : List ℕ)) out) =
        stage (encodeNat q) (bitEncode ([] : List ℕ)) out := by
      rw [encode_empty]
      have h : ¬(stage (encodeNat q) [] (out ++ mkJob (encodeNat q) [])).length ≤
          (stage (encodeNat q) [] out).length := by
        simp only [stage, mkJob, List.length_append, length_delimit, List.length_nil]
        omega
      simp only [next, consumeJob, stage, finished, firstFrame_delimit, afterFrame_delimit]
      exact ite_eq_right h
    rw [Function.iterate_fixed he]
    simp [finished, stage]
  | cons w ws ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, bitEncode_cons, bitEncode_nat, next_frame, ih]
      · rw [List.map_cons, bitEncode_cons, mkJob_encode, List.append_assoc]
      · simpa using hk

private def itemBits (q r : Bits) : Bits :=
  let x := stage q r []
  finished (next^[(bitEncode x).length + 1] x)

private theorem polyItemBits {q r : Bits → Bits} (hq : IsPolyTime q) (hr : IsPolyTime r) :
    IsPolyTime (fun x => itemBits (q x) (r x)) := by
  have h := polyNext.iterate 0 fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    dsimp only [next]
    split <;> omega
  exact ((polyStage hq hr (polyConst [])).comp h).comp polyFinished

private theorem itemBits_encode (q : ℕ) (ws : List ℕ) :
    itemBits (encodeNat q) (bitEncode ws) = bitEncode (ws.map fun w => [q, w]) := by
  have h := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode ws)
  have h' : ws.length ≤ (bitEncode (stage (encodeNat q) (bitEncode ws) [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [stage, List.length_append, length_delimit, List.length_nil]
    omega
  simpa [itemBits] using iterate_jobs q ws [] _ h'

private def positiveBits : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun o => if o.isSome then [false] else [])

private theorem positiveBits_encode (as : List ℕ) :
    positiveBits (bitEncode as) = bitEncode (positive as) := by
  have hp (p : Bits) : p.flatMap (fun b => [true, b]) ++ [false] = delimit p := by
    induction p with
    | nil => rfl
    | cons b p ih => simp [delimit, ih]
  induction as with
  | nil => simp [positiveBits, positive]
  | cons a as ih =>
    rw [bitEncode_cons, bitEncode_nat, positiveBits, blocks_frame]
    change [] ++ _ ++ _ ++ positiveBits (bitEncode as) = _
    rw [ih]
    have ha : encodeNat a = [] ↔ a = 0 := by
      rw [← decodeNat_eq_zero_iff, decode_encodeNat]
    cases h : encodeNat a with
    | nil => have hz := ha.mp h; subst a; simp [positive]
    | cons b p =>
      have hz : 0 < a := Nat.pos_of_ne_zero fun he => by simp [he, TM2Recursive.encodeNat_zero] at h
      have hh : (b :: p).getLast?.isSome = true := by simp
      rw [List.nil_append, hh, ite_eq_left rfl, hp]
      simp [positive, hz, bitEncode_cons, h]

private def readSum (x : Bits) : ℕ :=
  decodeNat (firstFrame (Partition.reduceToSubsetSum x))

private theorem polySum : IsPolyTime (fun x => encodeNat (readSum x)) := by
  simpa [readSum, Function.comp_def, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    using (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame).comp
      Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem reduceToSubsetSum_encode (as : List ℕ) :
    Partition.reduceToSubsetSum (bitEncode as) =
      delimit (encodeNat as.sum) ++ bitEncode (as.map (· * 2)) := by
  rw [Partition.reduceToSubsetSum, bitDecode_bitEncode, bitEncode_eq_flatMap]
  rfl

private theorem readSum_encode (as : List ℕ) : readSum (bitEncode as) = as.sum := by
  simp [readSum, reduceToSubsetSum_encode]

private def count (x : Bits) : ℕ := readSum (marks (delimit (encodeNat 1)) x)

private theorem polyCount : IsPolyTime (fun x => encodeNat (count x)) :=
  (polyBlocks [] (fun _ => []) (fun _ => delimit (encodeNat 1))).comp polySum

private theorem count_encode (as : List ℕ) : count (bitEncode as) = as.length := by
  have h : marks (delimit (encodeNat 1)) (bitEncode as) =
      bitEncode (List.replicate as.length (1 : ℕ)) := by
    change marks _ ((as.map encodeNat).map delimit).flatten =
      (((List.replicate as.length 1).map encodeNat).map delimit).flatten
    rw [marks_frames, List.length_map, List.map_replicate, List.map_replicate]
  simp [count, h, readSum_encode]

private abbrev BinaryTime (f : Bits → ℕ) := IsPolyTime (fun x => encodeNat (f x))

private theorem bin_const (a : ℕ) : BinaryTime (fun _ => a) := polyConst _

private theorem bin_add {f g : Bits → ℕ} (hf : BinaryTime f) (hg : BinaryTime g) :
    BinaryTime (fun x => f x + g x) := by
  simpa using polyEncodeAdd hf hg

private theorem bin_mul {f g : Bits → ℕ} (hf : BinaryTime f) (hg : BinaryTime g) :
    BinaryTime (fun x => f x * g x) := by
  simpa using polyEncodeMul hf hg

-- The first field of the SUBSET SUM instance is the sum of the positive weights.
-- Its remaining fields already encode the doubled weights.
private def padItems (packed : Bits) : Bits :=
  let padding := decodeNat (firstFrame packed) + 1
  bitEncode [padding, padding] ++ afterFrame packed

private def weights : Bits → Bits := padItems ∘ Partition.reduceToSubsetSum ∘ positiveBits

private theorem polyWeights : IsPolyTime weights := by
  have hp : IsPolyTime positiveBits := polyBlocks _ _ _
  apply (hp.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
  have h := polyEncodeAdd polyFirstFrame (polyConst (encodeNat 1))
  unfold padItems
  simpa only [bitEncode_cons, encode_empty, bitEncode_nat, List.append_nil,
    List.append_assoc, decode_encodeNat] using polyPack h (polyPack h polyAfterFrame)

private theorem weights_encode (as : List ℕ) :
    weights (bitEncode as) = bitEncode (paddedWeights (positive as)) := by
  simp [weights, padItems, positiveBits_encode, reduceToSubsetSum_encode, paddedWeights,
    bitEncode_cons, List.append_assoc]

private def shopCode (ws : Bits) (B : ℕ) : Bits :=
  let n := count ws
  let specialJobs := mkJob (encodeNat B) (encodeNat 1) ++
    mkJob (encodeNat 0) (encodeNat (long n B))
  let allJobs := specialJobs ++ itemBits (encodeNat (2 * unit n B)) ws
  delimit (encodeNat 2) ++ (delimit allJobs ++ encodeNat (budget n B))

private theorem polyShopCode {ws : Bits → Bits} {b : Bits → ℕ}
    (hw : IsPolyTime ws) (hb : BinaryTime b) : IsPolyTime (fun x => shopCode (ws x) (b x)) := by
  let n x := count (ws x)
  have hn : BinaryTime n := hw.comp polyCount
  have hu : BinaryTime (fun x => unit (n x) (b x)) :=
    bin_mul (bin_add hn (bin_const 2)) (bin_add hb (bin_const 1))
  have hc : BinaryTime (fun x => shortCost (n x) (b x)) :=
    bin_add (bin_add (bin_add hb (bin_const 1))
      (bin_add (bin_mul (bin_const 2) hb) (bin_const 1)))
      (bin_add (bin_mul hn hb) (bin_mul hu (bin_mul hn (bin_add hn (bin_const 1)))))
  have hl := bin_add hc (bin_const 1)
  have hs := polyAppend (polyJob hb (bin_const 1)) (polyJob (bin_const 0) hl)
  exact polyPack (bin_const 2) (polyPack
    (polyAppend hs (polyItemBits (bin_mul (bin_const 2) hu) hw)) (bin_add hl hc))

private def convert (x : Bits) : Bits := shopCode (weights x) (2 * readSum x + 1)

private theorem convert_encode (as : List ℕ) :
    convert (bitEncode as) =
      bitEncode (instanceOf (paddedWeights (positive as)) (2 * (positive as).sum + 1)) := by
  simp only [convert, shopCode, readSum_encode, positive_sum, weights_encode, count_encode,
    itemBits_encode, mkJob_encode, instanceOf, jobs, bitEncode_cons, List.append_assoc]
  rw [← bitEncode_nat, ← bitEncode_nat]
  rfl

/-- **SAT reduces to TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME `O2||∑ C_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Achugbue and Chin (1982); Brucker and Knust, scheduling
classification, class `o_nop`. -/
public theorem satDec_polyManyOneRed_twoProcessorOpenShopMeanFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorOpenShopMeanFlowTimeDec
    := by
  apply (subsetSumDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
  refine ⟨convert ∘ Partition.reduceFromSubsetSum,
    Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
      (polyShopCode polyWeights (bin_add (bin_mul (bin_const 2) polySum) (bin_const 1))),
    fun x => ?_⟩
  rw [Partition.reduceFromSubsetSum_correct, Function.comp_apply, Partition.reduceFromSubsetSum]
  cases SSVerify.decodeSS x with
  | none => rw [convert_encode, gadget_correct]
  | some p => rw [convert_encode, gadget_correct]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime
