/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|Σw_iC_i`

This module proves `satDec_polyManyOneRed_chainsUnitParallelBatchingWeightedCompletion`. The
reduction composes the repository's reduction from SAT to 3-COLOR
(`Cslib.Complexity.Karp.reduceCol`), the reduction from loopless 3-COLOR to exact 4-bin packing
of `MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal`
(`colorable_iff_threeDM`, `threeDM_iff_exactFourBin`) and a reduction from exact 4-bin packing to
the batching problem derived here. For `p` bins of capacity `B` and items `a_i`, the batching
instance has batch capacity `p` and, for each item, one chain of `a_i + p * B + B + 1` unit jobs
with weights `0, 1, …, 1, 2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

open Finset
open TwoProcessorTreePrecedenceCompletionTime (Task Prec toParent IsInTree IsOutTree
  ImmediatePredecessor TwoProcessorTreePrecedenceCompletionTimeInstance
  TwoProcessorTreePrecedenceCompletionTimeFeasible)
open SchedulingToMinimizeWeightedCompletionTime (weight running taskLength weightedCompletionTime)

private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance

/-! ### Unit jobs whose listed pairs are the pairs of a chain labelling -/

-- The listed pairs are exactly the increasing pairs of jobs with equal labels.
private def Labelled (i : Inst) (chain : ℕ → ℕ) : Prop :=
  ∀ x y, (x, y) ∈ i.2.2.2 ↔ y < i.2.1.length ∧ x < y ∧ chain x = chain y

private theorem wellFormed_of_labelled {i : Inst} {chain : ℕ → ℕ} (h : Labelled i chain)
    (hunit : ∀ p ∈ i.2.1, p.1 = 1) (hb : 0 < i.1) (hN : i.1 < i.2.1.length) : WellFormed i := by
  have hp (s t : Task (2, i.2)) : Prec (2, i.2) s t ↔ s.val < t.val ∧ chain s = chain t :=
    (h s t).trans (and_iff_right t.isLt)
  refine ⟨⟨rfl, hunit, ?_, { irrefl := ?_, trans := ?_ }, ?_, ?_⟩, hb, hN⟩
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hy, hlt, _⟩ := (h x y).mp hxy
    exact ⟨hlt.trans hy, hy⟩
  · intro t ht
    exact lt_irrefl _ ((hp t t).mp ht).1
  · intro r s t hrs hst
    rw [hp] at *
    exact ⟨hrs.1.trans hst.1, hrs.2.trans hst.2⟩
  · rintro t a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    rw [hp] at ha hc
    rcases lt_trichotomy a.val c.val with hl | hl | hl
    · exact (hc' a ⟨(hp _ _).mpr ha, (hp _ _).mpr ⟨hl, ha.2.symm.trans hc.2⟩⟩).elim
    · exact Fin.ext hl
    · exact (ha' c ⟨(hp _ _).mpr hc, (hp _ _).mpr ⟨hl, hc.2.symm.trans ha.2⟩⟩).elim
  · rintro t a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    rw [hp] at ha hc
    rcases lt_trichotomy a.val c.val with hl | hl | hl
    · exact (ha' c ⟨(hp _ _).mpr ⟨hl, ha.2.trans hc.2.symm⟩, (hp _ _).mpr hc⟩).elim
    · exact Fin.ext hl
    · exact (hc' a ⟨(hp _ _).mpr ⟨hl, hc.2.trans ha.2.symm⟩, (hp _ _).mpr ha⟩).elim

-- With unit jobs, a schedule is a start time per job index.
private theorem feasible_iff_of_labelled {i : Inst} {chain : ℕ → ℕ} (h : Labelled i chain)
    (hunit : ∀ p ∈ i.2.1, p.1 = 1) :
    TwoProcessorTreePrecedenceCompletionTimeFeasible i ↔
      ∃ σ : ℕ → ℕ, (∀ t, ∑ x ∈ range i.2.1.length, (if σ x = t then 1 else 0) ≤ i.1) ∧
        (∀ x y, x < y → y < i.2.1.length → chain x = chain y → σ x < σ y) ∧
        ∑ x ∈ range i.2.1.length, (σ x + 1) * (i.2.1.getD x (0, 0)).2 ≤ i.2.2.1 := by
  have hlen (t : Task i) : taskLength (toParent i) t = 1 := hunit _ (List.get_mem _ _)
  have hw (t : Task i) : weight (toParent i) t = (i.2.1.getD t.val (0, 0)).2 := by
    rw [List.getD_eq_getElem _ _ t.isLt]
    rfl
  have hrun (σ : Task i → ℕ) (t : ℕ) :
      running (toParent i) σ t = univ.filter fun x => σ x = t := by
    ext x
    rw [running, mem_filter, mem_filter, hlen]
    simp only [mem_univ, true_and]
    omega
  have hsum (F : ℕ → ℕ) : ∑ x : Task i, F x = ∑ x ∈ range i.2.1.length, F x :=
    Fin.sum_univ_eq_sum_range F _
  constructor
  · rintro ⟨σ, hcap, hprec, hK⟩
    let σ' (x : ℕ) := if hx : x < i.2.1.length then σ ⟨x, hx⟩ else 0
    have hσ (x : Task i) : σ' x = σ x := by simp [σ', x.isLt]
    refine ⟨σ', fun t => ?_, fun x y hxy hy hc => ?_, ?_⟩
    · rw [← hsum fun x => if σ' x = t then 1 else 0]
      simp only [hσ]
      rw [← card_filter, ← hrun]
      exact hcap t
    · have hp := hprec ⟨x, hxy.trans hy⟩ ⟨y, hy⟩ ((h x y).mpr ⟨hy, hxy, hc⟩)
      rw [hlen] at hp
      simpa [σ', hy, hxy.trans hy, Nat.succ_le_iff] using hp
    · rw [← hsum fun x => (σ' x + 1) * (i.2.1.getD x (0, 0)).2]
      simp only [hσ]
      refine le_trans (le_of_eq ?_) hK
      refine sum_congr rfl fun x _ => ?_
      rw [hlen, hw]
  · rintro ⟨σ, hcap, hprec, hK⟩
    refine ⟨fun x => σ x, fun t => ?_, fun x y hxy => ?_, ?_⟩
    · rw [hrun, card_filter, hsum fun x => if σ x = t then 1 else 0]
      exact hcap t
    · obtain ⟨hy, hlt, hc⟩ := (h x y).mp hxy
      rw [hlen]
      exact hprec x y hlt hy hc
    · refine le_trans (le_of_eq ?_) hK
      rw [weightedCompletionTime, ← hsum fun x => (σ x + 1) * (i.2.1.getD x (0, 0)).2]
      refine sum_congr rfl fun x _ => ?_
      rw [hlen, hw]

/-! ### Chains laid out one after another -/

-- The first job of item `r` when the items, of lengths `ls`, are listed one after another.
private def start (ls : List ℕ) (r : ℕ) : ℕ := (ls.take r).sum

private theorem start_succ (a : ℕ) (ls : List ℕ) (r : ℕ) :
    start (a :: ls) (r + 1) = a + start ls r := by
  simp [start]

private theorem start_mono (ls : List ℕ) {r r' : ℕ} (h : r ≤ r') : start ls r ≤ start ls r' := by
  unfold start
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.take_append_drop r (ls.take (r + d)), List.take_take, min_eq_left (by omega),
    List.sum_append]
  omega

private theorem start_add_getD (ls : List ℕ) {r : ℕ} (hr : r < ls.length) :
    start ls r + ls.getD r 0 = start ls (r + 1) := by
  unfold start
  rw [List.getD_eq_getElem _ _ hr, List.take_add_one, List.sum_append, List.getElem?_eq_getElem hr]
  simp

private theorem sum_items (ls : List ℕ) (F : ℕ → ℕ) :
    ∑ x ∈ range ls.sum, F x =
      ∑ r ∈ range ls.length, ∑ j ∈ range (ls.getD r 0), F (start ls r + j) := by
  induction ls generalizing F with
  | nil => simp
  | cons a ls ih =>
    rw [List.sum_cons, sum_range_add, ih, List.length_cons, sum_range_succ', add_comm]
    congr 1
    · refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
      rw [start_succ, Nat.add_assoc]
    · simp [start]

-- The job pattern of an item of length `ℓ`: weights `0`, then `1`, and `2` on the last job.
private def pat (ℓ j : ℕ) : ℕ := if j = 0 then 0 else if j + 1 = ℓ then 2 else 1

private def jobsOf (ls : List ℕ) : List (ℕ × ℕ) :=
  ls.flatMap fun ℓ => (List.range ℓ).map fun j => (1, pat ℓ j)

private theorem length_jobsOf (ls : List ℕ) : (jobsOf ls).length = ls.sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp [jobsOf] at ih ⊢

private theorem unit_jobsOf (ls : List ℕ) : ∀ p ∈ jobsOf ls, p.1 = 1 := by
  intro p hp
  simp only [jobsOf, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨_, _, _, _, rfl⟩ := hp
  rfl

private theorem getD_jobsOf (ls : List ℕ) {r j : ℕ} (hr : r < ls.length) (hj : j < ls.getD r 0) :
    (jobsOf ls).getD (start ls r + j) (0, 0) = (1, pat (ls.getD r 0) j) := by
  induction ls generalizing r with
  | nil => simp at hr
  | cons a ls ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero] at hj ⊢
      have hl : j < ((List.range a).map fun j => (1, pat a j)).length := by simpa using hj
      simp only [start, List.take_zero, List.sum_nil, Nat.zero_add, jobsOf, List.flatMap_cons]
      rw [List.getD_append _ _ _ _ hl, List.getD_eq_getElem _ _ hl]
      simp
    | succ r =>
      simp only [List.getD_cons_succ, List.length_cons] at hj hr ⊢
      rw [start_succ, jobsOf, List.flatMap_cons, Nat.add_assoc,
        List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
      exact ih (by omega) hj

-- All increasing pairs of jobs inside each item.
private def arcsOf (ls : List ℕ) : List (ℕ × ℕ) :=
  (List.range ls.length).flatMap fun r => (List.range (ls.getD r 0)).flatMap fun i =>
    (List.range (ls.getD r 0)).flatMap fun j =>
      if i < j then [(start ls r + i, start ls r + j)] else []

private theorem mem_arcsOf {ls : List ℕ} {x y : ℕ} : (x, y) ∈ arcsOf ls ↔
    ∃ r < ls.length, ∃ i j, i < j ∧ j < ls.getD r 0 ∧ x = start ls r + i ∧ y = start ls r + j := by
  simp only [arcsOf, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨r, hr, i, hi, j, hj, h⟩
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨r, hr, i, j, by assumption, hj, rfl, rfl⟩
    · cases h
  · rintro ⟨r, hr, i, j, hij, hj, rfl, rfl⟩
    exact ⟨r, hr, i, hij.trans hj, j, hj, by simp [hij]⟩

-- The item containing job `x`.
private def itemOf (ls : List ℕ) (x : ℕ) : ℕ :=
  ((List.range ls.length).filter fun r => start ls (r + 1) ≤ x).length

private theorem itemOf_eq (ls : List ℕ) {r j : ℕ} (hr : r < ls.length) (hj : j < ls.getD r 0) :
    itemOf ls (start ls r + j) = r := by
  unfold itemOf
  have key : ∀ r' ∈ List.range ls.length,
      decide (start ls (r' + 1) ≤ start ls r + j) = decide (r' < r) := by
    intro r' hr'
    have hr'' := List.mem_range.mp hr'
    by_cases h : r' < r
    · have : start ls (r' + 1) ≤ start ls r := start_mono ls h
      simp only [h, decide_true, decide_eq_true_eq]
      omega
    · have h1 : start ls (r + 1) ≤ start ls (r' + 1) := start_mono ls (by omega)
      have h2 := start_add_getD ls hr
      simp only [h, decide_false, decide_eq_false_iff_not, not_le]
      omega
  rw [List.filter_congr key]
  obtain ⟨d, hd⟩ : ∃ d, ls.length = r + d := ⟨ls.length - r, by omega⟩
  rw [hd, List.range_add, List.filter_append, List.filter_eq_self.mpr (by simp),
    List.filter_eq_nil_iff.mpr (by simp), List.append_nil, List.length_range]

private theorem decompose (ls : List ℕ) {x : ℕ} (hx : x < ls.sum) :
    ∃ r < ls.length, ∃ j < ls.getD r 0, x = start ls r + j := by
  induction ls generalizing x with
  | nil => simp at hx
  | cons a ls ih =>
    by_cases ha : x < a
    · exact ⟨0, by simp, x, by simpa using ha, by simp [start]⟩
    · obtain ⟨r, hr, j, hj, he⟩ := ih (x := x - a) (by simp at hx; omega)
      exact ⟨r + 1, by simpa using hr, j, by simpa using hj, by rw [start_succ]; omega⟩

private def layout (b K : ℕ) (ls : List ℕ) : Inst := (b, jobsOf ls, K, arcsOf ls)

private theorem labelled_layout (b K : ℕ) (ls : List ℕ) :
    Labelled (layout b K ls) (itemOf ls) := by
  intro x y
  change (x, y) ∈ arcsOf ls ↔ y < (jobsOf ls).length ∧ x < y ∧ itemOf ls x = itemOf ls y
  rw [mem_arcsOf, length_jobsOf]
  constructor
  · rintro ⟨r, hr, i, j, hij, hj, rfl, rfl⟩
    have h1 := start_add_getD ls hr
    have h2 : start ls (r + 1) ≤ start ls ls.length := start_mono ls hr
    have h3 : start ls ls.length = ls.sum := by simp [start]
    refine ⟨by omega, by omega, ?_⟩
    rw [itemOf_eq ls hr (hij.trans hj), itemOf_eq ls hr hj]
  · rintro ⟨hy, hxy, he⟩
    obtain ⟨r, hr, i, hi, rfl⟩ := decompose ls (hxy.trans hy)
    obtain ⟨r', hr', j, hj, rfl⟩ := decompose ls hy
    rw [itemOf_eq ls hr hi, itemOf_eq ls hr' hj] at he
    subst he
    exact ⟨r, hr, i, j, by omega, hj, rfl, rfl⟩

/-! ### The cost of a schedule -/

-- Shifting the weight of the first job of an item to its last job.
private theorem pat_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ range (m + 2), f j * pat (m + 2) j + f 0 = ∑ j ∈ range (m + 2), f j + f (m + 1) := by
  have e1 (g : ℕ → ℕ) : ∑ j ∈ range (m + 2), g j = ∑ j ∈ range m, g (j + 1) + g 0 + g (m + 1) := by
    rw [sum_range_succ, sum_range_succ']
  have hmid : ∑ j ∈ range m, f (j + 1) * pat (m + 2) (j + 1) = ∑ j ∈ range m, f (j + 1) := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    have hne : j ≠ m := by omega
    simp [pat, hne]
  rw [e1, e1, hmid]
  simp [pat]
  ring

-- A chain of `ℓ` jobs spans at least `ℓ - 1` time steps.
private theorem chain_spread {σ : ℕ → ℕ} {o ℓ : ℕ}
    (h : ∀ i j, i < j → j < ℓ → σ (o + i) < σ (o + j)) :
    ∀ j < ℓ, σ o + j ≤ σ (o + j) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have := h j (j + 1) (by omega) hj
    have := ih (by omega)
    omega

private theorem layer_cake (N M : ℕ) (σ : ℕ → ℕ) (hM : ∀ x < N, σ x < M) :
    ∑ x ∈ range N, (σ x + 1) = ∑ t ∈ range M, ((range N).filter fun x => t ≤ σ x).card := by
  have h (x : ℕ) (hx : x ∈ range N) :
      σ x + 1 = ∑ t ∈ range M, if t ≤ σ x then 1 else 0 := by
    rw [← card_filter]
    have hs : (range M).filter (fun t => t ≤ σ x) = range (σ x + 1) := by
      ext t
      simp only [mem_filter, mem_range]
      have := hM x (mem_range.mp hx)
      omega
    rw [hs, card_range]
  rw [sum_congr rfl h, sum_comm]
  exact sum_congr rfl fun t _ => (card_filter _ _).symm

private theorem filter_lt_succ (N t : ℕ) (σ : ℕ → ℕ) :
    (range N).filter (fun x => σ x < t + 1) =
      (range N).filter (fun x => σ x < t) ∪ (range N).filter (fun x => σ x = t) := by
  ext x
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hx, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
  · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
    exacts [⟨hx, by omega⟩, ⟨hx, by omega⟩]

private theorem below_card (N p : ℕ) (σ : ℕ → ℕ)
    (hcap : ∀ t, ∑ x ∈ range N, (if σ x = t then 1 else 0) ≤ p) (t : ℕ) :
    ((range N).filter fun x => σ x < t).card ≤ p * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [filter_lt_succ]
    refine (card_union_le _ _).trans ?_
    have := hcap t
    rw [← card_filter] at this
    rw [Nat.mul_succ]
    omega

-- At most `p` unit jobs per time step: `N = p * T` jobs complete in total time at least
-- `p * (1 + ⋯ + T)`, and only when every step below `T` is full.
private theorem total_lower {N p T : ℕ} {σ : ℕ → ℕ} (hN : N = p * T)
    (hcap : ∀ t, ∑ x ∈ range N, (if σ x = t then 1 else 0) ≤ p) :
    p * (T * (T + 1) / 2) ≤ ∑ x ∈ range N, (σ x + 1) ∧
    (∑ x ∈ range N, (σ x + 1) ≤ p * (T * (T + 1) / 2) →
      (∀ x < N, σ x < T) ∧ ∀ t < T, ∑ x ∈ range N, (if σ x = t then 1 else 0) = p) := by
  set M := T + ∑ x ∈ range N, σ x + 1
  have hM : ∀ x < N, σ x < M := by
    intro x hx
    have := single_le_sum (f := σ) (fun _ _ => Nat.zero_le _) (mem_range.mpr hx)
    omega
  have hE (t : ℕ) : ((range N).filter fun x => t ≤ σ x).card =
      N - ((range N).filter fun x => σ x < t).card := by
    have := card_filter_add_card_filter_not (s := range N) (fun x => σ x < t)
    simp only [card_range, not_lt] at this
    omega
  have hTM : T ≤ M := by omega
  have hsplit := sum_range_add (fun t => ((range N).filter fun x => t ≤ σ x).card) T (M - T)
  rw [Nat.add_sub_cancel' hTM] at hsplit
  have hgauss : ∑ t ∈ range T, (N - p * t) = p * (T * (T + 1) / 2) := by
    have h2 : ∑ t ∈ range T, (N - p * t) = ∑ t ∈ range T, p * (T - 1 - t + 1) := by
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.mp ht
      rw [hN, ← Nat.mul_sub, show T - t = T - 1 - t + 1 by omega]
    rw [h2, ← mul_sum, sum_range_reflect (fun t => t + 1) T]
    congr 1
    have h := Finset.sum_range_id_mul_two (T + 1)
    rw [sum_range_succ', Nat.add_sub_cancel] at h
    simp only [add_zero] at h
    rw [show T * (T + 1) = (∑ t ∈ range T, (t + 1)) * 2 by rw [h]; ring]
    omega
  have hlow (t : ℕ) : N - p * t ≤ ((range N).filter fun x => t ≤ σ x).card := by
    rw [hE]
    have := below_card N p σ hcap t
    omega
  have hfirst : p * (T * (T + 1) / 2) ≤
      ∑ t ∈ range T, ((range N).filter fun x => t ≤ σ x).card := by
    rw [← hgauss]
    exact sum_le_sum fun t _ => hlow t
  rw [layer_cake N M σ hM]
  refine ⟨hfirst.trans (by rw [hsplit]; omega), fun hle => ?_⟩
  rw [hsplit] at hle
  have htail : ∑ t ∈ range (M - T), ((range N).filter fun x => T + t ≤ σ x).card = 0 := by
    omega
  have heq : ∀ t ∈ range T, ((range N).filter fun x => t ≤ σ x).card = N - p * t := by
    have hsum_eq : ∑ t ∈ range T, ((range N).filter fun x => t ≤ σ x).card =
        ∑ t ∈ range T, (N - p * t) := by omega
    exact fun t ht => ((sum_eq_sum_iff_of_le fun t _ => hlow t).mp hsum_eq.symm t ht).symm
  have hlate : ((range N).filter fun x => T ≤ σ x).card = 0 := by
    have hpos : 0 < M - T := by omega
    have := (sum_eq_zero_iff.mp htail) 0 (mem_range.mpr hpos)
    simpa using this
  have hall : ∀ x < N, σ x < T := by
    intro x hx
    by_contra hc
    have : x ∈ (range N).filter fun x => T ≤ σ x := mem_filter.mpr ⟨mem_range.mpr hx, by omega⟩
    rw [card_eq_zero.mp hlate] at this
    simp at this
  refine ⟨hall, fun t ht => ?_⟩
  have hb (u : ℕ) (hu : u ≤ T) : ((range N).filter fun x => σ x < u).card = p * u := by
    rcases Nat.lt_or_eq_of_le hu with hu | hu
    · have h1 := heq u (mem_range.mpr hu)
      have h2 := hE u
      have h3 := below_card N p σ hcap u
      have h4 : p * u ≤ N := by rw [hN]; exact Nat.mul_le_mul_left _ hu.le
      have h5 : ((range N).filter fun x => σ x < u).card ≤ N := by
        simpa using card_filter_le (range N) (fun x => σ x < u)
      omega
    · subst hu
      have : (range N).filter (fun x => σ x < u) = range N :=
        filter_true_of_mem fun x hx => hall x (mem_range.mp hx)
      rw [this, card_range, hN]
  have hsplit2 := filter_lt_succ N t σ
  have hdisj : Disjoint ((range N).filter fun x => σ x < t) ((range N).filter fun x => σ x = t) :=
    disjoint_filter.mpr fun x _ h1 h2 => by omega
  have := card_union_of_disjoint hdisj
  rw [← hsplit2, hb (t + 1) ht, hb t ht.le] at this
  rw [← card_filter]
  rw [Nat.mul_succ] at this
  omega

-- The cost of a schedule of `layout`, item by item.
private theorem cost_items (ls : List ℕ) (σ : ℕ → ℕ) :
    ∑ x ∈ range (jobsOf ls).length, (σ x + 1) * ((jobsOf ls).getD x (0, 0)).2 =
      ∑ r ∈ range ls.length, ∑ j ∈ range (ls.getD r 0),
        (σ (start ls r + j) + 1) * pat (ls.getD r 0) j := by
  rw [length_jobsOf, sum_items]
  refine sum_congr rfl fun r hr => sum_congr rfl fun j hj => ?_
  rw [getD_jobsOf ls (mem_range.mp hr) (mem_range.mp hj)]

-- Each item of length `ℓ ≥ 2` pays the completion times of its jobs plus its span.
private theorem cost_split (ls : List ℕ) (hls : ∀ ℓ ∈ ls, 2 ≤ ℓ) (σ : ℕ → ℕ) :
    ∑ x ∈ range (jobsOf ls).length, (σ x + 1) * ((jobsOf ls).getD x (0, 0)).2 +
        ∑ r ∈ range ls.length, (σ (start ls r) + 1) =
      ∑ x ∈ range ls.sum, (σ x + 1) +
        ∑ r ∈ range ls.length, (σ (start ls r + (ls.getD r 0 - 1)) + 1) := by
  rw [cost_items, sum_items, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.mp hr
  obtain ⟨m, hm⟩ : ∃ m, ls.getD r 0 = m + 2 := by
    have := hls _ (List.getElem_mem hr')
    rw [← List.getD_eq_getElem _ 0 hr'] at this
    exact ⟨ls.getD r 0 - 2, by omega⟩
  rw [hm, show m + 2 - 1 = m + 1 by omega]
  simpa using pat_sum (fun j => σ (start ls r + j) + 1) m

/-! ### Splitting an exact cover by intervals into rows -/

-- Intervals `[s r, s r + ℓ r)` for `r < n` that cover every step below `T` exactly `p` times
-- split into `p` rows, each covering every step below `T` exactly once.
private theorem rows {n p : ℕ} (hp : 0 < p) (s ℓ : ℕ → ℕ) (T : ℕ)
    (hcov : ∀ t < T, ((range n).filter fun r => s r ≤ t ∧ t < s r + ℓ r).card = p) :
    ∃ f : ℕ → ℕ, (∀ r, f r < p) ∧ ∀ t < T, ∀ q < p,
      ((range n).filter fun r => f r = q ∧ s r ≤ t ∧ t < s r + ℓ r).card = 1 := by
  classical
  induction T with
  | zero => exact ⟨fun _ => 0, fun _ => hp, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ T ih =>
    obtain ⟨f, hfp, hf⟩ := ih fun t ht => hcov t (by omega)
    let cont := (range n).filter fun r => s r < T ∧ T < s r + ℓ r
    let st := (range n).filter fun r => s r = T ∧ T < s r + ℓ r
    have hinj : Set.InjOn f cont := by
      intro r hr r' hr' he
      have hr := (mem_filter.mp hr)
      have hr' := (mem_filter.mp hr')
      have h1 := hf (T - 1) (by omega) (f r) (hfp r)
      rw [card_eq_one] at h1
      obtain ⟨a, ha⟩ := h1
      have m1 : r ∈ (range n).filter fun x => f x = f r ∧ s x ≤ T - 1 ∧ T - 1 < s x + ℓ x :=
        mem_filter.mpr ⟨hr.1, rfl, by omega, by omega⟩
      have m2 : r' ∈ (range n).filter fun x => f x = f r ∧ s x ≤ T - 1 ∧ T - 1 < s x + ℓ x :=
        mem_filter.mpr ⟨hr'.1, he.symm, by omega, by omega⟩
      rw [ha, mem_singleton] at m1 m2
      exact m1.trans m2.symm
    let used := cont.image f
    have hused : used ⊆ range p := by
      intro q hq
      obtain ⟨r, _, rfl⟩ := mem_image.mp hq
      exact mem_range.mpr (hfp r)
    have hsplit : (range n).filter (fun r => s r ≤ T ∧ T < s r + ℓ r) = cont ∪ st := by
      ext r
      simp only [cont, st, mem_filter, mem_union]
      constructor
      · rintro ⟨hr, h1, h2⟩
        rcases Nat.lt_or_eq_of_le h1 with h | h
        exacts [Or.inl ⟨hr, h, h2⟩, Or.inr ⟨hr, h, h2⟩]
      · rintro (⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩)
        exacts [⟨hr, h1.le, h2⟩, ⟨hr, h1.le, h2⟩]
    have hdisj : Disjoint cont st :=
      disjoint_filter.mpr fun r _ h1 h2 => by omega
    have hcard : cont.card + st.card = p := by
      rw [← card_union_of_disjoint hdisj, ← hsplit]
      exact hcov T (by omega)
    let free := range p \ used
    have hfree : st.card = free.card := by
      rw [card_sdiff_of_subset hused, card_range, card_image_of_injOn hinj]
      omega
    let g : st ≃ free := Finset.equivOfCardEq hfree
    let f' : ℕ → ℕ := fun r => if h : r ∈ st then (g ⟨r, h⟩).val else f r
    have hgfree (r : ℕ) (h : r ∈ st) : (g ⟨r, h⟩).val ∈ free := (g ⟨r, h⟩).property
    refine ⟨f', fun r => ?_, fun t ht q hq => ?_⟩
    · by_cases h : r ∈ st
      · simp only [f', h, dite_true]
        exact mem_range.mp (mem_sdiff.mp (hgfree r h)).1
      · simp only [f', h, dite_false]
        exact hfp r
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · rw [← hf t ht q hq]
      congr 1
      refine filter_congr fun r _ => ?_
      by_cases h : r ∈ st
      · have hs : s r = T := (mem_filter.mp h).2.1
        constructor <;> rintro ⟨_, h2, _⟩ <;> omega
      · simp only [f', h, dite_false]
    · rw [card_eq_one]
      by_cases hq' : q ∈ used
      · obtain ⟨r0, hr0, hfr0⟩ := mem_image.mp hq'
        have hr0' := mem_filter.mp hr0
        refine ⟨r0, ?_⟩
        ext r
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hr, hfr, h1, h2⟩
          by_cases h : r ∈ st
          · simp only [f', h, dite_true] at hfr
            have := mem_sdiff.mp (hgfree r h)
            rw [hfr] at this
            exact absurd hq' this.2
          · simp only [f', h, dite_false] at hfr
            have hrc : r ∈ cont := by
              have hm : r ∈ cont ∪ st := by
                rw [← hsplit]
                exact mem_filter.mpr ⟨hr, h1, h2⟩
              rcases mem_union.mp hm with h' | h'
              · exact h'
              · exact absurd h' h
            exact hinj hrc hr0 (hfr.trans hfr0.symm)
        · intro hr
          rw [hr]
          have hn : r0 ∉ st := fun h => absurd hdisj (not_disjoint_iff.mpr ⟨r0, hr0, h⟩)
          simp only [f', hn, dite_false]
          exact ⟨hr0'.1, hfr0, hr0'.2.1.le, hr0'.2.2⟩
      · have hqf : q ∈ free := mem_sdiff.mpr ⟨mem_range.mpr hq, hq'⟩
        let r0 := (g.symm ⟨q, hqf⟩).val
        have hr0 : r0 ∈ st := (g.symm ⟨q, hqf⟩).property
        have hgr0 : (g ⟨r0, hr0⟩).val = q := by
          simp [r0]
        have hr0' := mem_filter.mp hr0
        refine ⟨r0, ?_⟩
        ext r
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hr, hfr, h1, h2⟩
          by_cases h : r ∈ st
          · simp only [f', h, dite_true] at hfr
            have := g.injective (a₁ := ⟨r, h⟩) (a₂ := ⟨r0, hr0⟩)
              (Subtype.ext (hfr.trans hgr0.symm))
            exact congrArg Subtype.val this
          · simp only [f', h, dite_false] at hfr
            have hm : r ∈ cont ∪ st := by
              rw [← hsplit]
              exact mem_filter.mpr ⟨hr, h1, h2⟩
            rcases mem_union.mp hm with h' | h'
            · exact absurd (mem_image.mpr ⟨r, h', hfr⟩) hq'
            · exact absurd h' h
        · intro hr
          rw [hr]
          simp only [f', hr0, dite_true]
          exact ⟨hr0'.1, hgr0, hr0'.2.1.le, hr0'.2.2⟩

/-! ### Exact 4-bin packing as rows of contiguous chains -/

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal (ExactFourBin)
open MetaMathlibExt.BitstringEncoding (bitEncode delimit)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

-- Every item is lengthened by `big p B`, which forces exactly four items per row.
private def big (p B : ℕ) : ℕ := p * B + B + 1

private def lens (p B : ℕ) (as : List ℕ) : List ℕ := as.map (· + big p B)

private def horizon (p B : ℕ) : ℕ := B + 4 * big p B

private def bound (p B : ℕ) (as : List ℕ) : ℕ :=
  p * (horizon p B * (horizon p B + 1) / 2) + ((lens p B as).sum - as.length)

private def binInst (p B : ℕ) (as : List ℕ) : Inst := layout p (bound p B as) (lens p B as)

private theorem lens_getD (p B : ℕ) (as : List ℕ) (r : ℕ) (hr : r < as.length) :
    (lens p B as).getD r 0 = as.getD r 0 + big p B := by
  rw [List.getD_eq_getElem _ _ (by simpa [lens] using hr), List.getD_eq_getElem _ _ hr]
  simp [lens]

private theorem sum_lens (p B : ℕ) (as : List ℕ) :
    (lens p B as).sum = as.sum + as.length * big p B := by
  induction as with
  | nil => simp [lens]
  | cons a as ih =>
    simp only [lens, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    ring

private theorem binInst_wellFormed (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) : WellFormed (binInst p B as) := by
  refine wellFormed_of_labelled (labelled_layout _ _ _) (unit_jobsOf _) (by change 0 < p; omega) ?_
  change p < (jobsOf (lens p B as)).length
  rw [length_jobsOf, sum_lens, hlen]
  have : 1 ≤ big p B := by unfold big; omega
  have : 4 * p ≤ 4 * p * big p B := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem sum_getD (as : List ℕ) : ∑ r ∈ range as.length, as.getD r 0 = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

private theorem sum_getD_sub_one (ls : List ℕ) (h : ∀ ℓ ∈ ls, 1 ≤ ℓ) :
    ∑ r ∈ range ls.length, (ls.getD r 0 - 1) = ls.sum - ls.length := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih fun ℓ hℓ => h ℓ (List.mem_cons_of_mem _ hℓ)]
    have ha := h a List.mem_cons_self
    have hs : ls.length ≤ ls.sum := by
      have := List.length_le_sum_of_one_le ls fun ℓ hℓ => h ℓ (List.mem_cons_of_mem _ hℓ)
      exact this
    omega

private theorem inner_count (s ℓ t : ℕ) :
    ∑ j ∈ range ℓ, (if s + j = t then 1 else 0) = if s ≤ t ∧ t < s + ℓ then 1 else 0 := by
  rw [← card_filter]
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨t - s, ?_⟩
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj
    have := mem_range.mp hj
    omega

-- With contiguous items, the jobs run at a step are the items covering it.
private theorem count_slot (ls : List ℕ) (σ s : ℕ → ℕ)
    (hσ : ∀ r < ls.length, ∀ j < ls.getD r 0, σ (start ls r + j) = s r + j) (t : ℕ) :
    ∑ x ∈ range ls.sum, (if σ x = t then 1 else 0) =
      ((range ls.length).filter fun r => s r ≤ t ∧ t < s r + ls.getD r 0).card := by
  rw [sum_items, card_filter]
  refine sum_congr rfl fun r hr => ?_
  rw [← inner_count (s r) (ls.getD r 0) t]
  refine sum_congr rfl fun j hj => ?_
  rw [hσ r (mem_range.mp hr) j (mem_range.mp hj)]

private theorem start_lt_sum (ls : List ℕ) {r j : ℕ} (hr : r < ls.length)
    (hj : j < ls.getD r 0) : start ls r + j < ls.sum := by
  have h1 := start_add_getD ls hr
  have h2 : start ls (r + 1) ≤ start ls ls.length := start_mono ls hr
  have h3 : start ls ls.length = ls.sum := by simp [start]
  omega

private theorem card_interval (T s ℓ : ℕ) (h : s + ℓ ≤ T) :
    ((range T).filter fun t => s ≤ t ∧ t < s + ℓ).card = ℓ := by
  have : (range T).filter (fun t => s ≤ t ∧ t < s + ℓ) = Ico s (s + ℓ) := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, Nat.card_Ico]
  omega

-- A row covering every step below `T` exactly once has total length `T`.
private theorem row_sum {T : ℕ} (s ℓ : ℕ → ℕ) (C : Finset ℕ)
    (hend : ∀ r ∈ C, s r + ℓ r ≤ T)
    (hone : ∀ t < T, (C.filter fun r => s r ≤ t ∧ t < s r + ℓ r).card = 1) :
    ∑ r ∈ C, ℓ r = T := by
  have h1 : ∑ r ∈ C, ℓ r = ∑ r ∈ C, ∑ t ∈ range T, (if s r ≤ t ∧ t < s r + ℓ r then 1 else 0) := by
    refine sum_congr rfl fun r hr => ?_
    rw [← card_filter, card_interval T (s r) (ℓ r) (hend r hr)]
  rw [h1, sum_comm]
  have h2 : ∀ t ∈ range T, ∑ r ∈ C, (if s r ≤ t ∧ t < s r + ℓ r then 1 else 0) = 1 := by
    intro t ht
    rw [← card_filter]
    exact hone t (mem_range.mp ht)
  rw [sum_congr rfl h2]
  simp

-- Four items of lengths `a + big p B` fill a row of length `horizon p B` only if their
-- sizes `a` sum to `B`.
private theorem four_items {p B : ℕ} {as : List ℕ} (hsum : as.sum = p * B) (C : Finset ℕ)
    (hC : C ⊆ range as.length)
    (hrow : ∑ r ∈ C, (as.getD r 0 + big p B) = horizon p B) :
    C.card = 4 ∧ ∑ r ∈ C, as.getD r 0 = B := by
  have hsub : ∑ r ∈ C, as.getD r 0 ≤ as.sum := by
    rw [← sum_getD]
    exact sum_le_sum_of_subset hC
  rw [sum_add_distrib, sum_const, smul_eq_mul, horizon] at hrow
  have hB : p * B + B + 1 = big p B := rfl
  rcases lt_trichotomy C.card 4 with h | h | h
  · have : C.card * big p B ≤ 3 * big p B := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [h] at hrow
    exact ⟨h, by omega⟩
  · have : 5 * big p B ≤ C.card * big p B := Nat.mul_le_mul_right _ (by omega)
    omega

-- A schedule meeting the bound packs the items into rows: an exact 4-bin packing.
private theorem bins_of_feasible {p B : ℕ} {as : List ℕ} (hp : 1 ≤ p) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) (hpos : ∀ a ∈ as, 1 ≤ a)
    (hf : TwoProcessorTreePrecedenceCompletionTimeFeasible (binInst p B as)) :
    ExactFourBin p B as := by
  classical
  set ls := lens p B as with hls
  set T := horizon p B with hT
  have hbig : 1 ≤ big p B := by unfold big; omega
  have hls2 : ∀ ℓ ∈ ls, 2 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hℓ
    have := hpos a ha
    omega
  have hlenl : ls.length = as.length := by simp [ls, lens]
  have hN : ls.sum = p * T := by
    rw [hls, sum_lens, hsum, hlen, hT, horizon]
    ring
  obtain ⟨σ, hcap, hprec, hK⟩ :=
    (feasible_iff_of_labelled (labelled_layout p (bound p B as) ls) (unit_jobsOf _)).mp hf
  change ∀ t, ∑ x ∈ range (jobsOf ls).length, (if σ x = t then 1 else 0) ≤ p at hcap
  change ∀ x y, x < y → y < (jobsOf ls).length → itemOf ls x = itemOf ls y → σ x < σ y at hprec
  change ∑ x ∈ range (jobsOf ls).length, (σ x + 1) * ((jobsOf ls).getD x (0, 0)).2 ≤
    bound p B as at hK
  rw [length_jobsOf] at hcap hprec
  have hmono (r : ℕ) (hr : r < ls.length) (i j : ℕ) (hij : i < j) (hj : j < ls.getD r 0) :
      σ (start ls r + i) < σ (start ls r + j) :=
    hprec _ _ (by omega) (start_lt_sum ls hr hj)
      (by rw [itemOf_eq ls hr (hij.trans hj), itemOf_eq ls hr hj])
  have hspread (r : ℕ) (hr : r < ls.length) := chain_spread (hmono r hr)
  have hsplit := cost_split ls hls2 σ
  have hD := sum_getD_sub_one ls fun ℓ hℓ => by have := hls2 ℓ hℓ; omega
  have hlast : ∑ r ∈ range ls.length, (σ (start ls r) + 1 + (ls.getD r 0 - 1)) ≤
      ∑ r ∈ range ls.length, (σ (start ls r + (ls.getD r 0 - 1)) + 1) := by
    refine sum_le_sum fun r hr => ?_
    have hr' := mem_range.mp hr
    have h2 : 2 ≤ ls.getD r 0 := by
      have := hls2 _ (List.getElem_mem (by simpa using hr'))
      rwa [← List.getD_eq_getElem _ 0] at this
    have := hspread r hr' (ls.getD r 0 - 1) (by omega)
    omega
  rw [sum_add_distrib, hD] at hlast
  obtain ⟨hlow, htight⟩ := total_lower hN hcap
  have hbound : bound p B as = p * (T * (T + 1) / 2) + (ls.sum - ls.length) := by
    rw [bound, ← hlenl]
  rw [hbound] at hK
  obtain ⟨hlt, hfull⟩ := htight (by omega)
  have hlast_eq : ∑ r ∈ range ls.length, (σ (start ls r) + 1 + (ls.getD r 0 - 1)) =
      ∑ r ∈ range ls.length, (σ (start ls r + (ls.getD r 0 - 1)) + 1) := by
    rw [sum_add_distrib, hD]
    omega
  have hterm := (sum_eq_sum_iff_of_le fun r hr => by
    have hr' := mem_range.mp hr
    have h2 : 2 ≤ ls.getD r 0 := by
      have := hls2 _ (List.getElem_mem (by simpa using hr'))
      rwa [← List.getD_eq_getElem _ 0] at this
    have := hspread r hr' (ls.getD r 0 - 1) (by omega)
    omega).mp hlast_eq
  -- Every item runs on consecutive steps.
  have hcontig (r : ℕ) (hr : r < ls.length) (j : ℕ) (hj : j < ls.getD r 0) :
      σ (start ls r + j) = σ (start ls r) + j := by
    have hlo := hspread r hr j hj
    have hup := chain_spread (σ := σ) (o := start ls r + j) (ℓ := ls.getD r 0 - j)
      (fun i k hik hk => by
        have := hmono r hr (j + i) (j + k) (by omega) (by omega)
        simpa [Nat.add_assoc] using this) (ls.getD r 0 - 1 - j) (by omega)
    have he := hterm r (mem_range.mpr hr)
    rw [Nat.add_assoc, show j + (ls.getD r 0 - 1 - j) = ls.getD r 0 - 1 by omega] at hup
    omega
  let st := fun r => σ (start ls r)
  have hcov : ∀ t < T,
      ((range ls.length).filter fun r => st r ≤ t ∧ t < st r + ls.getD r 0).card = p := by
    intro t ht
    rw [← count_slot ls σ st hcontig t]
    exact hfull t ht
  obtain ⟨f, hfp, hrow⟩ := rows (by omega) st (fun r => ls.getD r 0) T hcov
  have hend (r : ℕ) (hr : r < ls.length) : st r + ls.getD r 0 ≤ T := by
    have h2 : 2 ≤ ls.getD r 0 := by
      have := hls2 _ (List.getElem_mem (by simpa using hr))
      rwa [← List.getD_eq_getElem _ 0] at this
    have := hlt _ (start_lt_sum ls hr (show ls.getD r 0 - 1 < ls.getD r 0 by omega))
    rw [hcontig r hr _ (by omega)] at this
    change σ (start ls r) + ls.getD r 0 ≤ T
    omega
  have hclass (q : ℕ) (hq : q < p) :
      ((range as.length).filter fun r => f r = q).card = 4 ∧
        ∑ r ∈ (range as.length).filter (fun r => f r = q), as.getD r 0 = B := by
    apply four_items hsum _ (filter_subset _ _)
    have hrs := row_sum st (fun r => ls.getD r 0) ((range ls.length).filter fun r => f r = q)
      (fun r hr => hend r (mem_range.mp (mem_filter.mp hr).1)) (fun t ht => by
        rw [filter_filter]
        exact hrow t ht q hq)
    rw [hlenl] at hrs
    rw [show horizon p B = T from rfl, ← hrs]
    refine sum_congr rfl fun r hr => ?_
    rw [lens_getD p B as r (mem_range.mp (mem_filter.mp hr).1)]
  refine ⟨fun i => ⟨f i, hfp i⟩, fun q => ?_, fun q => ?_⟩
  · rw [card_filter]
    have := (hclass q q.isLt).1
    rw [card_filter] at this
    rw [← this, ← Fin.sum_univ_eq_sum_range (fun r => if f r = q.val then 1 else 0)]
    refine sum_congr rfl fun i _ => ?_
    simp [Fin.ext_iff]
  · have := (hclass q q.isLt).2
    rw [sum_filter] at this
    rw [sum_filter, ← this, ← Fin.sum_univ_eq_sum_range (fun r => if f r = q.val then
      as.getD r 0 else 0)]
    refine sum_congr rfl fun i _ => ?_
    simp [Fin.ext_iff]

private theorem gauss (T : ℕ) : ∑ t ∈ range T, (t + 1) = T * (T + 1) / 2 := by
  have h := Finset.sum_range_id_mul_two (T + 1)
  rw [sum_range_succ', Nat.add_sub_cancel] at h
  simp only [add_zero] at h
  rw [show T * (T + 1) = (∑ t ∈ range T, (t + 1)) * 2 by rw [h]; ring]
  omega

private theorem total_eq {N p T : ℕ} {σ : ℕ → ℕ} (hlt : ∀ x < N, σ x < T)
    (hfull : ∀ t < T, ∑ x ∈ range N, (if σ x = t then 1 else 0) = p) :
    ∑ x ∈ range N, (σ x + 1) = p * (T * (T + 1) / 2) := by
  rw [← sum_fiberwise_of_maps_to (g := σ) (t := range T)
    (fun x hx => mem_range.mpr (hlt x (mem_range.mp hx)))]
  have h (t : ℕ) (ht : t ∈ range T) :
      ∑ x ∈ (range N).filter (fun x => σ x = t), (σ x + 1) = p * (t + 1) := by
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, smul_eq_mul,
      card_filter, hfull t (mem_range.mp ht)]
  rw [sum_congr rfl h, ← mul_sum, gauss]

-- An exact 4-bin packing gives a schedule meeting the bound: each bin becomes a row.
private theorem feasible_of_bins {p B : ℕ} {as : List ℕ} (hp : 1 ≤ p) (hlen : as.length = 4 * p)
    (hpos : ∀ a ∈ as, 1 ≤ a) (hb : ExactFourBin p B as) :
    TwoProcessorTreePrecedenceCompletionTimeFeasible (binInst p B as) := by
  classical
  obtain ⟨bin, hcard, hbsum⟩ := hb
  set ls := lens p B as with hls
  set T := horizon p B with hT
  have hbig : 1 ≤ big p B := by unfold big; omega
  have hls2 : ∀ ℓ ∈ ls, 2 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hℓ
    have := hpos a ha
    omega
  have hlenl : ls.length = as.length := by simp [ls, lens]
  let q : ℕ → ℕ := fun r => if h : r < as.length then (bin ⟨r, h⟩).val else 0
  have hq (r : ℕ) : q r < p := by
    by_cases h : r < as.length
    · simp only [q, h, dite_true]; exact (bin _).isLt
    · simp only [q, h, dite_false]; omega
  let ℓ : ℕ → ℕ := fun r => ls.getD r 0
  let st : ℕ → ℕ := fun r => ∑ r' ∈ range r, if q r' = q r then ℓ r' else 0
  -- The items of each bin fill a row of length `T`.
  have hfin (c : ℕ) (hc : c < p) (g : ℕ → ℕ) :
      ∑ r ∈ range as.length, (if q r = c then g r else 0) =
        ∑ i : Fin as.length, (if bin i = ⟨c, hc⟩ then g i else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => if q r = c then g r else 0)]
    refine sum_congr rfl fun i _ => ?_
    simp [q, i.isLt, Fin.ext_iff]
  have hrowsum (c : ℕ) (hc : c < p) :
      ∑ r ∈ (range as.length).filter (fun r => q r = c), ℓ r = T := by
    have h1 := hbsum ⟨c, hc⟩
    have h2 := hcard ⟨c, hc⟩
    rw [sum_filter] at h1
    rw [card_filter] at h2
    have e1 : ∑ r ∈ (range as.length).filter (fun r => q r = c), ℓ r =
        ∑ r ∈ (range as.length).filter (fun r => q r = c), (as.getD r 0 + big p B) :=
      sum_congr rfl fun r hr => lens_getD p B as r (mem_range.mp (mem_filter.mp hr).1)
    rw [e1, sum_add_distrib, sum_const, smul_eq_mul, sum_filter, card_filter, hfin c hc,
      hfin c hc]
    have e2 : ∑ i : Fin as.length, (if bin i = ⟨c, hc⟩ then as.getD i 0 else 0) = B := by
      rw [← h1]
      refine sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem _ _ i.isLt]
      rfl
    rw [e2, h2, hT, horizon]
  have hstep (r : ℕ) : ∑ r' ∈ range (r + 1), (if q r' = q r then ℓ r' else 0) = st r + ℓ r := by
    rw [sum_range_succ]
    simp [st]
  have hend (r : ℕ) (hr : r < as.length) : st r + ℓ r ≤ T := by
    rw [← hstep, ← hrowsum (q r) (hq r), sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega)) fun _ _ _ => Nat.zero_le _
  have hdisj (r r' : ℕ) (hrr : r < r') (he : q r = q r') : st r + ℓ r ≤ st r' := by
    rw [← hstep]
    change _ ≤ ∑ r'' ∈ range r', if q r'' = q r' then ℓ r'' else 0
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega)) fun _ _ _ => Nat.zero_le _
  -- Each bin covers every step below `T` exactly once.
  have hone (c : ℕ) (hc : c < p) (t : ℕ) (ht : t < T) :
      ((range as.length).filter fun r => q r = c ∧ st r ≤ t ∧ t < st r + ℓ r).card = 1 := by
    let C := (range as.length).filter fun r => q r = c
    have hle (t : ℕ) : (C.filter fun r => st r ≤ t ∧ t < st r + ℓ r).card ≤ 1 := by
      rw [card_le_one]
      intro r hr r' hr'
      obtain ⟨hrC, h1, h2⟩ := mem_filter.mp hr
      obtain ⟨hr'C, h1', h2'⟩ := mem_filter.mp hr'
      have hqr := (mem_filter.mp hrC).2
      have hqr' := (mem_filter.mp hr'C).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hdisj r r' h (hqr.trans hqr'.symm)
        omega
      · have := hdisj r' r h (hqr'.trans hqr.symm)
        omega
    have htot : ∑ t ∈ range T, (C.filter fun r => st r ≤ t ∧ t < st r + ℓ r).card = T := by
      have e : ∑ t ∈ range T, (C.filter fun r => st r ≤ t ∧ t < st r + ℓ r).card =
          ∑ r ∈ C, ((range T).filter fun t => st r ≤ t ∧ t < st r + ℓ r).card := by
        simp only [card_filter]
        exact sum_comm
      rw [e]
      refine (sum_congr rfl fun r hr => ?_).trans (hrowsum c hc)
      exact card_interval T (st r) (ℓ r) (hend r (mem_range.mp (mem_filter.mp hr).1))
    have heq := (sum_eq_sum_iff_of_le (f := fun t => (C.filter fun r =>
      st r ≤ t ∧ t < st r + ℓ r).card) (g := fun _ => 1) fun t _ => hle t).mp
      (by rw [htot]; simp) t (mem_range.mpr ht)
    rw [← heq, filter_filter]
  let σ : ℕ → ℕ := fun x => st (itemOf ls x) + (x - start ls (itemOf ls x))
  have hσ (r : ℕ) (hr : r < ls.length) (j : ℕ) (hj : j < ls.getD r 0) :
      σ (start ls r + j) = st r + j := by
    simp only [σ, itemOf_eq ls hr hj]
    omega
  have hcount (t : ℕ) : ∑ x ∈ range ls.sum, (if σ x = t then 1 else 0) =
      ∑ c ∈ range p,
        ((range as.length).filter fun r => q r = c ∧ st r ≤ t ∧ t < st r + ℓ r).card := by
    rw [count_slot ls σ st hσ t, hlenl, card_eq_sum_card_fiberwise (f := q) (t := range p)
      (fun r _ => mem_range.mpr (hq r))]
    refine sum_congr rfl fun c _ => ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun r _ => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  have hfull (t : ℕ) (ht : t < T) : ∑ x ∈ range ls.sum, (if σ x = t then 1 else 0) = p := by
    rw [hcount, sum_congr rfl fun c hc => hone c (mem_range.mp hc) t ht]
    simp
  have hcap (t : ℕ) : ∑ x ∈ range ls.sum, (if σ x = t then 1 else 0) ≤ p := by
    by_cases ht : t < T
    · exact (hfull t ht).le
    · rw [hcount]
      refine (sum_le_sum fun c _ => (?_ : _ ≤ 0)).trans (by simp)
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      rintro r hr ⟨-, -, h⟩
      have := hend r (mem_range.mp hr)
      omega
  have hlt (x : ℕ) (hx : x < ls.sum) : σ x < T := by
    obtain ⟨r, hr, j, hj, rfl⟩ := decompose ls hx
    rw [hσ r hr j hj]
    have := hend r (by omega)
    change j < ℓ r at hj
    omega
  refine (feasible_iff_of_labelled (labelled_layout p (bound p B as) ls) (unit_jobsOf _)).mpr
    ⟨σ, ?_, ?_, ?_⟩
  · change ∀ t, ∑ x ∈ range (jobsOf ls).length, (if σ x = t then 1 else 0) ≤ p
    rw [length_jobsOf]
    exact hcap
  · change ∀ x y, x < y → y < (jobsOf ls).length → itemOf ls x = itemOf ls y → σ x < σ y
    rw [length_jobsOf]
    intro x y hxy hy he
    obtain ⟨r, hr, i, hi, rfl⟩ := decompose ls (hxy.trans hy)
    obtain ⟨r', hr', j, hj, rfl⟩ := decompose ls hy
    rw [itemOf_eq ls hr hi, itemOf_eq ls hr' hj] at he
    subst he
    rw [hσ r hr i hi, hσ r hr j hj]
    omega
  · change ∑ x ∈ range (jobsOf ls).length, (σ x + 1) * ((jobsOf ls).getD x (0, 0)).2 ≤
      bound p B as
    have hsplit := cost_split ls hls2 σ
    have hD := sum_getD_sub_one ls fun ℓ hℓ => by have := hls2 ℓ hℓ; omega
    have hlast : ∑ r ∈ range ls.length, (σ (start ls r + (ls.getD r 0 - 1)) + 1) =
        ∑ r ∈ range ls.length, (σ (start ls r) + 1) + (ls.sum - ls.length) := by
      rw [← hD, ← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      have hr' := mem_range.mp hr
      have h2 : 2 ≤ ls.getD r 0 := by
        have := hls2 _ (List.getElem_mem (by simpa using hr'))
        rwa [← List.getD_eq_getElem _ 0] at this
      rw [hσ r hr' _ (by omega), show σ (start ls r) = st r by
        simpa using hσ r hr' 0 (by omega)]
      omega
    rw [hlast, total_eq hlt hfull] at hsplit
    rw [bound, ← hlenl, ← hT, ← hls]
    omega

private theorem binInst_feasible_iff {p B : ℕ} {as : List ℕ} (hp : 1 ≤ p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) (hpos : ∀ a ∈ as, 1 ≤ a) :
    TwoProcessorTreePrecedenceCompletionTimeFeasible (binInst p B as) ↔ ExactFourBin p B as :=
  ⟨bins_of_feasible hp hlen hsum hpos, feasible_of_bins hp hlen hpos⟩

/-! ### Unary counts -/

open Cslib.Complexity.PolynomialEncoding (PolyCount polyFlatMapRange polyCountIterate)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend polyDelimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame polyFirstFrame
  polyAfterFrame firstFrame_delimit afterFrame_delimit polyTail polyIte)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private abbrev Bits := List Bool

/-! ### Unary counts -/

private theorem count_sub {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x - b x) := by
  have h := polyCountIterate polyTail (fun u => by simp) hb ha
  simpa [PolyCount, List.tail_iterate, List.drop_replicate] using h

private def halfStep (s b : Bool) : Bool × Bits := if s then (false, [b]) else (true, [])

private theorem scan_half (s : Bool) (a : ℕ) :
    scan halfStep (fun _ => []) s (List.replicate a false) =
      List.replicate ((a + s.toNat) / 2) false := by
  induction a generalizing s with
  | zero => cases s <;> rfl
  | succ a ih =>
    rw [List.replicate_succ]
    cases s
    · simp only [scan, halfStep, Bool.false_eq_true, ite_false, List.nil_append, ih]
      simp
    · simp only [scan, halfStep, ite_true, ih, List.singleton_append, ← List.replicate_succ]
      congr 1
      simp
      omega

private theorem count_half {a : Bits → ℕ} (ha : PolyCount a) : PolyCount (fun x => a x / 2) := by
  unfold PolyCount at *
  have h := ha.comp (polyScan halfStep (fun _ => []) false)
  convert h using 2 with x
  simp [Function.comp_apply, scan_half]

private theorem count_ite {c : Bits → Bool} {a b : Bits → ℕ} (hc : IsPolyTime c)
    (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => if c x then a x else b x) := by
  unfold PolyCount at *
  convert polyIte hc ha hb using 2 with x
  split <;> simp_all

private theorem count_shift {a : Bits → ℕ} (ha : PolyCount a) :
    PolyCount (fun s => a (afterFrame s)) := by
  unfold PolyCount at *
  exact polyAfterFrame.comp ha

private theorem count_index : PolyCount (fun s => (firstFrame s).length) :=
  PolyCount.length polyFirstFrame

-- A unary run `1^v 0`.
private def flipStep (_ : Unit) (_ : Bool) : Unit × Bits := ((), [true])

private theorem polyRun {v : Bits → ℕ} (hv : PolyCount v) :
    IsPolyTime (fun x => List.replicate (v x) true ++ [false]) := by
  unfold PolyCount at hv
  have h := hv.comp (polyScan flipStep (fun _ => []) ())
  have e (l : Bits) : scan flipStep (fun _ => []) () l = List.replicate l.length true := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, flipStep, ih, List.replicate_succ]
  refine polyAppend ?_ (polyConst [false])
  convert h using 2 with x
  simp [Function.comp_apply, e]

/-! ### Reading a stream of unary runs -/

-- The lengths `ls` as unary runs `1^ℓ 0`.
private def runs (ls : List ℕ) : Bits := ls.flatMap fun ℓ => List.replicate ℓ true ++ [false]

private theorem runs_cons (ℓ : ℕ) (ls : List ℕ) :
    runs (ℓ :: ls) = List.replicate ℓ true ++ false :: runs ls := by
  simp [runs]

private theorem scan_trues {Q : Type} (step : Q → Bool → Q × Bits) (fin : Q → Bits) (q : Q)
    (hq : step q true = (q, [])) (k : ℕ) (r : Bits) :
    scan step fin q (List.replicate k true ++ r) = scan step fin q r := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, scan, hq, ih]

private def falseStep (_ : Unit) (b : Bool) : Unit × Bits := ((), if b then [] else [false])

private theorem scan_falses (ls : List ℕ) :
    scan falseStep (fun _ => []) () (runs ls) = List.replicate ls.length false := by
  induction ls with
  | nil => rfl
  | cons ℓ ls ih =>
    rw [runs_cons, scan_trues _ _ _ (by simp [falseStep])]
    simp [scan, falseStep, ih, List.replicate_succ]

private def oneStep (_ : Unit) (b : Bool) : Unit × Bits := ((), if b then [false] else [])

private theorem scan_ones (ls : List ℕ) :
    scan oneStep (fun _ => []) () (runs ls) = List.replicate ls.sum false := by
  induction ls with
  | nil => rfl
  | cons ℓ ls ih =>
    rw [runs_cons]
    have h (k : ℕ) (r : Bits) : scan oneStep (fun _ => []) () (List.replicate k true ++ r) =
        List.replicate k false ++ scan oneStep (fun _ => []) () r := by
      induction k with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, scan, oneStep, ihk]
    rw [h]
    simp only [scan, oneStep, Bool.false_eq_true, ite_false, List.nil_append, ih, List.sum_cons]
    rw [List.replicate_add]

-- Drop the first run.
private def dropStep (s b : Bool) : Bool × Bits := if s then (b, []) else (false, [b])

private def dropRun : Bits → Bits := scan dropStep (fun _ => []) true

private theorem scan_dropStep_false (r : Bits) : scan dropStep (fun _ => []) false r = r := by
  induction r with
  | nil => rfl
  | cons b r ih => simp [scan, dropStep, ih]

private theorem dropRun_runs (ℓ : ℕ) (ls : List ℕ) : dropRun (runs (ℓ :: ls)) = runs ls := by
  rw [runs_cons, dropRun, scan_trues _ _ _ (by simp [dropStep])]
  simp [scan, dropStep, scan_dropStep_false]

private theorem dropRun_iter (ls : List ℕ) (r : ℕ) : dropRun^[r] (runs ls) = runs (ls.drop r) := by
  induction r generalizing ls with
  | zero => rfl
  | succ r ih =>
    cases ls with
    | nil =>
      rw [Function.iterate_succ_apply]
      have : dropRun (runs []) = runs [] := rfl
      rw [this, ih]
      simp
    | cons ℓ ls => rw [Function.iterate_succ_apply, dropRun_runs, ih]; rfl

private theorem dropRun_length (u : Bits) : (dropRun u).length ≤ u.length := by
  have h (s : Bool) (u : Bits) : (scan dropStep (fun _ => []) s u).length ≤ u.length := by
    induction u generalizing s with
    | nil => simp [scan]
    | cons b u ih =>
      cases s <;> simp only [scan, dropStep, Bool.false_eq_true, ite_false, ite_true,
        List.length_append, List.length_cons, List.length_nil] <;> have := ih b <;>
        have := ih false <;> omega
  exact h true u

-- The length of the first run, in unary.
private def leadStep (s b : Bool) : Bool × Bits :=
  if s then (if b then (true, [false]) else (false, [])) else (false, [])

private def lead : Bits → Bits := scan leadStep (fun _ => []) true

private theorem lead_runs (ls : List ℕ) : lead (runs ls) = List.replicate (ls.headD 0) false := by
  have hf (r : Bits) : scan leadStep (fun _ => []) false r = [] := by
    induction r with
    | nil => rfl
    | cons b r ih => simp [scan, leadStep, ih]
  cases ls with
  | nil => rfl
  | cons ℓ ls =>
    rw [runs_cons, lead]
    have h (k : ℕ) (r : Bits) : scan leadStep (fun _ => []) true (List.replicate k true ++
        false :: r) = List.replicate k false := by
      induction k with
      | zero => simp [scan, leadStep, hf]
      | succ k ih => simp [List.replicate_succ, scan, leadStep, ih]
    rw [h]
    rfl

private theorem headD_drop (ls : List ℕ) (r : ℕ) : (ls.drop r).headD 0 = ls.getD r 0 := by
  induction r generalizing ls with
  | zero => cases ls <;> rfl
  | succ r ih => cases ls with
    | nil => rfl
    | cons ℓ ls => simp

private theorem sum_drop (ls : List ℕ) (r : ℕ) : ls.sum - (ls.drop r).sum = (ls.take r).sum := by
  have := congrArg List.sum (List.take_append_drop r ls)
  rw [List.sum_append] at this
  omega

private theorem polyDropRun : IsPolyTime dropRun := polyScan _ _ _

private theorem polyLead : IsPolyTime lead := polyScan _ _ _

-- The length of run `I s` of the stream `X s`.
private theorem count_runLength {X : Bits → Bits} {I : Bits → ℕ} (hX : IsPolyTime X)
    (hI : PolyCount I) : PolyCount (fun s => (lead (dropRun^[I s] (X s))).length) := by
  have h := polyCountIterate polyDropRun dropRun_length hI hX
  exact PolyCount.length (h.comp polyLead)

-- The number of `1`s of the stream `X s` before run `I s`.
private theorem count_runStart {X : Bits → Bits} {I : Bits → ℕ} (hX : IsPolyTime X)
    (hI : PolyCount I) :
    PolyCount (fun s => (scan oneStep (fun _ => []) () (X s)).length -
      (scan oneStep (fun _ => []) () (dropRun^[I s] (X s))).length) := by
  have h := polyCountIterate polyDropRun dropRun_length hI hX
  exact count_sub (PolyCount.length (hX.comp (polyScan _ _ _)))
    (PolyCount.length (h.comp (polyScan _ _ _)))


/-! ### Writing the instance from its stream of chain lengths -/

-- The code of the unit job of weight `w`.
private def jobCode (w : ℕ) : Bits := delimit (bitEncode ((1, w) : ℕ × ℕ))

-- `none` at the start of a run, `some false` after its first bit, `some true` after more.
private def jobStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (some false, [])
  | none, false => (none, [])
  | some false, true => (some true, jobCode 0)
  | some false, false => (none, jobCode 0)
  | some true, true => (some true, jobCode 1)
  | some true, false => (none, jobCode 2)

private def jobsGen : Bits → Bits := scan jobStep (fun _ => []) none

private theorem flatMap_const_range (m : ℕ) (c : Bits) :
    (List.range m).flatMap (fun _ => c) = (List.replicate m c).flatten := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; simp

private theorem jobsGen_run (ℓ : ℕ) (r : Bits) :
    scan jobStep (fun _ => []) none (List.replicate ℓ true ++ false :: r) =
      ((List.range ℓ).flatMap fun j => jobCode (pat ℓ j)) ++ jobsGen r := by
  have hmore (k : ℕ) :
      scan jobStep (fun _ => []) (some true) (List.replicate k true ++ false :: r) =
        (List.replicate k (jobCode 1)).flatten ++ jobCode 2 ++ jobsGen r := by
    induction k with
    | zero => simp [scan, jobStep, jobsGen]
    | succ k ih => simp [List.replicate_succ, scan, jobStep, ih, List.append_assoc]
  match ℓ with
  | 0 => simp [scan, jobStep, jobsGen]
  | 1 => simp [scan, jobStep, jobsGen, pat]
  | m + 2 =>
    rw [List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, scan, jobStep]
    rw [hmore m, List.range_succ, List.range_succ_eq_map, List.flatMap_append,
      List.flatMap_cons, List.flatMap_map]
    have hmid : ((List.range m).flatMap fun j => jobCode (pat (m + 2) (j + 1))) =
        (List.replicate m (jobCode 1)).flatten := by
      rw [List.flatMap_congr (g := fun _ => jobCode 1) (fun j hj => by
          have hne : j ≠ m := by have := List.mem_range.mp hj; omega
          simp [pat, hne])]
      exact flatMap_const_range m (jobCode 1)
    rw [hmid]
    simp [pat, List.append_assoc]

private theorem jobsGen_runs (ls : List ℕ) : jobsGen (runs ls) = bitEncode (jobsOf ls) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  induction ls with
  | nil => rfl
  | cons ℓ ls ih =>
    rw [runs_cons]
    change scan jobStep (fun _ => []) none _ = _
    rw [jobsGen_run, ih]
    simp [jobsOf, List.flatMap_append, List.flatMap_map, jobCode]

private theorem polyJobsGen : IsPolyTime jobsGen := polyScan _ _ _

private def numRuns (x : Bits) : ℕ := (scan falseStep (fun _ => []) () x).length

private def runLen (x : Bits) (r : ℕ) : ℕ := (lead (dropRun^[r] x)).length

private def runStart (x : Bits) (r : ℕ) : ℕ :=
  (scan oneStep (fun _ => []) () x).length - (scan oneStep (fun _ => []) () (dropRun^[r] x)).length

private theorem numRuns_runs (ls : List ℕ) : numRuns (runs ls) = ls.length := by
  simp [numRuns, scan_falses]

private theorem runLen_runs (ls : List ℕ) (r : ℕ) : runLen (runs ls) r = ls.getD r 0 := by
  simp [runLen, dropRun_iter, lead_runs]

private theorem runStart_runs (ls : List ℕ) (r : ℕ) : runStart (runs ls) r = start ls r := by
  simp [runStart, dropRun_iter, scan_ones, start, sum_drop]

private def arcCode (o i j : ℕ) : Bits := if i < j then delimit (bitEncode (o + i, o + j)) else []

private def arcsGen (x : Bits) : Bits :=
  (List.range (numRuns x)).flatMap fun r => (List.range (runLen x r)).flatMap fun i =>
    (List.range (runLen x r)).flatMap fun j => arcCode (runStart x r) i j

private theorem arcsGen_runs (ls : List ℕ) : arcsGen (runs ls) = bitEncode (arcsOf ls) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  simp only [arcsGen, numRuns_runs, runLen_runs, runStart_runs, arcsOf, List.flatMap_assoc]
  refine List.flatMap_congr fun r _ => List.flatMap_congr fun i _ =>
    List.flatMap_congr fun j _ => ?_
  unfold arcCode
  split <;> simp

private theorem polyPairCode {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime (fun x => delimit (bitEncode (a x, b x))) := by
  have h := (polyAppend (ha.binary.comp polyDelimit) hb.binary).comp polyDelimit
  convert h using 1
  funext x
  rfl

private theorem polyArcsGen : IsPolyTime arcsGen := by
  have hS := count_runStart (X := afterFrame) polyAfterFrame count_index
  have hL := count_runLength (X := afterFrame) polyAfterFrame count_index
  refine polyFlatMapRange (PolyCount.length (polyScan _ _ _)) ?_
  refine polyFlatMapRange hL ?_
  refine polyFlatMapRange (count_shift hL) ?_
  have ho := count_shift (count_shift hS)
  have hi := count_shift count_index
  have hj := count_index
  have hlt := (PolyCount.add hi (PolyCount.const 1)).le hj
  have h := polyIte hlt (polyPairCode (PolyCount.add ho hi) (PolyCount.add ho hj)) (polyConst [])
  convert h using 2 with s
  unfold arcCode runStart
  by_cases hij : (firstFrame (afterFrame s)).length < (firstFrame s).length
  · simp [hij]
  · simp [hij]

/-! ### From 3-COLOR -/

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
  (colorItems colorTriples binTarget fourBinItems colorable_iff_threeDM threeDM_iff_exactFourBin
    fourBinItems_length_and_pos fourBinItems_sum length_colorTriples colorTriples_bounds
    colorTriples_mults)
open Cslib.Complexity.Karp (encodeE edgeGraph reduceCol col3Dec)

private abbrev bins (n : ℕ) (es : List (ℕ × ℕ)) : ℕ := (9 * n + 3) * es.length

private abbrev cap (n : ℕ) (es : List (ℕ × ℕ)) : ℕ := binTarget ((4 * n + 1) * es.length)

private theorem colorItems_facts (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    1 ≤ bins n es ∧ (colorItems n es).length = 4 * bins n es ∧
      (colorItems n es).sum = bins n es * cap n es ∧ (∀ a ∈ colorItems n es, 1 ≤ a) ∧
      ((edgeGraph n es).Colorable 3 ↔ ExactFourBin (bins n es) (cap n es) (colorItems n es)) := by
  set m := es.length
  set q := (4 * n + 1) * m
  set cut := 3 * n * m
  have hq : 1 ≤ q := by dsimp [q]; nlinarith
  have hcut : cut ≤ q := by dsimp [q, cut]; nlinarith
  have hp_eq : (colorTriples n es).length = bins n es := length_colorTriples n es
  have hp_cut : (colorTriples n es).length = 3 * q - cut := by
    have hmul : 3 * q = bins n es + cut := by dsimp [q, cut, bins, m]; ring
    rw [hp_eq]; omega
  have hlen_pos := fourBinItems_length_and_pos q cut (colorTriples n es) hq hcut hp_cut
  have hmult := colorTriples_mults n es hn hm hes
  have hsum := fourBinItems_sum q cut (colorTriples n es) hq hcut hp_cut
    (colorTriples_bounds n es hn hm hes) hmult.1 hmult.2.1 hmult.2.2
  have h3 := colorable_iff_threeDM n es hn hm hes
  have h2 := threeDM_iff_exactFourBin q cut (colorTriples n es) hq
    (colorTriples_bounds n es hn hm hes) hmult.1 hmult.2.1 hmult.2.2
  rw [hp_eq] at hlen_pos hsum h2
  exact ⟨by dsimp [bins, m]; nlinarith, hlen_pos.1, hsum, hlen_pos.2, h3.trans h2⟩

private theorem reduceCol_good (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    have hg := Cslib.Complexity.Karp.colGood_colSt φ
    refine ⟨(Cslib.Complexity.Karp.colSt φ).next, (Cslib.Complexity.Karp.colSt φ).em.reverse,
      rfl, hg.three_le, ?_, ?_⟩
    · have hmem : (0, 1) ∈ (Cslib.Complexity.Karp.colSt φ).em.reverse :=
        List.mem_reverse.2 hg.palette.1
      exact Nat.pos_of_ne_zero (List.length_pos_iff.2 (List.ne_nil_of_mem hmem)).ne'
    · intro e he
      exact hg.em_lt e (List.mem_reverse.1 he)
  · refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by omega, by simp, ?_⟩
    decide

/-! ### The chain lengths from the graph -/

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal (binVal xItems yItems zItems
  tItems freeTriples passTriples absorbTriples portTriples dummyRank)

private def run (v : ℕ) : Bits := List.replicate v true ++ [false]

private theorem runs_eq (ls : List ℕ) : runs ls = ls.flatMap run := rfl

private theorem runs_append (a b : List ℕ) : runs (a ++ b) = runs a ++ runs b := by
  simp [runs]

private theorem runs_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    runs (l.flatMap f) = l.flatMap fun a => runs (f a) := by
  simp [runs, List.flatMap_assoc]

-- The graph `encodeE n es` is the stream of the runs `n, u₀, w₀, u₁, w₁, …`.
private theorem encodeE_runs (n : ℕ) (es : List (ℕ × ℕ)) :
    encodeE n es = runs (n :: es.flatMap fun e => [e.1, e.2]) := by
  simp [encodeE, runs, List.flatMap_assoc]

private def gN (x : Bits) : ℕ := runLen x 0
private def gM (x : Bits) : ℕ := (numRuns x - 1) / 2
private def gU (x : Bits) (e : ℕ) : ℕ := runLen x (2 * e + 1)
private def gW (x : Bits) (e : ℕ) : ℕ := runLen x (2 * e + 2)

private theorem getD_edges (es : List (ℕ × ℕ)) (e : ℕ) :
    (es.flatMap fun e => [e.1, e.2]).getD (2 * e) 0 = (es.getD e (0, 0)).1 ∧
    (es.flatMap fun e => [e.1, e.2]).getD (2 * e + 1) 0 = (es.getD e (0, 0)).2 := by
  induction es generalizing e with
  | nil => simp
  | cons a es ih =>
    cases e with
    | zero => simp
    | succ e =>
      have := ih e
      simp only [List.flatMap_cons, List.getD_cons_succ] at this ⊢
      rw [show 2 * (e + 1) = 2 * e + 2 by ring, show 2 * e + 2 + 1 = 2 * e + 1 + 2 by ring]
      simpa [List.getD_eq_getElem?_getD] using this

private theorem graph_fields (n : ℕ) (es : List (ℕ × ℕ)) :
    gN (encodeE n es) = n ∧ gM (encodeE n es) = es.length ∧
      (∀ e, gU (encodeE n es) e = (es.getD e (0, 0)).1) ∧
      ∀ e, gW (encodeE n es) e = (es.getD e (0, 0)).2 := by
  rw [encodeE_runs]
  refine ⟨by simp [gN, runLen_runs], ?_, fun e => ?_, fun e => ?_⟩
  · have : (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
      induction es with
      | nil => rfl
      | cons a es ih => simp at ih ⊢; omega
    simp only [gM, numRuns_runs, List.length_cons, this]
    omega
  · simp only [gU, runLen_runs, List.getD_cons_succ, (getD_edges es e).1]
  · simp only [gW, runLen_runs, show 2 * e + 2 = 2 * e + 1 + 1 by ring, List.getD_cons_succ,
      (getD_edges es e).2]

private theorem count_gN {X : Bits → Bits} (hX : IsPolyTime X) : PolyCount (fun s => gN (X s)) :=
  count_runLength hX (PolyCount.const 0)

private theorem count_gM {X : Bits → Bits} (hX : IsPolyTime X) :
    PolyCount (fun s => gM (X s)) :=
  count_half (count_sub (PolyCount.length (hX.comp (polyScan _ _ _))) (PolyCount.const 1))

private theorem count_gU {X : Bits → Bits} {I : Bits → ℕ} (hX : IsPolyTime X) (hI : PolyCount I) :
    PolyCount (fun s => gU (X s) (I s)) :=
  count_runLength hX (((PolyCount.const 2).mul hI).add (PolyCount.const 1))

private theorem count_gW {X : Bits → Bits} {I : Bits → ℕ} (hX : IsPolyTime X) (hI : PolyCount I) :
    PolyCount (fun s => gW (X s) (I s)) :=
  count_runLength hX (((PolyCount.const 2).mul hI).add (PolyCount.const 2))

-- The parameters of the packing instance.
private def gQ (x : Bits) : ℕ := (4 * gN x + 1) * gM x
private def gCut (x : Bits) : ℕ := 3 * gN x * gM x
private def gP (x : Bits) : ℕ := (9 * gN x + 3) * gM x
private def gB (x : Bits) : ℕ := binVal (gQ x) 85 (gQ x - 1) (gQ x - 1) (gQ x - 1) 5
private def gL (x : Bits) : ℕ := gP x * gB x + gB x + 1

private theorem count_binVal {q d4 d3 d2 d1 d0 : Bits → ℕ} (hq : PolyCount q) (h4 : PolyCount d4)
    (h3 : PolyCount d3) (h2 : PolyCount d2) (h1 : PolyCount d1) (h0 : PolyCount d0) :
    PolyCount (fun s => binVal (q s) (d4 s) (d3 s) (d2 s) (d1 s) (d0 s)) := by
  have hR := (PolyCount.const 4).mul hq
  have h9 := PolyCount.const 9
  have h := ((((h4.mul (h9.mul ((hR.mul hR).mul hR))).add (h3.mul (h9.mul (hR.mul hR)))).add
    (h2.mul (h9.mul hR))).add (h1.mul h9)).add h0
  convert h using 3 with s
  simp only [binVal]
  ring

private structure Params (X : Bits → Bits) : Prop where
  n : PolyCount fun s => gN (X s)
  m : PolyCount fun s => gM (X s)
  q : PolyCount fun s => gQ (X s)
  cut : PolyCount fun s => gCut (X s)
  p : PolyCount fun s => gP (X s)
  b : PolyCount fun s => gB (X s)
  l : PolyCount fun s => gL (X s)

private theorem params {X : Bits → Bits} (hX : IsPolyTime X) : Params X := by
  have hn := count_gN hX
  have hm := count_gM hX
  have hq : PolyCount fun s => gQ (X s) :=
    (((PolyCount.const 4).mul hn).add (PolyCount.const 1)).mul hm
  have hp : PolyCount fun s => gP (X s) :=
    (((PolyCount.const 9).mul hn).add (PolyCount.const 3)).mul hm
  have hq1 := count_sub hq (PolyCount.const 1)
  have hb : PolyCount fun s => gB (X s) :=
    count_binVal hq (PolyCount.const 85) hq1 hq1 hq1 (PolyCount.const 5)
  exact ⟨hn, hm, hq, ((PolyCount.const 3).mul hn).mul hm, hp, hb,
    ((hp.mul hb).add hb).add (PolyCount.const 1)⟩

-- The coordinate items: digit `sh` carries `q - 1 - i`.
private def dig (sh pos w : ℕ) : ℕ := if sh = pos then w else 0

private def xyzVal (d4 sh q i d0 : ℕ) : ℕ :=
  binVal q d4 (dig sh 2 (q - 1 - i)) (dig sh 1 (q - 1 - i)) (dig sh 0 (q - 1 - i)) d0

private def xyzBlock (d4 sh dr dd q cut L i : ℕ) : Bits :=
  if i < cut then run (xyzVal d4 sh q i dr + L) ++ run (xyzVal d4 sh q i dd + L)
  else run (xyzVal d4 sh q i dr + L) ++ run (xyzVal d4 sh q i dd + L) ++
    run (xyzVal d4 sh q i dd + L)

private def xyzStream (d4 sh dr dd : ℕ) (x : Bits) : Bits :=
  (List.range (gQ x)).flatMap fun i => xyzBlock d4 sh dr dd (gQ x) (gCut x) (gL x) i

private theorem count_dig {w : Bits → ℕ} (hw : PolyCount w) (sh pos : ℕ) :
    PolyCount (fun s => dig sh pos (w s)) := by
  by_cases h : sh = pos
  · simpa [dig, h] using hw
  · simpa [dig, h] using PolyCount.const 0

private theorem polyXyzStream (d4 sh dr dd : ℕ) : IsPolyTime (xyzStream d4 sh dr dd) := by
  have P := params (X := afterFrame) polyAfterFrame
  have hi := count_index
  have hw := count_sub (count_sub P.q (PolyCount.const 1)) hi
  have hv (d0 : ℕ) : PolyCount fun s =>
      xyzVal d4 sh (gQ (afterFrame s)) (firstFrame s).length d0 + gL (afterFrame s) :=
    (count_binVal P.q (PolyCount.const d4) (count_dig hw sh 2) (count_dig hw sh 1)
      (count_dig hw sh 0) (PolyCount.const d0)).add P.l
  have hc := (hi.add (PolyCount.const 1)).le P.cut
  refine polyFlatMapRange (params polyId).q ?_
  have h := polyIte hc (polyAppend (polyRun (hv dr)) (polyRun (hv dd)))
    (polyAppend (polyAppend (polyRun (hv dr)) (polyRun (hv dd))) (polyRun (hv dd)))
  convert h using 2 with s
  unfold xyzBlock run
  by_cases hlt : (firstFrame s).length < gCut (afterFrame s)
  · simp [hlt, Nat.succ_le_of_lt hlt]
  · simp [hlt, not_le.mpr (Nat.lt_succ_of_le (not_lt.mp hlt))]

private theorem xyzStream_eq (d4 sh dr dd : ℕ) (n : ℕ) (es : List (ℕ × ℕ))
    (vals : ℕ → ℕ → List ℕ)
    (hvals : ∀ q cut, vals q cut = (List.range q).flatMap fun i =>
      if i < cut then [xyzVal d4 sh q i dr, xyzVal d4 sh q i dd]
      else [xyzVal d4 sh q i dr, xyzVal d4 sh q i dd, xyzVal d4 sh q i dd]) :
    xyzStream d4 sh dr dd (encodeE n es) =
      runs ((vals (gQ (encodeE n es)) (gCut (encodeE n es))).map (· + gL (encodeE n es))) := by
  rw [hvals, xyzStream, List.map_flatMap, runs_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  unfold xyzBlock
  split <;> simp [runs, run]

-- The item of a triple.
private def tval (q L : ℕ) (t : ℕ × ℕ × ℕ) : ℕ := binVal q 64 t.2.2 t.2.1 t.1 1 + L

private def freeT (n m c e : ℕ) : ℕ × ℕ × ℕ :=
  (3 * n * m + e * (n + 1) + 2, 3 * n * m + e * (n + 1) + c, 3 * n * m + e * (n + 1) + n)

private def passT (n m c v e : ℕ) : ℕ × ℕ × ℕ :=
  (3 * (e * n + v) + c, 3 * (e * n + v) + c, 3 * n * m + e * (n + 1) + v)

private def absT (n m c v e : ℕ) : ℕ × ℕ × ℕ :=
  (3 * (e * n + v) + c, 3 * ((if e + 1 = m then 0 else e + 1) * n + v) + c, 3 * (e * n + v) + c)

private def portT (n m c v e u w : ℕ) : ℕ × ℕ × ℕ :=
  if v = u then (3 * n * m + e * (n + 1), 3 * n * m + e * (n + 1) + c, 3 * (e * n + v) + c)
  else if v = w then
    (3 * n * m + e * (n + 1) + 1, 3 * n * m + e * (n + 1) + c, 3 * (e * n + v) + c)
  else
    (3 * n * m + e * (n + 1) + 3 + dummyRank u w v,
      3 * n * m + e * (n + 1) + 3 + dummyRank u w v, 3 * (e * n + v) + c)

private def freeStream (c : ℕ) (x : Bits) : Bits :=
  (List.range (gM x)).flatMap fun e => run (tval (gQ x) (gL x) (freeT (gN x) (gM x) c e))

private def gridStream (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (c : ℕ) (x : Bits) :
    Bits :=
  (List.range (gN x)).flatMap fun v => (List.range (gM x)).flatMap fun e =>
    run (tval (gQ x) (gL x) (T (gN x) (gM x) c v e (gU x e) (gW x e)))

private theorem count_tval {X : Bits → Bits} {t1 t2 t3 : Bits → ℕ} (P : Params X)
    (h1 : PolyCount t1) (h2 : PolyCount t2) (h3 : PolyCount t3) :
    PolyCount (fun s => tval (gQ (X s)) (gL (X s)) (t1 s, t2 s, t3 s)) :=
  (count_binVal P.q (PolyCount.const 64) h3 h2 h1 (PolyCount.const 1)).add P.l

private theorem polyFreeStream (c : ℕ) : IsPolyTime (freeStream c) := by
  have P := params (X := afterFrame) polyAfterFrame
  have he := count_index
  have hb := ((((PolyCount.const 3).mul P.n).mul P.m).add (he.mul (P.n.add (PolyCount.const 1))))
  refine polyFlatMapRange (params polyId).m ?_
  exact polyRun (count_tval P (hb.add (PolyCount.const 2)) (hb.add (PolyCount.const c))
    (hb.add P.n))

-- The triples of one vertex and one edge, given by components that are counts.
private theorem polyGridStream (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (c : ℕ)
    (hT : ∀ {X : Bits → Bits} {v e u w : Bits → ℕ}, Params X → PolyCount v → PolyCount e →
      PolyCount u → PolyCount w →
      IsPolyTime fun s => run (tval (gQ (X s)) (gL (X s))
        (T (gN (X s)) (gM (X s)) c (v s) (e s) (u s) (w s)))) :
    IsPolyTime (gridStream T c) := by
  have hX : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
  have P := params hX
  refine polyFlatMapRange (params polyId).n ?_
  refine polyFlatMapRange (params (X := afterFrame) polyAfterFrame).m ?_
  exact hT P (count_shift count_index) count_index (count_gU hX count_index)
    (count_gW hX count_index)

private def passT' (n m c v e _ _ : ℕ) : ℕ × ℕ × ℕ := passT n m c v e

private def absT' (n m c v e _ _ : ℕ) : ℕ × ℕ × ℕ := absT n m c v e

private theorem polyPassStream (c : ℕ) : IsPolyTime (gridStream passT' c) := by
  refine polyGridStream _ c fun {X v e u w} P hv he _ _ => ?_
  have hg := (he.mul P.n).add hv
  exact polyRun (count_tval P (((PolyCount.const 3).mul hg).add (PolyCount.const c))
    (((PolyCount.const 3).mul hg).add (PolyCount.const c))
    (((((PolyCount.const 3).mul P.n).mul P.m).add (he.mul (P.n.add (PolyCount.const 1)))).add hv))

private theorem polyAbsStream (c : ℕ) : IsPolyTime (gridStream absT' c) := by
  refine polyGridStream _ c fun {X v e u w} P hv he _ _ => ?_
  have hg := (he.mul P.n).add hv
  have he1 := he.add (PolyCount.const 1)
  have hnext := count_ite (he1.eq P.m) (PolyCount.const 0) he1
  have hg' := (hnext.mul P.n).add hv
  have h := polyRun (count_tval P (((PolyCount.const 3).mul hg).add (PolyCount.const c))
    (((PolyCount.const 3).mul hg').add (PolyCount.const c))
    (((PolyCount.const 3).mul hg).add (PolyCount.const c)))
  convert h using 2 with s
  simp [absT', absT, run]

private theorem polyPortStream (c : ℕ) : IsPolyTime (gridStream portT c) := by
  refine polyGridStream _ c fun {X v e u w} P hv he hu hw => ?_
  have hbase := ((((PolyCount.const 3).mul P.n).mul P.m).add (he.mul (P.n.add (PolyCount.const 1))))
  have hg := ((PolyCount.const 3).mul ((he.mul P.n).add hv)).add (PolyCount.const c)
  have hd : PolyCount fun s => dummyRank (u s) (w s) (v s) := by
    have := count_sub (count_sub hv (count_ite ((hu.add (PolyCount.const 1)).le hv)
      (PolyCount.const 1) (PolyCount.const 0))) (count_ite ((hw.add (PolyCount.const 1)).le hv)
      (PolyCount.const 1) (PolyCount.const 0))
    convert this using 3 with s
    simp only [dummyRank, decide_eq_true_eq, Nat.add_one_le_iff]
  have h1 := polyRun (count_tval P hbase (hbase.add (PolyCount.const c)) hg)
  have h2 := polyRun (count_tval P (hbase.add (PolyCount.const 1))
    (hbase.add (PolyCount.const c)) hg)
  have h3 := polyRun (count_tval P ((hbase.add (PolyCount.const 3)).add hd)
    ((hbase.add (PolyCount.const 3)).add hd) hg)
  have h := polyIte (hv.eq hu) h1 (polyIte (hv.eq hw) h2 h3)
  convert h using 2 with s
  unfold portT run
  by_cases h1 : v s = u s
  · simp [h1]
  · by_cases h2 : v s = w s
    · have h1' : ¬ w s = u s := by rw [← h2]; exact h1
      simp [h2, h1']
    · simp [h1, h2]

private def itemStream (x : Bits) : Bits :=
  xyzStream 1 0 2 1 x ++ xyzStream 4 1 2 1 x ++ xyzStream 16 2 0 2 x ++
    ((freeStream 0 x ++ freeStream 1 x ++ freeStream 2 x) ++
      (gridStream passT' 0 x ++ gridStream passT' 1 x ++ gridStream passT' 2 x) ++
      (gridStream absT' 0 x ++ gridStream absT' 1 x ++ gridStream absT' 2 x) ++
      (gridStream portT 0 x ++ gridStream portT 1 x ++ gridStream portT 2 x))

private theorem polyItemStream : IsPolyTime itemStream := by
  have hp (c : ℕ) := polyPassStream c
  have ha (c : ℕ) := polyAbsStream c
  have hq (c : ℕ) := polyPortStream c
  have hf (c : ℕ) := polyFreeStream c
  unfold itemStream
  exact polyAppend (polyAppend (polyAppend (polyXyzStream 1 0 2 1) (polyXyzStream 4 1 2 1))
    (polyXyzStream 16 2 0 2)) (polyAppend (polyAppend (polyAppend
      (polyAppend (polyAppend (hf 0) (hf 1)) (hf 2))
      (polyAppend (polyAppend (hp 0) (hp 1)) (hp 2)))
      (polyAppend (polyAppend (ha 0) (ha 1)) (ha 2)))
      (polyAppend (polyAppend (hq 0) (hq 1)) (hq 2)))

private theorem tItems_runs (q L : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    runs ((tItems q ts).map (· + L)) = ts.flatMap fun t => run (tval q L t) := by
  simp [tItems, runs, tval, run, List.flatMap_map]

private theorem itemStream_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    itemStream (encodeE n es) = runs ((colorItems n es).map (· + gL (encodeE n es))) := by
  obtain ⟨hN, hM, hU, hW⟩ := graph_fields n es
  have hQ : gQ (encodeE n es) = (4 * n + 1) * es.length := by simp [gQ, hN, hM]
  have hC : gCut (encodeE n es) = 3 * n * es.length := by simp [gCut, hN, hM]
  set x := encodeE n es
  set L := gL x
  have hx (d4 sh dr dd : ℕ) (vals : ℕ → ℕ → List ℕ)
      (hv : ∀ q cut, vals q cut = (List.range q).flatMap fun i =>
        if i < cut then [xyzVal d4 sh q i dr, xyzVal d4 sh q i dd]
        else [xyzVal d4 sh q i dr, xyzVal d4 sh q i dd, xyzVal d4 sh q i dd]) :
      xyzStream d4 sh dr dd x = runs ((vals ((4 * n + 1) * es.length) (3 * n * es.length)).map
        (· + L)) := by
    rw [← hQ, ← hC]
    exact xyzStream_eq d4 sh dr dd n es vals hv
  have hfree (c : ℕ) : freeStream c x =
      runs ((tItems ((4 * n + 1) * es.length) (freeTriples n es.length c)).map (· + L)) := by
    rw [tItems_runs, freeStream, hN, hM, hQ]
    simp only [freeTriples, freeT, List.flatMap_map]
    rfl
  have hgrid (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (c : ℕ) (ts : List (ℕ × ℕ × ℕ))
      (hts : ts = (List.range n).flatMap fun v => (List.range es.length).map fun e =>
        T n es.length c v e (es.getD e (0, 0)).1 (es.getD e (0, 0)).2) :
      gridStream T c x = runs ((tItems ((4 * n + 1) * es.length) ts).map (· + L)) := by
    rw [tItems_runs, gridStream, hN, hM, hQ, hts, List.flatMap_assoc]
    refine List.flatMap_congr fun v _ => ?_
    simp only [List.flatMap_map]
    refine List.flatMap_congr fun e _ => ?_
    rw [hU, hW]
  have hpass (c : ℕ) := hgrid passT' c (passTriples n es.length c) (by
    simp [passTriples, passT', passT])
  have habs (c : ℕ) := hgrid absT' c (absorbTriples n es.length c) (by
    simp only [absorbTriples, absT', absT]
    refine List.flatMap_congr fun v _ => List.map_congr_left fun e he => ?_
    have he' := List.mem_range.mp he
    by_cases h : e + 1 = es.length
    · simp [h]
    · simp [h, Nat.mod_eq_of_lt (show e + 1 < es.length by omega)])
  have hport (c : ℕ) := hgrid portT c (portTriples n es c) (by
    simp only [portTriples, portT])
  unfold itemStream
  rw [hx 1 0 2 1 xItems (by intro q cut; simp [xItems, xyzVal, dig]),
    hx 4 1 2 1 yItems (by intro q cut; simp [yItems, xyzVal, dig]),
    hx 16 2 0 2 zItems (by intro q cut; simp [zItems, xyzVal, dig]),
    hfree 0, hfree 1, hfree 2, hpass 0, hpass 1, hpass 2, habs 0, habs 1, habs 2,
    hport 0, hport 1, hport 2]
  simp only [colorItems, fourBinItems, colorTriples, tItems, List.map_append, runs_append,
    List.append_assoc]

/-! ### The reduction on bit strings -/

private def gT (x : Bits) : ℕ := gB x + 4 * gL x

private def gK (x : Bits) : ℕ :=
  gP x * (gT x * (gT x + 1) / 2) +
    ((scan oneStep (fun _ => []) () (itemStream x)).length - numRuns (itemStream x))

private def encodeInst (x : Bits) : Bits :=
  delimit (bitEncode (gP x)) ++ (delimit (jobsGen (itemStream x)) ++
    (delimit (bitEncode (gK x)) ++ arcsGen (itemStream x)))

private theorem polyEncodeInst : IsPolyTime encodeInst := by
  have P := params polyId
  have hT : PolyCount gT := P.b.add ((PolyCount.const 4).mul P.l)
  have hK : PolyCount gK := (P.p.mul (count_half (hT.mul (hT.add (PolyCount.const 1))))).add
    (count_sub (PolyCount.length (polyItemStream.comp (polyScan _ _ _)))
      (PolyCount.length (polyItemStream.comp (polyScan _ _ _))))
  exact polyAppend (P.p.binary.comp polyDelimit) (polyAppend
    ((polyItemStream.comp polyJobsGen).comp polyDelimit)
    (polyAppend (hK.binary.comp polyDelimit) (polyItemStream.comp polyArcsGen)))

private theorem encoder : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ n es, 3 ≤ n → 1 ≤ es.length → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      f (encodeE n es) = bitEncode (binInst (bins n es) (cap n es) (colorItems n es)) := by
  refine ⟨encodeInst, polyEncodeInst, fun n es _ _ _ => ?_⟩
  obtain ⟨hN, hM, -, -⟩ := graph_fields n es
  have hP : gP (encodeE n es) = bins n es := by simp [gP, bins, hN, hM]
  have hB : gB (encodeE n es) = cap n es := by
    simp [gB, cap, gQ, hN, hM,
      MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.binTarget]
  have hL : gL (encodeE n es) = big (bins n es) (cap n es) := by
    simp only [gL, hP, hB, big]
  have hS := itemStream_eq n es
  rw [hL] at hS
  change itemStream (encodeE n es) = runs (lens (bins n es) (cap n es) (colorItems n es)) at hS
  have hK : gK (encodeE n es) = bound (bins n es) (cap n es) (colorItems n es) := by
    simp only [gK, gT, hS, hP, hB, hL, numRuns_runs, scan_ones, List.length_replicate, bound,
      horizon]
    simp [lens]
  simp only [encodeInst, hS, jobsGen_runs, arcsGen_runs, hP, hK]
  rfl

/-- **SAT reduces to PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|Σw_iC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per the Brucker–Knust classification (*Complexity results for
scheduling problems*, class "Parallel batching problems", minimal NP-hard),
$1|\mathrm{chains}; p_i = 1; \text{p-batch}; b \lt n|\sum w_i C_i$ is NP-hard in the strong sense
(reason given: "Parallel machine problem"; the same classification, class "Parallel machine problems
without preemption", lists $P2|p_i = 1; \mathrm{chains}|\sum w_i C_i$ as NP-hard in the strong
sense, citing Timkovsky (2003)). -/
public theorem satDec_polyManyOneRed_chainsUnitParallelBatchingWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsUnitParallelBatchingWeightedCompletionDec := by
  obtain ⟨f, hf, hfe⟩ := encoder
  refine ⟨f ∘ reduceCol, Cslib.Complexity.Karp.isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hred, hn, hm, he⟩ := reduceCol_good x
  obtain ⟨hp, hlen, hsum, hpos, hcol⟩ := colorItems_facts n es hn hm he
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply, hred,
    hfe n es hn hm he, Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true]
  simp only [chainsUnitParallelBatchingWeightedCompletionDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [binInst_feasible_iff hp hlen hsum hpos, ← hcol]
  exact ⟨fun ⟨_, hc⟩ => ⟨binInst_wellFormed _ _ _ hp hlen, hc⟩,
    fun ⟨_, hc⟩ => ⟨fun e h => ⟨(he e h).1, (he e h).2.1⟩, hc⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion
