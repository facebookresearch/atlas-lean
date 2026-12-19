/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Data.List.SublistSum
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to `OMPT2||L_max`

This module proves that SAT has a polynomial-time many-one reduction to the two-processor
multiprocessor-task open-shop maximum-lateness problem `OMPT2||L_max`
(`satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesMaximumLateness`).

The reduction composes the library's SAT-to-PARTITION reduction (from
`MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete` and
`Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP`) with a polynomial-time binary reduction from
PARTITION into the classical two-machine open-shop subcase `μ = [[0], [1]]` derived here. Given a
PARTITION instance `a₁, …, aₙ` with sum `s ≥ 1`, let `eᵢ = 4 aᵢ` and `h = 2 s` (so `∑ eᵢ = 2 h`),
with lateness bound `y = 0`:

* barrier job `J_bar` with processing times `[1, h]` and due date `h + 1`;
* filler job `J_fill` with processing times `[0, h + 1]` and due date `2 h + 1`;
* item jobs `Iᵢ` (`1 ≤ i ≤ n`) with processing times `[eᵢ, 0]` and due date `2 h + 1`.

On processor `1`, `J_bar` and `J_fill` together occupy `2 h + 1` units within `[0, 2 h + 1)` and
`J_bar` finishes by `h + 1`, forcing `J_bar` onto `[0, h)` and `J_fill` onto `[h, 2 h + 1)`.
Non-overlap of `J_bar`'s two operations then forces `J_bar` onto `[h, h + 1)` on processor `0`,
splitting `[0, 2 h + 1)` on processor `0` into `[0, h)` and `[h + 1, 2 h + 1)`. The item jobs fit
disjointly in these two windows of width `h` if and only if a sublist of `e₁, …, eₙ` sums to `h`,
equivalently a sublist of `a₁, …, aₙ` sums to exactly half of s (impossible when s is odd).
Zero-sum PARTITION instances map to a fixed yes-instance, and undecodable strings map to a fixed
no-instance.

Polynomial time: the map starts from `Partition.reduceToSubsetSum`, which outputs `s` and the
doubled list `2 a₁, …, 2 aₙ` (or a marker on malformed input). Because `h = 2 s`, `h + 1 = 2 s + 1`,
and `2 h + 1 = 4 s + 1` are obtained by prepending constant low bits to `encodeNat s`, all parts of
the output except the repeated item due dates are built with finite-state scans (`StreamScan`,
`FrameMap`, `FrameLoop`), and a four-stack machine (`RepeatFirst`) emits one copy of the item due
date per item frame in quadratic time.

This construction establishes ordinary NP-hardness under binary encoding from PARTITION and departs
from the strong NP-hardness reduction of Lawler, Lenstra, and Rinnooy Kan (1981, 1982).

Sources for the underlying NP-hardness result and model:
P. Brucker and S. Knust, *Complexity results for scheduling problems*, shop problems with
multiprocessor tasks (`OMPT2||L_max`, minimal NP-hard in the strong sense, attributed to Lawler,
Lenstra, and Rinnooy Kan 1981, 1982) (not read; unverified);
E. L. Lawler, J. K. Lenstra, and A. H. G. Rinnooy Kan, *Minimizing maximum lateness in a
two-machine open shop*, Mathematics of Operations Research 6 (1981), 153-158,
doi:10.1287/moor.6.1.153; Erratum, Mathematics of Operations Research 7 (1982), 635,
doi:10.1287/moor.7.4.635 (two-machine open shop `O2||L_max`, the case `μ₁ = {M₁}`, `μ₂ = {M₂}`)
(not read; unverified);
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 11 (the MPT open-shop model)
(not read; unverified).
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopTwoMachinesMaximumLateness
  (MultipurposeOpenShopTwoMachinesMaximumLatenessInstance Job Stage processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open Cslib.Complexity.DenseSAT.Converter (delimit_eq bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.Karp.Emit3 (encodeNat_bit0 encodeNat_bit1)
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyAppend polyDelimit marks marks_frames polyBlocks)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (firstFrame afterFrame firstFrame_delimit afterFrame_delimit polyFirstFrame polyAfterFrame
    polyIsEmpty polyIte)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.Partition

/-! ### Scheduling gadget and correctness -/

private def gadget (es : List ℕ) (h : ℕ) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessInstance :=
  ([[0], [1]], [1, h] :: [0, h + 1] :: es.map (fun e => [e, 0]),
    (h + 1) :: (2 * h + 1) :: List.replicate es.length (2 * h + 1), (0, 0))

private theorem gadget_wellFormed (es : List ℕ) (h : ℕ) : WellFormed (gadget es h) := by
  refine ⟨?_, List.cons_ne_nil _ _, ?_, ?_⟩
  · dsimp only [StagesWellFormed, gadget]
    decide
  · intro job hjob
    simp only [gadget, List.mem_cons, List.mem_map] at hjob
    rcases hjob with rfl | rfl | ⟨e, -, rfl⟩ <;> rfl
  · simp [gadget]

private theorem gadget_p00 (es : List ℕ) (h : ℕ) :
    processingTime (gadget es h) ⟨0, by simp [gadget]⟩ ⟨0, by simp [gadget]⟩ = 1 := rfl

private theorem gadget_p01 (es : List ℕ) (h : ℕ) :
    processingTime (gadget es h) ⟨0, by simp [gadget]⟩ ⟨1, by simp [gadget]⟩ = h := rfl

private theorem gadget_p10 (es : List ℕ) (h : ℕ) :
    processingTime (gadget es h) ⟨1, by simp [gadget]⟩ ⟨0, by simp [gadget]⟩ = 0 := rfl

private theorem gadget_p11 (es : List ℕ) (h : ℕ) :
    processingTime (gadget es h) ⟨1, by simp [gadget]⟩ ⟨1, by simp [gadget]⟩ = h + 1 := rfl

private theorem gadget_pItem0 (es : List ℕ) (h : ℕ) (i : Fin es.length) :
    processingTime (gadget es h) ⟨i.1 + 2, by simp [gadget]⟩ ⟨0, by simp [gadget]⟩ = es[i] := by
  simp [processingTime, gadget]

private theorem gadget_pItem1 (es : List ℕ) (h : ℕ) (i : Fin es.length) :
    processingTime (gadget es h) ⟨i.1 + 2, by simp [gadget]⟩ ⟨1, by simp [gadget]⟩ = 0 := by
  simp [processingTime, gadget]

private theorem gadget_due0 (es : List ℕ) (h : ℕ) :
    (gadget es h).2.2.1.getD 0 0 = h + 1 := rfl

private theorem gadget_due1 (es : List ℕ) (h : ℕ) :
    (gadget es h).2.2.1.getD 1 0 = 2 * h + 1 := rfl

private theorem gadget_dueItem (es : List ℕ) (h : ℕ) (i : Fin es.length) :
    (gadget es h).2.2.1.getD (i.1 + 2) 0 = 2 * h + 1 := by
  simp [gadget, List.getD_eq_getElem?_getD, i.isLt]

private theorem gadget_backward {es : List ℕ} {h : ℕ} (hh : 1 ≤ h) (hsum : es.sum = 2 * h)
    (hfeas : MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible (gadget es h)) :
    ∃ r : List ℕ, r.Sublist es ∧ r.sum = h := by
  obtain ⟨σ, ⟨hjob, hmach⟩, hdue⟩ := hfeas
  let j0 : Job (gadget es h) := ⟨0, by simp [gadget]⟩
  let j1 : Job (gadget es h) := ⟨1, by simp [gadget]⟩
  let s0 : Stage (gadget es h) := ⟨0, by simp [gadget]⟩
  let s1 : Stage (gadget es h) := ⟨1, by simp [gadget]⟩
  have hle : ∀ (j : Job (gadget es h)) (s : Stage (gadget es h)),
      σ j s + processingTime (gadget es h) j s ≤ (gadget es h).2.2.1.getD j 0 := by
    intro j s
    have h1 : σ j s + processingTime (gadget es h) j s ≤
        completionTime (processingTime (gadget es h)) σ j :=
      Finset.le_sup (f := fun s' => σ j s' + processingTime (gadget es h) j s') (Finset.mem_univ s)
    have h2 := hdue j
    have hy1 : (gadget es h).2.2.2.1 = 0 := rfl
    have hy2 : (gadget es h).2.2.2.2 = 0 := rfl
    rw [hy1, hy2, add_zero, add_zero] at h2
    exact h1.trans h2
  have hb00 : σ j0 s0 + 1 ≤ h + 1 := by
    have := hle j0 s0
    dsimp only [j0, s0] at this
    rw [gadget_p00, gadget_due0] at this
    exact this
  have hb01 : σ j0 s1 + h ≤ h + 1 := by
    have := hle j0 s1
    dsimp only [j0, s1] at this
    rw [gadget_p01, gadget_due0] at this
    exact this
  have hb11 : σ j1 s1 + (h + 1) ≤ 2 * h + 1 := by
    have := hle j1 s1
    dsimp only [j1, s1] at this
    rw [gadget_p11, gadget_due1] at this
    exact this
  have hd01 : Disjoint (Finset.Ico (σ j0 s1) (σ j0 s1 + h))
      (Finset.Ico (σ j1 s1) (σ j1 s1 + (h + 1))) := by
    have hne : (j0, s1) ≠ (j1, s1) := fun he => by
      have := congrArg (fun p => p.1.1) he; simp [j0, j1] at this
    have hm := hmach j0 s1 j1 s1 hne ⟨1, by simp [s1, gadget], by simp [s1, gadget]⟩
    dsimp only [j0, j1, s1] at hm
    rw [gadget_p01, gadget_p11] at hm
    exact hm
  have hσ01 : σ j0 s1 = 0 := by
    by_contra hne
    have hmem1 : h ∈ Finset.Ico (σ j0 s1) (σ j0 s1 + h) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hmem2 : h ∈ Finset.Ico (σ j1 s1) (σ j1 s1 + (h + 1)) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact Finset.disjoint_left.mp hd01 hmem1 hmem2
  have hd0 : Disjoint (Finset.Ico (σ j0 s0) (σ j0 s0 + 1)) (Finset.Ico 0 h) := by
    have hne : s0 ≠ s1 := fun he => by
      have := congrArg Fin.val he; simp [s0, s1] at this
    have hj := hjob j0 s0 s1 hne
    dsimp only [j0, s0, s1] at hj
    rw [gadget_p00, gadget_p01] at hj
    simpa [j0, s0, s1, hσ01] using hj
  have hσ00 : σ j0 s0 = h := by
    by_contra hne
    have hmem1 : σ j0 s0 ∈ Finset.Ico (σ j0 s0) (σ j0 s0 + 1) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hmem2 : σ j0 s0 ∈ Finset.Ico 0 h := Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    exact Finset.disjoint_left.mp hd0 hmem1 hmem2
  let it (i : Fin es.length) : Job (gadget es h) := ⟨i.1 + 2, by simp [gadget]⟩
  let slot (i : Fin es.length) : Finset ℕ := Finset.Ico (σ (it i) s0) (σ (it i) s0 + es[i])
  have hitDue (i : Fin es.length) : σ (it i) s0 + es[i] ≤ 2 * h + 1 := by
    have := hle (it i) s0
    dsimp only [it, s0] at this
    rw [gadget_pItem0 es h i, gadget_dueItem es h i] at this
    exact this
  have hitDisj (i k : Fin es.length) (hik : i ≠ k) : Disjoint (slot i) (slot k) := by
    have hne : (it i, s0) ≠ (it k, s0) := by
      intro heq
      apply hik
      apply Fin.ext
      have := congrArg (fun p => p.1.1) heq
      dsimp [it] at this
      omega
    have hm := hmach (it i) s0 (it k) s0 hne ⟨0, by simp [s0, gadget], by simp [s0, gadget]⟩
    dsimp only [it, s0] at hm
    rw [gadget_pItem0 es h i, gadget_pItem0 es h k] at hm
    exact hm
  have hitBar (i : Fin es.length) : Disjoint (slot i) (Finset.Ico h (h + 1)) := by
    have hne : (it i, s0) ≠ (j0, s0) := by
      intro heq
      have := congrArg (fun p => p.1.1) heq
      dsimp [it, j0] at this
      omega
    have hm := hmach (it i) s0 j0 s0 hne ⟨0, by simp [s0, gadget], by simp [s0, gadget]⟩
    dsimp only [it, j0, s0] at hm
    rw [gadget_pItem0 es h i, gadget_p00] at hm
    simpa [slot, it, j0, s0, hσ00] using hm
  let L : Finset (Fin es.length) := Finset.univ.filter (fun i => σ (it i) s0 + es[i] ≤ h)
  let R : Finset (Fin es.length) := Finset.univ.filter (fun i => ¬(σ (it i) s0 + es[i] ≤ h))
  have hLsub : L.biUnion slot ⊆ Finset.Ico 0 h := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hLi : σ (it i) s0 + es[i] ≤ h := (Finset.mem_filter.mp hi).2
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hxi
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
  have hRsub : R.biUnion slot ⊆ Finset.Ico (h + 1) (2 * h + 1) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hRi : ¬(σ (it i) s0 + es[i] ≤ h) := (Finset.mem_filter.mp hi).2
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hxi
    have hge : h + 1 ≤ σ (it i) s0 := by
      by_contra hlt
      have hm1 : h ∈ slot i := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hm2 : h ∈ Finset.Ico h (h + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      exact Finset.disjoint_left.mp (hitBar i) hm1 hm2
    have hd := hitDue i
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hLle : L.sum (fun i => es[i]) ≤ h := by
    have hpd : (L : Set (Fin es.length)).PairwiseDisjoint slot := fun i _ k _ hik => hitDisj i k hik
    have hcard := Finset.card_le_card hLsub
    rw [Finset.card_biUnion hpd] at hcard
    simpa [slot] using hcard
  have hRle : R.sum (fun i => es[i]) ≤ h := by
    have hpd : (R : Set (Fin es.length)).PairwiseDisjoint slot := fun i _ k _ hik => hitDisj i k hik
    have hcard := Finset.card_le_card hRsub
    rw [Finset.card_biUnion hpd] at hcard
    have hc : (Finset.Ico (h + 1) (2 * h + 1)).card = h := by simp; omega
    simpa [slot, hc] using hcard
  have htot : L.sum (fun i => es[i]) + R.sum (fun i => es[i]) = 2 * h := by
    rw [Finset.sum_filter_add_sum_filter_not]
    change (∑ i : Fin es.length, es[i.1]) = 2 * h
    rw [Fin.sum_univ_getElem, hsum]
  have hget : (List.finRange es.length).map es.get = es := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  rw [← hget, List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _)]
  exact ⟨L, fun j _ => List.mem_finRange j, by simpa using (by omega : L.sum (fun i => es[i]) = h)⟩

private theorem gadget_forward {es : List ℕ} {h : ℕ} (hsum : es.sum = 2 * h)
    (hex : ∃ r : List ℕ, r.Sublist es ∧ r.sum = h) :
    MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible (gadget es h) := by
  classical
  have hget : (List.finRange es.length).map es.get = es := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  rw [← hget, List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _)] at hex
  obtain ⟨S, -, hS⟩ := hex
  let sel : Fin es.length → Bool := fun i => decide (i ∈ S)
  have hselT : (Finset.univ.filter (fun i : Fin es.length => sel i = true)).sum
      (fun i => es[i]) = h := by
    have hfilt : Finset.univ.filter (fun i : Fin es.length => sel i = true) = S := by
      ext i; simp [sel]
    rw [hfilt]
    simpa using hS
  have hselF : (Finset.univ.filter (fun i : Fin es.length => sel i = false)).sum
      (fun i => es[i]) = h := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin es.length))
      (fun i => sel i = true) (fun i => es[i])
    have huniv : (Finset.univ : Finset (Fin es.length)).sum (fun i => es[i]) = 2 * h := by
      change (∑ i : Fin es.length, es[i.1]) = 2 * h
      rw [Fin.sum_univ_getElem, hsum]
    rw [huniv, hselT] at h1
    have hf : Finset.univ.filter (fun i : Fin es.length => ¬sel i = true) =
        Finset.univ.filter (fun i : Fin es.length => sel i = false) := by
      ext i; cases sel i <;> simp
    rw [hf] at h1
    omega
  let pref (b : Bool) (i : Fin es.length) : ℕ :=
    (Finset.univ.filter (fun j : Fin es.length => j.1 < i.1 ∧ sel j = b)).sum (fun j => es[j])
  have hpref_add {b : Bool} {i k : Fin es.length} (hi : sel i = b) (hik : i.1 < k.1) :
      pref b i + es[i] ≤ pref b k := by
    have hsub : insert i (Finset.univ.filter (fun j : Fin es.length => j.1 < i.1 ∧ sel j = b)) ⊆
        Finset.univ.filter (fun j : Fin es.length => j.1 < k.1 ∧ sel j = b) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | ⟨h1, h2⟩
      · exact ⟨hik, hi⟩
      · exact ⟨Nat.lt_trans h1 hik, h2⟩
    have hni : i ∉ Finset.univ.filter (fun j : Fin es.length => j.1 < i.1 ∧ sel j = b) := by
      simp
    have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin es.length => es[j]) hsub
    rw [Finset.sum_insert hni] at hle
    dsimp only [pref]
    omega
  have hpref_bound {b : Bool} (i : Fin es.length) (hi : sel i = b) :
      pref b i + es[i] ≤ (Finset.univ.filter (fun j : Fin es.length => sel j = b)).sum
        (fun j => es[j]) := by
    have hsub : insert i (Finset.univ.filter (fun j : Fin es.length => j.1 < i.1 ∧ sel j = b)) ⊆
        Finset.univ.filter (fun j : Fin es.length => sel j = b) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | ⟨_, h2⟩
      · exact hi
      · exact h2
    have hni : i ∉ Finset.univ.filter (fun j : Fin es.length => j.1 < i.1 ∧ sel j = b) := by
      simp
    have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin es.length => es[j]) hsub
    rw [Finset.sum_insert hni] at hle
    dsimp only [pref]
    omega
  let itemStart (i : Fin es.length) : ℕ :=
    if sel i then pref true i else h + 1 + pref false i
  let σ : Job (gadget es h) → Stage (gadget es h) → ℕ := fun j s =>
    match hj : j.1, s.1 with
    | 0, 0 => h
    | 0, _ => 0
    | 1, 0 => 0
    | 1, _ => h
    | k + 2, 0 => itemStart ⟨k, by
        have := j.isLt; rw [hj] at this
        simp only [gadget, List.length_cons, List.length_map] at this; omega⟩
    | _ + 2, _ => 0
  have hdisj : ∀ a b c d : ℕ, b ≤ c ∨ d ≤ a → Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
    intro a b c d hbc
    exact Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_Ico] at hx hy; omega
  have hitemBound (i : Fin es.length) :
      (sel i = true → itemStart i + es[i] ≤ h) ∧
        (sel i = false → h + 1 ≤ itemStart i ∧ itemStart i + es[i] ≤ 2 * h + 1) := by
    constructor
    · intro ht
      have hb := hpref_bound i ht
      rw [hselT] at hb
      simpa [itemStart, ht] using hb
    · intro hf
      have hb := hpref_bound i hf
      rw [hselF] at hb
      simp only [itemStart, hf, Bool.false_eq_true, ↓reduceIte]
      omega
  have hitemDisj (i k : Fin es.length) (hik : i ≠ k) :
      Disjoint (Finset.Ico (itemStart i) (itemStart i + es[i]))
        (Finset.Ico (itemStart k) (itemStart k + es[k])) := by
    cases hi : sel i <;> cases hk : sel k
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
      · have hp := hpref_add hi hlt
        exact hdisj _ _ _ _ (Or.inl (by
          simp only [itemStart, hi, hk, Bool.false_eq_true, ↓reduceIte]; omega))
      · have hp := hpref_add hk hgt
        exact hdisj _ _ _ _ (Or.inr (by
          simp only [itemStart, hi, hk, Bool.false_eq_true, ↓reduceIte]; omega))
    · have h1 := (hitemBound i).2 hi
      have h2 := (hitemBound k).1 hk
      exact hdisj _ _ _ _ (Or.inr (by omega))
    · have h1 := (hitemBound i).1 hi
      have h2 := (hitemBound k).2 hk
      exact hdisj _ _ _ _ (Or.inl (by omega))
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
      · have hp := hpref_add hi hlt
        exact hdisj _ _ _ _ (Or.inl (by simp only [itemStart, hi, hk, ↓reduceIte]; omega))
      · have hp := hpref_add hk hgt
        exact hdisj _ _ _ _ (Or.inr (by simp only [itemStart, hi, hk, ↓reduceIte]; omega))
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · intro j s s' hss'
    obtain ⟨jv, hjv⟩ := j
    obtain ⟨sv, hsv⟩ := s
    obtain ⟨sv', hsv'⟩ := s'
    have hneq : sv ≠ sv' := fun he => hss' (Fin.ext he)
    have hs : (sv = 0 ∧ sv' = 1) ∨ (sv = 1 ∧ sv' = 0) := by
      simp only [gadget, List.length_cons, List.length_nil] at hsv hsv'
      omega
    match jv with
    | 0 =>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj _ _ _ _ (Or.inr (by simp [σ, gadget_p01]))
      · exact hdisj _ _ _ _ (Or.inl (by simp [σ, gadget_p01]))
    | 1 =>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [σ, gadget_p10]
      · simp [σ, gadget_p10]
    | k + 2 =>
      have hk : k < es.length := by simp [gadget] at hjv; omega
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [σ, gadget_pItem1 es h ⟨k, hk⟩]
      · simp [σ, gadget_pItem1 es h ⟨k, hk⟩]
  · intro j s j' s' hne ⟨m, hm1, hm2⟩
    have hss' : s = s' := by
      obtain ⟨sv, hsv⟩ := s
      obtain ⟨sv', hsv'⟩ := s'
      simp only [gadget, List.length_cons, List.length_nil] at hsv hsv'
      apply Fin.ext
      rcases (by omega : sv = 0 ∨ sv = 1) with rfl | rfl <;>
        rcases (by omega : sv' = 0 ∨ sv' = 1) with rfl | rfl
      · rfl
      · simp [gadget] at hm1 hm2; omega
      · simp [gadget] at hm1 hm2; omega
      · rfl
    subst hss'
    have hjj' : j ≠ j' := fun he => hne (by rw [he])
    obtain ⟨sv, hsv⟩ := s
    simp only [gadget, List.length_cons, List.length_nil] at hsv
    obtain ⟨jv, hjv⟩ := j
    obtain ⟨jv', hjv'⟩ := j'
    have hjneq : jv ≠ jv' := fun he => hjj' (Fin.ext he)
    rcases (by omega : sv = 0 ∨ sv = 1) with rfl | rfl
    · match jv, jv' with
      | 0, 0 => exact absurd rfl hjneq
      | 0, 1 => simp [σ, gadget_p10]
      | 1, 0 => simp [σ, gadget_p10]
      | 1, 1 => exact absurd rfl hjneq
      | 1, k + 2 => simp [σ, gadget_p10]
      | k + 2, 1 => simp [σ, gadget_p10]
      | 0, k + 2 =>
        have hk : k < es.length := by simp [gadget] at hjv'; omega
        have hb := hitemBound ⟨k, hk⟩
        cases hselk : sel ⟨k, hk⟩
        · have := hb.2 hselk
          exact hdisj _ _ _ _ (Or.inl (by simp [σ, gadget_p00]; omega))
        · have := hb.1 hselk
          exact hdisj _ _ _ _ (Or.inr (by simp [σ, gadget_pItem0 es h ⟨k, hk⟩]; omega))
      | k + 2, 0 =>
        have hk : k < es.length := by simp [gadget] at hjv; omega
        have hb := hitemBound ⟨k, hk⟩
        cases hselk : sel ⟨k, hk⟩
        · have := hb.2 hselk
          exact hdisj _ _ _ _ (Or.inr (by simp [σ, gadget_p00]; omega))
        · have := hb.1 hselk
          exact hdisj _ _ _ _ (Or.inl (by simp [σ, gadget_pItem0 es h ⟨k, hk⟩]; omega))
      | k + 2, k' + 2 =>
        have hk : k < es.length := by simp [gadget] at hjv; omega
        have hk' : k' < es.length := by simp [gadget] at hjv'; omega
        have hkk' : (⟨k, hk⟩ : Fin es.length) ≠ ⟨k', hk'⟩ := fun he =>
          hjneq (by have := congrArg Fin.val he; dsimp at this; omega)
        simpa [σ, gadget_pItem0 es h ⟨k, hk⟩, gadget_pItem0 es h ⟨k', hk'⟩] using
          hitemDisj ⟨k, hk⟩ ⟨k', hk'⟩ hkk'
    · match jv, jv' with
      | 0, 0 => exact absurd rfl hjneq
      | 0, 1 => exact hdisj _ _ _ _ (Or.inl (by simp [σ, gadget_p01]))
      | 1, 0 => exact hdisj _ _ _ _ (Or.inr (by simp [σ, gadget_p01]))
      | 1, 1 => exact absurd rfl hjneq
      | _, k + 2 =>
        have hk : k < es.length := by simp [gadget] at hjv'; omega
        simp [σ, gadget_pItem1 es h ⟨k, hk⟩]
      | k + 2, _ =>
        have hk : k < es.length := by simp [gadget] at hjv; omega
        simp [σ, gadget_pItem1 es h ⟨k, hk⟩]
  · intro j
    have hy1 : (gadget es h).2.2.2.1 = 0 := rfl
    have hy2 : (gadget es h).2.2.2.2 = 0 := rfl
    rw [hy1, hy2, add_zero, add_zero]
    unfold completionTime
    rw [Finset.sup_le_iff]
    intro s _
    obtain ⟨sv, hsv⟩ := s
    simp only [gadget, List.length_cons, List.length_nil] at hsv
    obtain ⟨jv, hjv⟩ := j
    match jv with
    | 0 =>
      rcases (by omega : sv = 0 ∨ sv = 1) with rfl | rfl
      · simp only [σ]
        rw [gadget_p00, gadget_due0]
      · simp only [σ]
        rw [gadget_p01, gadget_due0]
        omega
    | 1 =>
      rcases (by omega : sv = 0 ∨ sv = 1) with rfl | rfl
      · simp only [σ]
        rw [gadget_p10, gadget_due1]
        omega
      · simp only [σ]
        rw [gadget_p11, gadget_due1]
        omega
    | k + 2 =>
      have hk : k < es.length := by simp [gadget] at hjv; omega
      have hd : (gadget es h).2.2.1.getD (k + 2) 0 = 2 * h + 1 := gadget_dueItem es h ⟨k, hk⟩
      rcases (by omega : sv = 0 ∨ sv = 1) with rfl | rfl
      · have hp : processingTime (gadget es h) ⟨k + 2, hjv⟩ ⟨0, by simp [gadget]⟩ =
            es[(⟨k, hk⟩ : Fin es.length)] :=
          gadget_pItem0 es h ⟨k, hk⟩
        have hb := hitemBound ⟨k, hk⟩
        cases hselk : sel ⟨k, hk⟩
        · have := hb.2 hselk
          simp only [σ]
          rw [hp, hd]; omega
        · have := hb.1 hselk
          simp only [σ]
          rw [hp, hd]; omega
      · have hp : processingTime (gadget es h) ⟨k + 2, hjv⟩ ⟨1, by simp [gadget]⟩ = 0 :=
          gadget_pItem1 es h ⟨k, hk⟩
        simp only [σ]
        rw [hp, hd]; omega

private theorem gadget_feasible_iff {es : List ℕ} {h : ℕ} (hh : 1 ≤ h) (hsum : es.sum = 2 * h) :
    MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible (gadget es h) ↔
      ∃ r : List ℕ, r.Sublist es ∧ r.sum = h :=
  ⟨gadget_backward hh hsum, gadget_forward hsum⟩

private def yesInst : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance :=
  ([[0], [1]], [[1, 1]], [2], (0, 0))

private def noInst : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance :=
  ([[0], [1]], [[1, 1]], [1], (0, 0))

private theorem yesInst_dec :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec (bitEncode yesInst) = true := by
  classical
  simp only [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨⟨by unfold StagesWellFormed yesInst; decide, List.cons_ne_nil _ _,
      by simp [yesInst], rfl⟩,
    fun _ s => s.1, ⟨?_, ?_⟩, ?_⟩
  · intro i s s' hss'
    obtain ⟨sv, hsv⟩ := s
    obtain ⟨sv', hsv'⟩ := s'
    simp only [yesInst, List.length_cons, List.length_nil] at hsv hsv'
    have hneq : sv ≠ sv' := fun he => hss' (Fin.ext he)
    have hp : ∀ t : Stage yesInst, processingTime yesInst i t = 1 := by
      intro t; obtain ⟨iv, hiv⟩ := i; obtain ⟨tv, htv⟩ := t
      simp only [yesInst, List.length_cons, List.length_nil] at hiv htv
      have : iv = 0 := by omega
      subst this
      rcases (by omega : tv = 0 ∨ tv = 1) with rfl | rfl <;> rfl
    rw [hp ⟨sv, hsv⟩, hp ⟨sv', hsv'⟩]
    exact Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_Ico] at hx hy; omega
  · intro i s i' s' hne ⟨k, hk1, hk2⟩
    obtain ⟨iv, hiv⟩ := i
    obtain ⟨iv', hiv'⟩ := i'
    obtain ⟨sv, hsv⟩ := s
    obtain ⟨sv', hsv'⟩ := s'
    simp only [yesInst, List.length_cons, List.length_nil] at hiv hiv' hsv hsv'
    have : iv = 0 := by omega
    have : iv' = 0 := by omega
    subst_vars
    rcases (by omega : sv = 0 ∨ sv = 1) with rfl | rfl <;>
      rcases (by omega : sv' = 0 ∨ sv' = 1) with rfl | rfl
    · exact absurd rfl hne
    · simp [yesInst] at hk1 hk2; omega
    · simp [yesInst] at hk1 hk2; omega
    · exact absurd rfl hne
  · intro j
    obtain ⟨jv, hjv⟩ := j
    simp only [yesInst, List.length_cons, List.length_nil] at hjv
    have : jv = 0 := by omega
    subst this
    simp only [yesInst, add_zero, completionTime, Finset.sup_le_iff]
    intro s _
    obtain ⟨sv, hsv⟩ := s
    simp only [List.length_cons, List.length_nil] at hsv
    rcases (by omega : sv = 0 ∨ sv = 1) with rfl | rfl <;>
      simp [processingTime]

private theorem noInst_dec :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec (bitEncode noInst) = false := by
  classical
  simp only [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, σ, ⟨hjob, -⟩, hdue⟩
  let j0 : Job noInst := ⟨0, by decide⟩
  let s0 : Stage noInst := ⟨0, by decide⟩
  let s1 : Stage noInst := ⟨1, by decide⟩
  have hp0 : processingTime noInst j0 s0 = 1 := rfl
  have hp1 : processingTime noInst j0 s1 = 1 := rfl
  have hc0 : σ j0 s0 + 1 ≤ completionTime (processingTime noInst) σ j0 := by
    rw [← hp0]
    exact Finset.le_sup (f := fun s => σ j0 s + processingTime noInst j0 s) (Finset.mem_univ s0)
  have hc1 : σ j0 s1 + 1 ≤ completionTime (processingTime noInst) σ j0 := by
    rw [← hp1]
    exact Finset.le_sup (f := fun s => σ j0 s + processingTime noInst j0 s) (Finset.mem_univ s1)
  have hk : completionTime (processingTime noInst) σ j0 ≤ 1 := by
    simpa [noInst, j0] using hdue j0
  have hd : Disjoint (Finset.Ico (σ j0 s0) (σ j0 s0 + 1)) (Finset.Ico (σ j0 s1) (σ j0 s1 + 1)) :=
    by simpa [hp0, hp1] using hjob j0 s0 s1 (by decide)
  exact Finset.disjoint_left.mp hd
    (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-! ### Repeating a framed block once per suffix bit -/

private def repeatFirst (x : List Bool) : List Bool :=
  match undelimit x with
  | some (p, r) => (List.replicate r.length p).flatten
  | none => []

private theorem repeatFirst_delimit (p r : List Bool) :
    repeatFirst (delimit p ++ r) = (List.replicate r.length p).flatten := by
  simp [repeatFirst, undelimit_delimit]

namespace RepeatFirst

open Turing Function MetaMathlibExt.TM2Program
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolynomialEncoding (splitB copyB_run)

private inductive K | src | item | tmp | out
  deriving DecidableEq

private instance instFintypeK : Fintype K where
  elems := ⟨↑[K.src, .item, .tmp, .out], by decide⟩
  complete k := by cases k <;> decide

private inductive Lab | read | restore | loop | cp1 | cp2 | done
  deriving DecidableEq

private instance instFintypeLab : Fintype Lab where
  elems := ⟨↑[Lab.read, .restore, .loop, .cp1, .cp2, .done], by decide⟩
  complete l := by cases l <;> decide

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .read => Block.read .src .tmp some id .read .restore .done
  | .restore => moveB .tmp .item some id .restore .loop
  | .loop => .peek .src (fun _ o => o.isSome) <| .branch id
      (.pop .src (fun _ _ => false) (.goto fun _ => .cp1))
      (.goto fun _ => .done)
  | .cp1 => moveB .item .tmp some id .cp1 .cp2
  | .cp2 => splitB .tmp .item .out some id id .cp2 .loop
  | .done => .halt

private def st (src item tmp out : List Bool) : K → List Bool
  | .src => src
  | .item => item
  | .tmp => tmp
  | .out => out

private theorem read_none :
    ∀ (x tmp : List Bool) (v : Bool), undelimit x = none →
      ∃ v' S, RunLe prog (x.length + 1) ⟨some .read, v, st x [] tmp []⟩
        ⟨some .done, v', S⟩ ∧ S .out = []
  | [], tmp, v, _ =>
    ⟨false, st [] [] tmp [], ⟨1, by simp,
      Run.single (by simp [prog, Block.read, TM2.stepAux, isBit, st])⟩, rfl⟩
  | false :: _, _, _, h => by simp [undelimit] at h
  | [true], tmp, v, _ =>
    ⟨false, st [] [] tmp [], ⟨1, by simp,
      Run.single (by
        simp only [prog, Block.read, TM2.stepAux, isBit, bitOf, st]
        simp only [List.head?_cons, Option.bind_some, Option.isSome_some, id_eq, Bool.cond_true,
          Option.getD_some, List.tail_cons, update_self, List.head?_nil, Option.bind_none,
          Option.isSome_none, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
        funext k; cases k <;> rfl)⟩, rfl⟩
  | true :: b :: r, tmp, v, h => by
    have hr : undelimit r = none := by
      simp only [undelimit] at h
      cases hu : undelimit r with
      | none => rfl
      | some pr => simp [hu] at h
    have h1 : Run prog 1 ⟨some .read, v, st (true :: b :: r) [] tmp []⟩
        ⟨some .read, b, st r [] (b :: tmp) []⟩ := by
      apply Run.single
      simp only [prog, Block.read, TM2.stepAux, isBit, bitOf, st]
      simp only [List.head?_cons, Option.bind_some, Option.isSome_some, id_eq, Bool.cond_true,
        Option.getD_some, List.tail_cons, update_self, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    obtain ⟨v', S, h2, ho⟩ := read_none r (b :: tmp) b hr
    exact ⟨v', S, ((h1.le le_rfl).trans h2).mono (by simp; omega), ho⟩

private theorem loop_run (p : List Bool) :
    ∀ (r o : List Bool) (v : Bool),
      Run prog (r.length * (2 * p.length + 3) + 1)
        ⟨some .loop, v, st r p [] o⟩
        ⟨some .done, false, st [] p [] ((List.replicate r.length p).flatten ++ o)⟩
  | [], o, v => by
    have h0 : Run prog 1 ⟨some .loop, v, st [] p [] o⟩ ⟨some .done, false, st [] p [] o⟩ :=
      Run.single rfl
    simpa using h0
  | b :: r, o, v => by
    have h1 : Run prog 1 ⟨some .loop, v, st (b :: r) p [] o⟩
        ⟨some .cp1, false, st r p [] o⟩ := by
      apply Run.single
      simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
        List.tail_cons, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    obtain ⟨S', h2, hitem, htmp, hout, hother⟩ := copyB_run (M := prog)
      (a := K.item) (b := K.out) (t := K.tmp) (da := some) (dt := some)
      (ga := id) (gb := id) (gt := id) (first := Lab.cp1) (second := Lab.cp2) (next := Lab.loop)
      rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
      p [] false (st r p [] o) (by simp [st]) (by simp [EndsBitBlock]) (by simp [EndsBitBlock, st])
    have hS' : S' = st r p [] (p ++ o) := by
      funext k
      cases k with
      | src => simpa [st] using hother .src (by decide) (by decide) (by decide)
      | item => simpa [st] using hitem
      | tmp => simpa [st] using htmp
      | out => simpa [st] using hout
    rw [hS'] at h2
    have h3 := loop_run p r (p ++ o) false
    have hrep : (List.replicate r.length p).flatten ++ (p ++ o) =
        (List.replicate (r.length + 1) p).flatten ++ o := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
    rw [hrep] at h3
    exact ((h1.trans h2).trans h3).of_eq (by simp [Nat.succ_mul]; omega)

private theorem run (x : List Bool) :
    ∃ v S, RunLe prog (3 * (x.length + 1) ^ 2)
      ⟨some .read, false, update (fun _ => []) .src x⟩
      ⟨some .done, v, S⟩ ∧ S .out = repeatFirst x := by
  have hinit : update (fun _ : K => ([] : List Bool)) .src x = st x [] [] [] := by
    funext k; cases k <;> rfl
  rw [hinit]
  cases hu : undelimit x with
  | none =>
    obtain ⟨v', S, hr, ho⟩ := read_none x [] false hu
    refine ⟨v', S, hr.mono (by nlinarith), ?_⟩
    simp [repeatFirst, hu, ho]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [hx]
    have hlen : (delimit p ++ r).length = 2 * p.length + 1 + r.length := by
      rw [List.length_append, length_delimit]
    obtain ⟨S₁, h1, hsrc1, htmp1, hoth1⟩ := Block.run_delimit (M := prog)
      (a := K.src) (b := K.tmp) (d := some) (g := id)
      (self := Lab.read) (good := Lab.restore) (bad := Lab.done)
      rfl (by decide) id (fun _ => rfl) p r false (st (delimit p ++ r) [] [] []) (by simp [st])
    have hS₁ : S₁ = st r [] p.reverse [] := by
      funext k
      cases k with
      | src => exact hsrc1
      | item => simpa [st] using hoth1 .item (by decide) (by decide)
      | tmp => simpa [st] using htmp1
      | out => simpa [st] using hoth1 .out (by decide) (by decide)
    rw [hS₁] at h1
    obtain ⟨v₂, S₂, h2, htmp2, hitem2, hoth2⟩ := moveB_run (M := prog)
      (a := K.tmp) (b := K.item) (d := some) (g := id)
      (self := Lab.restore) (next := Lab.loop) rfl (by decide) p.reverse p.reverse [] false
      (st r [] p.reverse []) (by simp [st]) rfl rfl
    have hS₂ : S₂ = st r p [] [] := by
      funext k
      cases k with
      | src => simpa [st] using hoth2 .src (by decide) (by decide)
      | item => simpa [st] using hitem2
      | tmp => exact htmp2
      | out => simpa [st] using hoth2 .out (by decide) (by decide)
    rw [hS₂] at h2
    have h3 := loop_run p r [] v₂
    refine ⟨false, st [] p [] ((List.replicate r.length p).flatten ++ []),
      ((h1.trans h2).trans h3).le ?_, ?_⟩
    · simp only [List.length_reverse]
      nlinarith
    · simp [st, repeatFirst, undelimit_delimit]

private abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.src, .item, .tmp, .out]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem isPolyTime_repeatFirst : IsPolyTime repeatFirst :=
  Cslib.Complexity.Host.isPolyTime_reduction
    (c := comp) (cX := .src) (cO := .out) (gX := id)
    (start := .read) (done := .done) (Equiv.refl Bool)
    repeatFirst (Polynomial.C 3 * (Polynomial.X + 1) ^ 2) rfl fun x => by
      simpa using run x

end RepeatFirst

/-! ### Bit-level reframing pass from `reduceToSubsetSum` -/

private def jobStep : Bool → Bool → Bool × List Bool
  | false, b => (true, [true, false, true, b])
  | true, b => (true, [true, b])

private def jobFinish (_ : Bool) : List Bool := [false, false]

private def itemJobsBits : List Bool → List Bool := frameMap jobStep jobFinish false

private theorem scan_job_true (q : List Bool) :
    scan jobStep jobFinish true q = q.flatMap (fun c => [true, c]) ++ [false, false] := by
  induction q with
  | nil => rfl
  | cons c q ih => simp [scan, jobStep, ih]

private theorem scan_job_encodeNat (d : ℕ) :
    scan jobStep jobFinish false (Computability.encodeNat d) =
      bitEncode ([2 * d, 0] : List ℕ) := by
  by_cases hd : d = 0
  · subst hd
    rfl
  · cases hq : Computability.encodeNat d with
    | nil =>
      have hdec := Computability.decode_encodeNat d
      rw [hq] at hdec
      exact absurd hdec.symm hd
    | cons b q =>
      have hdbl : Computability.encodeNat (2 * d) = false :: b :: q := by
        rw [encodeNat_bit0 d (Nat.pos_of_ne_zero hd), hq]
      rw [bitEncode_cons, bitEncode_cons]
      change scan jobStep jobFinish false (b :: q) =
        delimit (Computability.encodeNat (2 * d)) ++ (delimit (Computability.encodeNat 0) ++ [])
      rw [hdbl, TM2Recursive.encodeNat_zero, delimit_eq]
      simp [scan, jobStep, scan_job_true, delimit]

private theorem itemJobsBits_nums (ds : List ℕ) :
    itemJobsBits (ds.flatMap fun d => delimit (Computability.encodeNat d)) =
      bitEncode (ds.map fun d => [2 * d, 0]) := by
  have h1 : (ds.flatMap fun d => delimit (Computability.encodeNat d)) =
      ((ds.map Computability.encodeNat).map delimit).flatten := by
    simp [List.flatMap_def, Function.comp_def]
  rw [itemJobsBits, h1, frameMap_frames, bitEncode_eq_flatMap]
  simp [List.flatMap_def, Function.comp_def, scan_job_encodeNat]

private def jobsBits (y : List Bool) : List Bool :=
  delimit ([true, true, false] ++ delimit (false :: firstFrame y)) ++
    (delimit (false :: delimit (true :: firstFrame y)) ++ itemJobsBits (afterFrame y))

private def duesBits (y : List Bool) : List Bool :=
  delimit (true :: firstFrame y) ++
    (delimit (true :: false :: firstFrame y) ++
      repeatFirst (delimit (delimit (true :: false :: firstFrame y)) ++
        marks [true] (afterFrame y)))

private def mainCode (y : List Bool) : List Bool :=
  delimit (bitEncode ([[0], [1]] : List (List ℕ))) ++
    (delimit (jobsBits y) ++ (delimit (duesBits y) ++ bitEncode ((0, 0) : ℕ × ℕ)))

private def frameOMPT (y : List Bool) : List Bool :=
  if (firstFrame y).isEmpty then bitEncode yesInst
  else if (afterFrame y).isEmpty then bitEncode noInst
  else mainCode y

private def reduceFromPartition : List Bool → List Bool := frameOMPT ∘ reduceToSubsetSum

private theorem isPolyTime_jobsBits : IsPolyTime jobsBits := by
  have h0 :
      IsPolyTime (fun y => delimit ([true, true, false] ++ delimit (false :: firstFrame y))) :=
    (polyAppend (polyConst [true, true, false])
      ((polyAppend (polyConst [false]) polyFirstFrame).comp polyDelimit)).comp polyDelimit
  have h1 : IsPolyTime (fun y => delimit (false :: delimit (true :: firstFrame y))) :=
    (polyAppend (polyConst [false])
      ((polyAppend (polyConst [true]) polyFirstFrame).comp polyDelimit)).comp polyDelimit
  have h2 : IsPolyTime (fun y => itemJobsBits (afterFrame y)) :=
    polyAfterFrame.comp (polyFrameMap jobStep jobFinish false)
  exact polyAppend h0 (polyAppend h1 h2)

private theorem isPolyTime_duesBits : IsPolyTime duesBits := by
  have hd0 : IsPolyTime (fun y => delimit (true :: firstFrame y)) :=
    (polyAppend (polyConst [true]) polyFirstFrame).comp polyDelimit
  have hd1 : IsPolyTime (fun y => delimit (true :: false :: firstFrame y)) :=
    (polyAppend (polyConst [true, false]) polyFirstFrame).comp polyDelimit
  have hm : IsPolyTime (fun y => marks [true] (afterFrame y)) :=
    polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [true]))
  have hrep : IsPolyTime (fun y =>
      repeatFirst (delimit (delimit (true :: false :: firstFrame y)) ++
        marks [true] (afterFrame y))) :=
    (polyAppend (hd1.comp polyDelimit) hm).comp RepeatFirst.isPolyTime_repeatFirst
  exact polyAppend hd0 (polyAppend hd1 hrep)

private theorem isPolyTime_frameOMPT : IsPolyTime frameOMPT := by
  have hmain : IsPolyTime mainCode :=
    polyAppend (polyConst (delimit (bitEncode ([[0], [1]] : List (List ℕ)))))
      (polyAppend (isPolyTime_jobsBits.comp polyDelimit)
        (polyAppend (isPolyTime_duesBits.comp polyDelimit)
          (polyConst (bitEncode ((0, 0) : ℕ × ℕ)))))
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst (bitEncode yesInst))
    (polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst (bitEncode noInst)) hmain)

private theorem mainCode_encodeSS (ds : List ℕ) {s : ℕ} (hs : s ≠ 0) :
    mainCode (Cslib.Complexity.Karp.encodeSS ds s) =
      bitEncode (gadget (ds.map (2 * ·)) (2 * s)) := by
  have h2s : Computability.encodeNat (2 * s) = false :: Computability.encodeNat s :=
    encodeNat_bit0 s (Nat.pos_of_ne_zero hs)
  have h2s1 : Computability.encodeNat (2 * s + 1) = true :: Computability.encodeNat s :=
    encodeNat_bit1 s
  have h4s1 : Computability.encodeNat (4 * s + 1) = true :: false :: Computability.encodeNat s := by
    rw [show 4 * s + 1 = 2 * (2 * s) + 1 by omega, encodeNat_bit1, h2s]
  have hfirst : firstFrame (Cslib.Complexity.Karp.encodeSS ds s) = Computability.encodeNat s :=
    firstFrame_delimit _ _
  have hafter : afterFrame (Cslib.Complexity.Karp.encodeSS ds s) =
      ds.flatMap fun d => delimit (Computability.encodeNat d) :=
    afterFrame_delimit _ _
  have hjobs : jobsBits (Cslib.Complexity.Karp.encodeSS ds s) =
      bitEncode (gadget (ds.map (2 * ·)) (2 * s)).2.1 := by
    simp only [jobsBits, hfirst, hafter, itemJobsBits_nums, gadget]
    rw [bitEncode_cons, bitEncode_cons (a := [0, 2 * s + 1])]
    have h0 : [true, true, false] ++ delimit (false :: Computability.encodeNat s) =
        bitEncode ([1, 2 * s] : List ℕ) := by
      rw [bitEncode_cons, bitEncode_cons]
      change [true, true, false] ++ delimit (false :: Computability.encodeNat s) =
        delimit (Computability.encodeNat 1) ++ (delimit (Computability.encodeNat (2 * s)) ++ [])
      have h1 : delimit (Computability.encodeNat 1) = [true, true, false] := rfl
      rw [h1, h2s, List.append_nil]
    have h1 : false :: delimit (true :: Computability.encodeNat s) =
        bitEncode ([0, 2 * s + 1] : List ℕ) := by
      rw [bitEncode_cons, bitEncode_cons]
      change false :: delimit (true :: Computability.encodeNat s) =
        delimit (Computability.encodeNat 0) ++ (delimit (Computability.encodeNat (2 * s + 1)) ++ [])
      rw [h2s1, TM2Recursive.encodeNat_zero]
      simp [delimit]
    have h2 : (ds.map fun d => [2 * d, 0]) = (ds.map (2 * ·)).map (fun e => [e, 0]) := by
      simp [List.map_map, Function.comp_def]
    rw [h0, h1, h2]
  have hdues : duesBits (Cslib.Complexity.Karp.encodeSS ds s) =
      bitEncode (gadget (ds.map (2 * ·)) (2 * s)).2.2.1 := by
    have hmarks : marks [true] (ds.flatMap fun d => delimit (Computability.encodeNat d)) =
        List.replicate ds.length true := by
      have h1 : (ds.flatMap fun d => delimit (Computability.encodeNat d)) =
          ((ds.map Computability.encodeNat).map delimit).flatten := by
        simp [List.flatMap_def, Function.comp_def]
      rw [h1, marks_frames, List.length_map, List.flatten_replicate_singleton]
    simp only [duesBits, hfirst, hafter, hmarks, repeatFirst_delimit, List.length_replicate,
      gadget, List.length_map]
    rw [bitEncode_cons, bitEncode_cons]
    change delimit (true :: Computability.encodeNat s) ++
        (delimit (true :: false :: Computability.encodeNat s) ++
          (List.replicate ds.length
            (delimit (true :: false :: Computability.encodeNat s))).flatten) =
      delimit (Computability.encodeNat (2 * s + 1)) ++
        (delimit (Computability.encodeNat (2 * (2 * s) + 1)) ++
          bitEncode (List.replicate ds.length (2 * (2 * s) + 1)))
    have h4 : 2 * (2 * s) + 1 = 4 * s + 1 := by omega
    rw [h4, h2s1, h4s1, bitEncode_eq_flatMap, List.flatMap_replicate]
    simp [h4s1]
  change delimit (bitEncode ([[0], [1]] : List (List ℕ))) ++
      (delimit (jobsBits (Cslib.Complexity.Karp.encodeSS ds s)) ++
        (delimit (duesBits (Cslib.Complexity.Karp.encodeSS ds s)) ++
          bitEncode ((0, 0) : ℕ × ℕ))) =
    delimit (bitEncode (gadget (ds.map (2 * ·)) (2 * s)).1) ++
      (delimit (bitEncode (gadget (ds.map (2 * ·)) (2 * s)).2.1) ++
        (delimit (bitEncode (gadget (ds.map (2 * ·)) (2 * s)).2.2.1) ++
          bitEncode (gadget (ds.map (2 * ·)) (2 * s)).2.2.2))
  rw [hjobs, hdues]
  rfl

private theorem reduceFromPartition_correct (x : List Bool) :
    partitionDec x = multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec
      (reduceFromPartition x) := by
  classical
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    have hf : frameOMPT (reduceToSubsetSum x) = bitEncode noInst := by
      rw [reduceToSubsetSum, h, Cslib.Complexity.Karp.noSS, Cslib.Complexity.Karp.encodeSS,
        frameOMPT, firstFrame_delimit, afterFrame_delimit]
      rfl
    simp [partitionDec, reduceFromPartition, h, hf, noInst_dec]
  | some as =>
    by_cases hsum : as.sum = 0
    · have hp : PartitionFeasible as := ⟨[], List.nil_sublist _, by simp [hsum]⟩
      have hf : frameOMPT (reduceToSubsetSum x) = bitEncode yesInst := by
        simp [reduceToSubsetSum, h, hsum, Cslib.Complexity.Karp.encodeSS, frameOMPT,
          firstFrame_delimit, TM2Recursive.encodeNat_zero]
      simp [partitionDec, reduceFromPartition, h, hp, hf, yesInst_dec]
    · have hne_enc : (Computability.encodeNat as.sum).isEmpty = false := by
        cases hq : Computability.encodeNat as.sum with
        | nil =>
          have hdec := Computability.decode_encodeNat as.sum
          rw [hq] at hdec
          exact absurd hdec.symm hsum
        | cons _ _ => rfl
      have hne_as : as ≠ [] := by
        intro hnil; subst hnil; exact hsum rfl
      have hne_r : ((as.map (· * 2)).flatMap fun d =>
          delimit (Computability.encodeNat d)).isEmpty = false := by
        cases as with
        | nil => exact absurd rfl hne_as
        | cons a l =>
          simp only [List.map_cons, List.flatMap_cons]
          cases Computability.encodeNat (a * 2) <;> rfl
      have hf : frameOMPT (reduceToSubsetSum x) =
          bitEncode (gadget ((as.map (· * 2)).map (2 * ·)) (2 * as.sum)) := by
        simp only [reduceToSubsetSum, h, frameOMPT, Cslib.Complexity.Karp.encodeSS,
          firstFrame_delimit, afterFrame_delimit, hne_enc, hne_r, Bool.false_eq_true, ↓reduceIte]
        exact mainCode_encodeSS (as.map (· * 2)) hsum
      rw [reduceFromPartition, Function.comp_apply, hf]
      simp only [partitionDec, h, multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec,
        bitDecode_bitEncode]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        and_iff_right (gadget_wellFormed _ _)]
      have hes_sum : ((as.map (· * 2)).map (2 * ·)).sum = 2 * (2 * as.sum) := by
        have h1 : (as.map (· * 2)).sum = as.sum * 2 := by
          simpa using List.sum_map_mul_right as id 2
        have h2 : ((as.map (· * 2)).map (2 * ·)).sum = 2 * (as.map (· * 2)).sum := by
          simpa using List.sum_map_mul_left (as.map (· * 2)) id 2
        omega
      rw [gadget_feasible_iff (by omega : 1 ≤ 2 * as.sum) hes_sum, feasible_iff_doubled_sublist]
      have hsum2 (s : List ℕ) : (s.map (2 * ·)).sum = 2 * s.sum := by
        simpa using List.sum_map_mul_left s id 2
      constructor
      · rintro ⟨r, hr, hrsum⟩
        exact ⟨r.map (2 * ·), hr.map _, by rw [hsum2, hrsum]⟩
      · rintro ⟨r, hr, hrsum⟩
        obtain ⟨q, hq, rfl⟩ := List.sublist_map_iff.mp hr
        exact ⟨q, hq, by rw [hsum2] at hrsum; omega⟩

/-- **SAT reduces to `OMPT2||L_max`.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Brucker and Knust, *Complexity results for scheduling
problems*; Lawler, Lenstra, and Rinnooy Kan (1981, 1982); Brucker (2007), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesMaximumLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduceFromPartition,
      MembershipMachine.isPolyTime_reduceToSubsetSum.comp isPolyTime_frameOMPT,
      reduceFromPartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness
