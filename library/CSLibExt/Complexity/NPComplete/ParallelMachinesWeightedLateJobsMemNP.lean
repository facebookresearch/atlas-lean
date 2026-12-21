/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Floor

/-!
# Weighted late jobs on identical parallel machines belong to NP

A certificate lists one entry per job in input order. It gives an integer interval only for
jobs promised to be on time. The other jobs pay their weight out of a budget `K`; their actual
intervals need not be encoded, since we can run them one after another past all due dates.
Rounding down the starts of the on-time jobs preserves non-overlap because durations are integers.

The verifier compares frames in lockstep with each input list. Strictly increasing tags let it
recognise distinct positions when it checks all pairs of entries. Each entry gives the budget
spent before and after its job, so the verifier needs only binary comparisons and addition tests.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open UniformMachinesWeightedLateJobs (UniformMachinesWeightedLateJobsInstance
  UniformMachinesWeightedLateJobsFeasible dueDate weight)
open UniformMachinesReleaseMakespan (completion)
open ResourceConstrainedScheduling (consec zip_all_eq_consec blocks_of_decode polyAddEq
  size_decodeNat_le)

open MultiprocessorSchedulingSpeedFactors (toMultiprocessorScheduling)

private abbrev Job (i : UniformMachinesWeightedLateJobsInstance) :=
  MultiprocessorScheduling.Task (toMultiprocessorScheduling i.1.1)

private abbrev processing (i : UniformMachinesWeightedLateJobsInstance) :=
  MultiprocessorScheduling.taskLength (toMultiprocessorScheduling i.1.1)

-- ((tag, machine), (start, finish), spent before, spent after)
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ

private def Compatible (e f : Entry) : Prop :=
  (e.1.1 < f.1.1 → e.2.2.2 ≤ f.2.2.1) ∧
    (e.1.1 ≠ f.1.1 → e.1.2 = f.1.2 → e.2.1.2 ≤ f.2.1.1 ∨ f.2.1.2 ≤ e.2.1.1)

private structure Valid (i : UniformMachinesWeightedLateJobsInstance) (e : Job i → Entry) :
    Prop where
  tags : StrictMono fun t => (e t).1.1
  machine : ∀ t, (e t).1.2 < i.1.1.2.1.length
  budget : ∀ t, (e t).2.2.2 ≤ i.1.1.2.2
  duration : ∀ t, (e t).2.2.1 = (e t).2.2.2 →
    (e t).2.1.1 + processing i t = (e t).2.1.2
  deadline : ∀ t, (e t).2.1.2 ≤ dueDate i t
  charge : ∀ t, (e t).2.2.1 = (e t).2.2.2 ∨ (e t).2.2.1 + weight i t = (e t).2.2.2
  pairs : ∀ t u, Compatible (e t) (e u)

private theorem unit_time {m : ℕ} {i : UniformMachinesWeightedLateJobsInstance}
    (hw : WellFormed m i) (μ : Job i → Fin i.1.1.2.1.length) (S : Job i → ℚ) (t : Job i) :
    completion i.1.1 μ S t = S t + processing i t := by
  have h := hw.2 _ (List.get_mem i.1.1.2.1 (μ t))
  rw [completion, MultiprocessorSchedulingSpeedFactors.speed, h]
  simp [MultiprocessorScheduling.taskLength,
    MultiprocessorSchedulingSpeedFactors.toMultiprocessorScheduling]

-- The intervals charged to a set of jobs are ordered and fit in its budget.
private theorem paid_le {i : UniformMachinesWeightedLateJobsInstance} {e : Job i → Entry}
    (v : Valid i e) (s : Finset (Job i)) (paid : ∀ t ∈ s, (e t).2.2.1 ≠ (e t).2.2.2)
    (k : ℕ) (bound : ∀ t ∈ s, (e t).2.2.2 ≤ k) : ∑ t ∈ s, weight i t ≤ k := by
  induction s using Finset.induction_on_max generalizing k with
  | empty => simp
  | insert t s ht ih =>
    have hnot : t ∉ s := fun h => lt_irrefl _ (ht t h)
    have hs := ih (fun u hu => paid u (Finset.mem_insert_of_mem hu)) (e t).2.2.1
      fun u hu => (v.pairs u t).1 (v.tags (ht u hu))
    have hpay := (v.charge t).resolve_left (paid t (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert hnot, add_comm]
    exact (Nat.add_le_add_right hs _).trans (hpay.le.trans (bound t (Finset.mem_insert_self _ _)))

private theorem sound {m : ℕ} {i : UniformMachinesWeightedLateJobsInstance}
    (hw : WellFormed m i) {e : Job i → Entry} (v : Valid i e) :
    UniformMachinesWeightedLateJobsFeasible i := by
  let μ : Job i → Fin i.1.1.2.1.length := fun t => ⟨(e t).1.2, v.machine t⟩
  let free (t : Job i) := (e t).2.2.1 = (e t).2.2.2
  let D := i.1.2.sum
  let P := i.1.1.1.sum
  let S (t : Job i) := if (e t).2.2.1 = (e t).2.2.2 then (e t).2.1.1 else D + t.val * P
  have onTime (t : Job i) (ht : free t) : S t + processing i t ≤ dueDate i t := by
    rw [show S t = (e t).2.1.1 from ite_eq_left ht, v.duration t ht]
    exact v.deadline t
  have before (t u : Job i) (ht : free t) (hu : ¬free u) : S t + processing i t ≤ S u := by
    have hd : dueDate i t ≤ D := by
      unfold dueDate
      rw [List.getD_eq_getElem _ _ (show t.val < i.1.2.length by rw [hw.1.1.2.2.2]; exact t.isLt)]
      exact List.le_sum_of_mem (List.getElem_mem _)
    rw [show S u = D + u.val * P from ite_eq_right hu]
    exact ((onTime t ht).trans hd).trans (Nat.le_add_right _ _)
  have later (t u : Job i) (ht : ¬free t) (hu : ¬free u) (hlt : t < u) :
      S t + processing i t ≤ S u := by
    have hp : processing i t ≤ P := List.le_sum_of_mem (List.get_mem _ _)
    rw [show S t = D + t.val * P from ite_eq_right ht,
      show S u = D + u.val * P from ite_eq_right hu, add_assoc]
    apply Nat.add_le_add_left
    exact (Nat.add_le_add_left hp _).trans (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt)
  let R (t : Job i) := (S t : ℚ)
  refine ⟨μ, R, ?_, fun t => Nat.cast_nonneg _, ?_⟩
  · intro t u hne heq
    rw [unit_time hw, unit_time hw]
    have sep : S t + processing i t ≤ S u ∨ S u + processing i u ≤ S t := by
      by_cases ht : free t <;> by_cases hu : free u
      · have h := (v.pairs t u).2 (v.tags.injective.ne hne) (congrArg Fin.val heq)
        rw [show S t = (e t).2.1.1 from ite_eq_left ht, show S u = (e u).2.1.1 from ite_eq_left hu,
          v.duration t ht, v.duration u hu]
        exact h
      · exact .inl (before t u ht hu)
      · exact .inr (before u t hu ht)
      · exact (lt_or_gt_of_ne hne).imp (later t u ht hu) (later u t hu ht)
    unfold R
    exact_mod_cast sep
  · refine paid_le v _ ?_ _ (fun t _ => v.budget t)
    intro t ht hfree
    have hlt := (Finset.mem_filter.mp ht).2
    rw [unit_time hw] at hlt
    exact hlt.not_ge (by unfold R; exact_mod_cast onTime t hfree)

-- In a short certificate both endpoints are at most the job's due date.
private theorem complete {m : ℕ} {i : UniformMachinesWeightedLateJobsInstance}
    (hw : WellFormed m i) (hf : UniformMachinesWeightedLateJobsFeasible i) :
    ∃ e : Job i → Entry, Valid i e ∧ ∀ t, (e t).1.1 = t.val ∧ (e t).2.1.1 ≤ dueDate i t ∧
      (e t).2.2.1 ≤ i.1.1.2.2 := by
  obtain ⟨μ, S, hsep, hpos, hk⟩ := hf
  let late (t : Job i) := (dueDate i t : ℚ) < completion i.1.1 μ S t
  let cost (t : Job i) := if (dueDate i t : ℚ) < completion i.1.1 μ S t then weight i t else 0
  let pre (t : Job i) := ∑ u ∈ Finset.Iio t, cost u
  let post (t : Job i) := ∑ u ∈ Finset.Iic t, cost u
  have step (t : Job i) : post t = pre t + cost t := by
    unfold pre post
    rw [← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
  have limit (t : Job i) : post t ≤ i.1.1.2.2 := by
    rw [Finset.sum_filter] at hk
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hk
  let start (t : Job i) := if (dueDate i t : ℚ) < completion i.1.1 μ S t then 0 else ⌊S t⌋₊
  let stop (t : Job i) := if (dueDate i t : ℚ) < completion i.1.1 μ S t then 0
    else ⌊S t⌋₊ + processing i t
  have rounded (t : Job i) : ((⌊S t⌋₊ + processing i t : ℕ) : ℚ) ≤ completion i.1.1 μ S t := by
    rw [unit_time hw, Nat.cast_add]
    exact add_le_add_left (Nat.floor_le (hpos t)) _
  have deadline (t : Job i) : stop t ≤ dueDate i t := by
    by_cases ht : late t
    · rw [show stop t = 0 from ite_eq_left ht]; exact Nat.zero_le _
    rw [show stop t = ⌊S t⌋₊ + processing i t from ite_eq_right ht]
    exact_mod_cast (rounded t).trans (le_of_not_gt ht)
  let e (t : Job i) : Entry := ((t.val, (μ t).val), (start t, stop t), pre t, post t)
  refine ⟨e, ⟨fun _ _ h => h, fun t => (μ t).isLt, limit, ?_, deadline, ?_, ?_⟩, ?_⟩
  · intro t h
    change pre t = post t at h
    have ht : ¬late t := by
      intro hl
      have hwpos : 0 < weight i t := by
        unfold weight
        rw [List.getD_eq_getElem _ _ (show t.val < i.2.length by rw [hw.1.2.1]; exact t.isLt)]
        exact hw.1.2.2.2.1 _ (List.getElem_mem _)
      rw [step, show cost t = weight i t from ite_eq_left hl] at h
      omega
    change start t + processing i t = stop t
    rw [show start t = ⌊S t⌋₊ from ite_eq_right ht, show stop t = _ from ite_eq_right ht]
  · intro t
    change pre t = post t ∨ pre t + weight i t = post t
    rw [step]
    unfold cost
    split <;> simp
  · intro t u
    constructor
    · intro htu
      exact Finset.sum_le_sum_of_subset fun a ha => Finset.mem_Iio.mpr
        (lt_of_le_of_lt (Finset.mem_Iic.mp ha) (show t < u from htu))
    · intro hne hmch
      change stop t ≤ start u ∨ stop u ≤ start t
      by_cases ht : late t
      · exact .inl ((show stop t = 0 from ite_eq_left ht).le.trans (Nat.zero_le _))
      by_cases hu : late u
      · exact .inr ((show stop u = 0 from ite_eq_left hu).le.trans (Nat.zero_le _))
      rw [show start t = ⌊S t⌋₊ from ite_eq_right ht, show start u = ⌊S u⌋₊ from ite_eq_right hu,
        show stop t = _ from ite_eq_right ht, show stop u = _ from ite_eq_right hu]
      exact (hsep t u (fun h => hne (congrArg Fin.val h)) (Fin.ext hmch)).imp
        (fun h => Nat.le_floor ((rounded t).trans h)) (fun h => Nat.le_floor ((rounded u).trans h))
  · intro t
    refine ⟨rfl, le_trans (show start t ≤ stop t by unfold start stop; split <;> simp) (deadline t),
      le_trans (show pre t ≤ post t by rw [step]; exact Nat.le_add_right _ _) (limit t)⟩

/-! ### Reading the certificate on the original bit strings -/

private def readEntry (q : List Bool) : Entry :=
  let pair := fun b => (decodeNat (firstFrame b), decodeNat (afterFrame b))
  (pair (firstFrame q), pair (firstFrame (afterFrame q)), pair (afterFrame (afterFrame q)))

private theorem readEntry_eq {q : List Bool} {e : Entry} (h : bitDecode q = some e) :
    readEntry q = e := by
  obtain ⟨h₁, h₂₃⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂₃
  obtain ⟨ha, hb⟩ := decode_pair_fields h₁
  obtain ⟨hc, hd⟩ := decode_pair_fields h₂
  obtain ⟨hf, hg⟩ := decode_pair_fields h₃
  simp only [readEntry, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
    Option.some.inj hd, Option.some.inj hf, Option.some.inj hg]

-- Padding the ends with empty frames makes the two lists equally long, even with no jobs.
private def ordered (_ p q : List Bool) : Bool :=
  p.isEmpty || q.isEmpty || decide ((readEntry p).1.1 < (readEntry q).1.1)

private theorem ordered_iff {w : List Bool} {C : List Entry} (hw : bitDecode w = some C) :
    all2 ordered [] (delimit [] ++ w) (w ++ delimit []) = true ↔
      C.Pairwise (fun a b => a.1.1 < b.1.1) := by
  have aux {bs : List (List Bool)} {es : List Entry}
      (hf : List.Forall₂ (fun b e => bitDecode b = some e) bs es)
      {p : List Bool} {a : Entry} (hp : bitDecode p = some a) :
      consec (ordered []) p bs = true ↔ ((a :: es).map fun e => e.1.1).IsChain (· < ·) := by
    induction hf generalizing a p with
    | nil => simp [consec, ordered]
    | @cons q b qs es hq _ ih =>
      have ne {r : List Bool} {z : Entry} (hr : bitDecode r = some z) : r.isEmpty = false := by
        cases r with
        | nil => contradiction
        | cons => rfl
      rw [consec, Bool.and_eq_true, ih hq]
      simp [ordered, ne hp, ne hq, readEntry_eq hp, readEntry_eq hq, List.isChain_cons_cons]
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode hw
  rw [← List.pairwise_map (f := fun e : Entry => e.1.1) (R := (· < ·)),
    ← List.isChain_iff_pairwise]
  have h := all2_frames ordered [] ([] :: bs) (bs ++ [[]])
  rw [zip_all_eq_consec] at h
  simp only [List.map_cons, List.map_append, List.flatten_append, List.flatten_cons,
    List.map_nil, List.flatten_nil, List.append_nil, List.length_append, List.length_cons,
    List.length_nil, decide_true, Bool.true_and] at h
  rw [h]
  cases hf with
  | nil => simp [consec, ordered]
  | cons hp hs => simpa [consec, ordered] using aux hs hp

-- Each input list must be positive, have the right length, and pass its per-job test.
private def scanJobs (test : Entry → ℕ → Bool) (w xs : List Bool) : Bool :=
  all2 (fun _ q x => decide (0 < decodeNat x) && test (readEntry q) (decodeNat x)) [] w xs

private theorem scanJobs_iff {n : ℕ} {e : Fin n → Entry} {w xs : List Bool} {l : List ℕ}
    (hw : bitDecode w = some (List.ofFn e)) (hx : bitDecode xs = some l)
    (test : Entry → ℕ → Bool) : scanJobs test w xs = true ↔
      l.length = n ∧ (∀ a ∈ l, 0 < a) ∧ ∀ t, test (e t) (l.getD t 0) = true := by
  rw [scanJobs, all2_decode (Q := fun a x => decide (0 < x) && test a x) hw hx
    (fun q x a b hq h => by rw [readEntry_eq hq, Option.some.inj h]),
    Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, List.all_eq_true]
  constructor
  · rintro ⟨hlen, h⟩
    have each (j : ℕ) (hj : j < n) : 0 < l[j]'(by omega) ∧ test (e ⟨j, hj⟩) l[j] = true := by
      have hj' : j < ((List.ofFn e).zip l).length := by simpa [← hlen] using hj
      have h' := h _ (List.getElem_mem hj')
      simpa only [List.getElem_zip, List.getElem_ofFn, Bool.and_eq_true, decide_eq_true_eq] using h'
    refine ⟨hlen.symm, ?_, fun t => ?_⟩
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (each j (by omega)).1
    · rw [List.getD_eq_getElem _ _ (show t.val < l.length by omega)]
      exact (each t t.isLt).2
  · rintro ⟨hlen, hpos, h⟩
    refine ⟨hlen.symm, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, List.length_ofFn, lt_min_iff] at hj
    have ht := h ⟨j, hj.1⟩
    rw [List.getD_eq_getElem _ _ hj.2] at ht
    simp only [List.getElem_zip, List.getElem_ofFn, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hpos _ (List.getElem_mem hj.2), ht⟩

private def durationOK (e : Entry) (p : ℕ) : Bool :=
  !decide (e.2.2.1 = e.2.2.2) || decide (e.2.1.1 + p = e.2.1.2)

private def dueOK (e : Entry) (d : ℕ) : Bool := !decide (d < e.2.1.2)

private def costOK (e : Entry) (a : ℕ) : Bool :=
  decide (e.2.2.1 = e.2.2.2) || decide (e.2.2.1 + a = e.2.2.2)

private def pairOK (e f : Entry) : Bool :=
  (!decide (e.1.1 < f.1.1) || !decide (f.2.2.1 < e.2.2.2)) &&
    (decide (e.1.1 = f.1.1) || !decide (e.1.2 = f.1.2) || !decide (f.2.1.1 < e.2.1.2) ||
      !decide (e.2.1.1 < f.2.1.2))

private theorem pairOK_iff (e f : Entry) : pairOK e f = true ↔ Compatible e f := by
  simp [pairOK, Compatible]
  omega

private def unitSpeed (_ s : List Bool) : Bool :=
  decide (decodeNat (firstFrame s) = 1) && decide (decodeNat (afterFrame s) = 1)

private def inBounds (m : ℕ) (k q : List Bool) : Bool :=
  decide ((readEntry q).1.2 < m) && !decide (decodeNat k < (readEntry q).2.2.2)

private def pairRaw (p q : List Bool) : Bool := pairOK (readEntry p) (readEntry q)

private def check (m : ℕ) (x w : List Bool) : Bool :=
  let base := firstFrame (firstFrame x)
  let speeds := firstFrame (afterFrame base)
  let k := afterFrame (afterFrame base)
  scanJobs durationOK w (firstFrame base) && scanJobs dueOK w (afterFrame (firstFrame x)) &&
    scanJobs costOK w (afterFrame x) && frameCountEq (encodeNat m) speeds &&
    allF unitSpeed [] speeds && decide (0 < decodeNat k) && allF (inBounds m) k w &&
    all2 ordered [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun c p => allF pairRaw p c) w w

private def verify (m : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := UniformMachinesWeightedLateJobsInstance) q.1).isSome &&
    (bitDecode (α := List Entry) q.2).isSome && check m q.1 q.2

private theorem check_iff {x w : List Bool} {i : UniformMachinesWeightedLateJobsInstance}
    {e : Job i → Entry} (hx : bitDecode x = some i) (hw : bitDecode w = some (List.ofFn e))
    (m : ℕ) : check m x w = true ↔ WellFormed m i ∧ Valid i e := by
  obtain ⟨ha, hwgt⟩ := decode_pair_fields hx
  obtain ⟨hb, hd⟩ := decode_pair_fields ha
  obtain ⟨hp, hc⟩ := decode_pair_fields hb
  obtain ⟨hs, hk⟩ := decode_pair_fields hc
  have hspeed := allF_decode (P := unitSpeed) (c := [])
    (Q := fun s => decide (s.1 = 1) && decide (s.2 = 1)) hs (fun b s h => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields h
      rw [unitSpeed, Option.some.inj h₁, Option.some.inj h₂])
  have hbounds := allF_decode (P := inBounds m) (c := afterFrame (afterFrame
      (firstFrame (firstFrame x))))
    (Q := fun a => decide (a.1.2 < m) && !decide (i.1.1.2.2 < a.2.2.2)) hw (fun q a h => by
      rw [inBounds, readEntry_eq h, Option.some.inj hk])
  have hpairs := allF_decode (P := fun c p => allF pairRaw p c) (c := w)
    (Q := fun a => (List.ofFn e).all (pairOK a)) hw (fun p a h =>
      allF_decode hw fun q b h' => by rw [pairRaw, readEntry_eq h, readEntry_eq h'])
  have htime (t : Job i) : i.1.1.1.getD t 0 = processing i t := by
    rw [List.getD_eq_getElem _ _ (show t.val < i.1.1.1.length from t.isLt)]
    rfl
  have hdur (a : Entry) (p : ℕ) : durationOK a p = true ↔
      (a.2.2.1 = a.2.2.2 → a.2.1.1 + p = a.2.1.2) := by
    simp [durationOK, imp_iff_not_or]
  simp only [check, Bool.and_assoc, Bool.and_eq_true, scanJobs_iff hw hp, scanJobs_iff hw hd,
    scanJobs_iff hw hwgt, frameCountEq_decode hs, decode_encodeNat, hspeed, hbounds,
    ordered_iff hw, hpairs, Option.some.inj hk, decide_eq_true_eq, List.all_eq_true,
    List.pairwise_ofFn, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    hdur, htime, dueOK, costOK, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, pairOK_iff]
  constructor
  · rintro ⟨⟨-, hpp, ht⟩, ⟨hdl, hdp, hdd⟩, ⟨hwl, hwp, hcost⟩, hm, hone, hkp, hbound,
      htag, hpair⟩
    have hu : ∀ s ∈ i.1.1.2.1, s = (1, 1) := fun s h => Prod.ext (hone s h).1 (hone s h).2
    have hsp : ∀ s ∈ i.1.1.2.1, 0 < s.1 ∧ 0 < s.2 := fun s h => by rw [hu s h]; decide
    exact ⟨⟨⟨⟨hpp, hm, hsp, hdl⟩, hwl, hdp, hwp, hkp⟩, hu⟩, htag,
      fun t => (hbound t).1.trans_eq hm.symm, fun t => (hbound t).2, ht, hdd, hcost, hpair⟩
  · rintro ⟨⟨⟨⟨hpp, hm, -, hdl⟩, hwl, hdp, hwp, hkp⟩, hu⟩, v⟩
    exact ⟨⟨rfl, hpp, v.duration⟩, ⟨hdl, hdp, v.deadline⟩, ⟨hwl, hwp, v.charge⟩, hm,
      fun s h => by rw [hu s h]; exact ⟨rfl, rfl⟩, hkp,
      fun t => ⟨(v.machine t).trans_eq hm, v.budget t⟩, v.tags, v.pairs⟩

private theorem check_sound {m : ℕ} {x w : List Bool}
    {i : UniformMachinesWeightedLateJobsInstance} (hx : bitDecode x = some i)
    (hv : verify m (x, w) = true) : WellFormed m i ∧ UniformMachinesWeightedLateJobsFeasible i := by
  cases hw : bitDecode (α := List Entry) w with
  | none => simp [verify, hw] at hv
  | some C =>
    have hc : check m x w = true := by simpa [verify, hx, hw] using hv
    obtain ⟨ha, -⟩ := decode_pair_fields hx
    obtain ⟨hb, -⟩ := decode_pair_fields ha
    obtain ⟨hp, -⟩ := decode_pair_fields hb
    induction C using List.ofFnRec with
    | h n e =>
      have hn : n = (toMultiprocessorScheduling i.1.1).1.length := by
        have h := hc
        simp only [check, Bool.and_assoc, Bool.and_eq_true, scanJobs_iff hw hp] at h
        exact h.1.1.symm
      subst n
      obtain ⟨hwf, v⟩ := (check_iff hx hw m).mp hc
      exact ⟨hwf, sound hwf v⟩

/-! ### Polynomial running time -/

private theorem polyPairRaw : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have tag := (F.comp F).comp F
  have tag' := (A.comp F).comp F
  have machine := (F.comp F).comp A
  have machine' := (A.comp F).comp A
  have interval := (F.comp A).comp F
  have interval' := (A.comp A).comp F
  have post := ((F.comp A).comp A).comp A
  have pre' := ((A.comp A).comp A).comp F
  exact combine Bool.and
    (combine Bool.or (polyNotB (polyNatLt tag tag')) (polyNotB (polyNatLt pre' post)))
    (combine Bool.or (combine Bool.or
      (combine Bool.or (polyNatEq tag tag') (polyNotB (polyNatEq machine machine')))
      (polyNotB (polyNatLt (interval'.comp F) (interval.comp A))))
      (polyNotB (polyNatLt (interval.comp F) (interval'.comp A))))

private theorem polyScanJobs {test : Entry → ℕ → Bool} {w xs : List Bool → List Bool}
    (ht : IsPolyTime fun s => test (readEntry (firstFrame (afterFrame s)))
      (decodeNat (afterFrame (afterFrame s)))) (hw : IsPolyTime w) (hx : IsPolyTime xs) :
    IsPolyTime fun s => scanJobs test (w s) (xs s) :=
  polyAll2 (P := fun _ q x => decide (0 < decodeNat x) && test (readEntry q) (decodeNat x))
    (combine Bool.and (polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame)) ht)
    (polyConst []) hw hx

private theorem polyCheck (m : ℕ) {x w : List Bool → List Bool} (hx : IsPolyTime x)
    (hw : IsPolyTime w) : IsPolyTime fun s => check m (x s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have z := polyConst []
  have base := (hx.comp F).comp F
  have speeds := (base.comp A).comp F
  have k := (base.comp A).comp A
  -- In a scan, the entry and the number are the second and third fields.
  have q := A.comp F
  have b := A.comp A
  have interval := (q.comp A).comp F
  have budget := (q.comp A).comp A
  have unchanged := polyNatEq (budget.comp F) (budget.comp A)
  have hp := polyScanJobs (test := durationOK) (combine Bool.or (polyNotB unchanged)
    (polyAddEq (interval.comp F) b (interval.comp A))) hw (base.comp F)
  have hd := polyScanJobs (test := dueOK) (polyNotB (polyNatLt b (interval.comp A))) hw
    ((hx.comp F).comp A)
  have hcost := polyScanJobs (test := costOK) (combine Bool.or unchanged
    (polyAddEq (budget.comp F) b (budget.comp A))) hw (hx.comp A)
  have hu := polyAllF (P := unitSpeed) (combine Bool.and
    (polyNatEq (A.comp F) (polyConst [true])) (polyNatEq (A.comp A) (polyConst [true]))) z speeds
  have hb : IsPolyTime fun s => inBounds m (firstFrame s) (afterFrame s) := by
    have machine := polyNatLt ((A.comp F).comp A) (polyConst (encodeNat m))
    simp only [decode_encodeNat] at machine
    exact combine Bool.and machine (polyNotB (polyNatLt F (((A.comp A).comp A).comp A)))
  have ho := polyAll2 (P := ordered) (combine Bool.or
    (combine Bool.or (q.comp polyIsEmpty) (b.comp polyIsEmpty))
    (polyNatLt ((q.comp F).comp F) ((b.comp F).comp F))) z (polyPack z hw)
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hw (polyConst (delimit [])))
  have hpair := polyAllF (P := fun c p => allF pairRaw p c) (polyAllF polyPairRaw A F) hw hw
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hp hd) hcost)
      (polyFrameCountEq (polyConst (encodeNat m)) speeds)) hu) (polyNatLt z k))
      (polyAllF hb k hw)) ho) hpair

private theorem polyVerify (m : ℕ) : IsPolyTime (verify m) := by
  open Cslib.Complexity.PolynomialEncoding.StreamScan in
    have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp unframe
    have w := polyAfterFrame.comp unframe
    have n := polyDecodable_nat
    have ns := polyDecodable_list n
    have pair := polyDecodable_prod n n
    have input : PolyDecodable UniformMachinesWeightedLateJobsInstance :=
      polyDecodable_prod (polyDecodable_prod (polyDecodable_prod ns
        (polyDecodable_prod (polyDecodable_list pair) n)) ns) ns
    have cert : PolyDecodable (List Entry) :=
      polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair pair))
    refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (cert _ w))
      (polyCheck m x w)) ?_
    rintro ⟨a, b⟩
    simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Certificate size and membership -/

private theorem short {x : List Bool} {i : UniformMachinesWeightedLateJobsInstance}
    {m : ℕ} (hx : bitDecode x = some i) (hw : WellFormed m i) {e : Job i → Entry}
    (v : Valid i e) (small : ∀ t, (e t).1.1 = t.val ∧ (e t).2.1.1 ≤ dueDate i t ∧
      (e t).2.2.1 ≤ i.1.1.2.2) :
    (bitEncode (List.ofFn e)).length ≤ 45 * (x.length + 1) ^ 2 := by
  obtain ⟨ha, -⟩ := decode_pair_fields hx
  obtain ⟨hb, hd⟩ := decode_pair_fields ha
  obtain ⟨hp, hc⟩ := decode_pair_fields hb
  obtain ⟨hs, hk⟩ := decode_pair_fields hc
  have la := length_frames x
  have lb := length_frames (firstFrame x)
  have lc := length_frames (firstFrame (firstFrame x))
  have ld := length_frames (afterFrame (firstFrame (firstFrame x)))
  have jobs : i.1.1.1.length ≤ x.length :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp).trans (by omega)
  have machines : i.1.1.2.1.length ≤ x.length :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hs).trans (by omega)
  have bound : i.1.1.2.2.size ≤ x.length + 1 := by
    have h := size_decodeNat_le (afterFrame (afterFrame (firstFrame (firstFrame x))))
    rw [Option.some.inj hk] at h
    exact h.trans (by omega)
  have dates := sum_le_of_decode (fun d : ℕ => d.size - 1) (fun b d h => by
    have l := size_decodeNat_le b
    rw [Option.some.inj h] at l
    omega) hd
  have data (a : Entry) (h : a ∈ List.ofFn e) : (bitEncode a).length ≤ 15 * (x.length + 1) + 7 := by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp h
    obtain ⟨htag, hstart, hpre⟩ := small t
    have htag' : (e t).1.1.size ≤ x.length := by
      rw [htag]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (t.isLt.le.trans jobs)
    have hmachine : (e t).1.2.size ≤ x.length :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((v.machine t).le.trans machines)
    have hdate : (dueDate i t).size ≤ x.length + 1 := by
      have hmem : dueDate i t ∈ i.1.2 := by
        unfold dueDate
        rw [List.getD_eq_getElem _ _ (show t.val < i.1.2.length by rw [hw.1.1.2.2.2]; exact t.isLt)]
        exact List.getElem_mem _
      have hle : (dueDate i t).size - 1 ≤ (i.1.2.map fun d => d.size - 1).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      have := hle.trans dates
      omega
    have h₁ := (Nat.size_le_size hstart).trans hdate
    have h₂ := (Nat.size_le_size (v.deadline t)).trans hdate
    have h₃ := (Nat.size_le_size hpre).trans bound
    have h₄ := (Nat.size_le_size (v.budget t)).trans bound
    change (delimit (bitEncode (e t).1) ++ (delimit (bitEncode (e t).2.1) ++
      bitEncode (e t).2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have h := MaximumWeightConnectedSubgraph.length_encode_list_le _ _ data
  rw [List.length_ofFn] at h
  exact h.trans ((Nat.mul_le_mul_right _ jobs).trans (by ring_nf; omega))

-- The same verifier also works for zero machines, but the problem asks for positive `m`.
set_option linter.unusedVariables false in
/-- **IDENTICAL PARALLEL MACHINE SCHEDULING, weighted number of late jobs (`Pm||Σw_iU_i`), belongs
to NP for every fixed number `m ≥ 1` of machines.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem parallelMachinesWeightedLateJobs_mem_NP (m : ℕ) (hm : 1 ≤ m) :
    parallelMachinesWeightedLateJobsDec m ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 45 * (Polynomial.X + 1) ^ 2, verify m, polyVerify m, fun x => ?_⟩
  cases hx : bitDecode (α := UniformMachinesWeightedLateJobsInstance) x with
  | none => simp [parallelMachinesWeightedLateJobsDec, verify, hx]
  | some i =>
    simp only [parallelMachinesWeightedLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨e, v, small⟩ := complete hw hf
      refine ⟨bitEncode (List.ofFn e), by simpa using short hx hw v small, ?_⟩
      have h := (check_iff hx (bitDecode_bitEncode (List.ofFn e)) m).mpr ⟨hw, v⟩
      simp [verify, hx, bitDecode_bitEncode, h]
    · rintro ⟨w, -, hv⟩
      exact check_sound hx hv

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs
