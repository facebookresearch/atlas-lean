/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTimeDefs

import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

/-!
# Parallel processor total flow time belongs to NP

* `parallelProcessorTotalFlowTime_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_add_le)
open TotalCompletionTimeWithReleaseTimes (taskLength releaseTime)

-- Start time, processor, completion time, flow time, and remaining total flow time.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev Row.start (a : Row) := a.1
private abbrev Row.proc (a : Row) := a.2.1
private abbrev Row.finish (a : Row) := a.2.2.1
private abbrev Row.flow (a : Row) := a.2.2.2.1
private abbrev Row.total (a : Row) := a.2.2.2.2

private def sentinel : Row := (0, 0, 0, 0, 0)

private def localOK (m : ℕ) (job : ℕ × ℕ) (a : Row) : Prop :=
  0 < job.1 ∧ 0 < job.2 ∧ a.proc < m ∧ job.2 ≤ a.start ∧
    a.start + job.1 = a.finish ∧ job.2 + a.flow = a.finish

private def pairOK (a b : Row) : Prop :=
  a.total = b.total ∨ a.proc ≠ b.proc ∨ a.finish ≤ b.start ∨ b.finish ≤ a.start

private def stepOK (a b : Row) : Prop :=
  a.flow = 0 ∨ a.flow + b.total = a.total

private instance (a b : Row) : Decidable (stepOK a b) := by
  unfold stepOK
  infer_instance

private def headTotal (w : List Row) : ℕ := (w.headD sentinel).total

private def steps (a : Row) (rows : List Row) : Bool :=
  ((a :: rows).zip (rows ++ [sentinel])).all fun p => decide (stepOK p.1 p.2)

private theorem steps_cons (a b : Row) (rows : List Row) :
    steps a (b :: rows) = (decide (stepOK a b) && steps b rows) := rfl

private theorem steps_head (rows : List Row) (a : Row) (h : steps a rows = true) :
    stepOK a (rows.headD sentinel) := by
  cases rows with
  | nil => simpa [steps] using h
  | cons b rows =>
    rw [steps_cons, Bool.and_eq_true] at h
    exact of_decide_eq_true h.1

private theorem steps_sound (a : Row) (rows : List Row)
    (h : steps a rows = true) (hpos : ∀ b ∈ rows, 0 < b.flow) :
    headTotal rows = (rows.map Row.flow).sum ∧
    rows.Pairwise (fun b c => c.total < b.total) ∧
    ∀ b ∈ rows, b.total ≤ headTotal rows := by
  induction rows generalizing a with
  | nil => simp [headTotal, sentinel]
  | cons b rows ih =>
    rw [steps_cons, Bool.and_eq_true] at h
    have htail := h.2
    have hb := hpos b (by simp)
    have he : b.flow + headTotal rows = b.total :=
      (steps_head rows b htail).resolve_left (Nat.ne_of_gt hb)
    obtain ⟨hs, hp, hm⟩ := ih b htail (fun c hc => hpos c (List.mem_cons_of_mem _ hc))
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun c hc => ?_, hp⟩, ?_⟩
    · change b.total = ((b :: rows).map Row.flow).sum
      simpa only [List.map_cons, List.sum_cons, ← hs] using he.symm
    · have := hm c hc
      omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact le_rfl
      · change c.total ≤ b.total
        have := hm c hc
        omega

private def verified (i : ParallelProcessorTotalFlowTimeInstance) (rows : List Row) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧
    (∃ hlen : i.1.length = rows.length,
      ∀ t : Fin i.1.length, localOK i.2.1 (i.1.get t) (rows.get (t.cast hlen))) ∧
    steps sentinel rows = true ∧ headTotal rows ≤ i.2.2 ∧
    (∀ a ∈ rows, ∀ b ∈ rows, pairOK a b)

private theorem verifiedTests :
    Tests (fun q : ParallelProcessorTotalFlowTimeInstance × List Row => verified q.1 q.2) := by
  -- Both the job checks and the running totals compare lists of equal length in lockstep.
  have jobs (m : ℕ) (js : List (ℕ × ℕ)) (rows : List Row) :
      (∃ h : js.length = rows.length,
        ∀ t : Fin js.length, localOK m (js.get t) (rows.get (t.cast h))) ↔
      List.Forall₂ (localOK m) js rows := by
    rw [List.forall₂_iff_get]
    exact ⟨fun ⟨h, f⟩ => ⟨h, fun j hj _ => f ⟨j, hj⟩⟩,
      fun ⟨h, f⟩ => ⟨h, fun t => f t t.isLt (t.cast h).isLt⟩⟩
  have totals (rows : List Row) : steps sentinel rows = true ↔
      List.Forall₂ stepOK (sentinel :: rows) (rows ++ [sentinel]) := by
    simp [steps, List.all_eq_true, List.forall₂_iff_zip, Prod.forall]
  simp only [verified, jobs, totals, headTotal, List.headD_eq_getD]
  unfold localOK stepOK pairOK Row.start Row.proc Row.finish Row.flow Row.total
  repeat' first
    | apply Tests.both
    | apply BusRouting.Reads.zip
    | apply BusRouting.Reads.cons
    | apply BusRouting.Reads.snoc
    | apply Reads.all
    | apply BusRouting.Tests.or
    | apply Tests.neg
    | apply Reads.lt
    | apply Reads.le
    | apply Reads.eq
    | exact source
    | apply Reads.left
    | apply Reads.right
    | apply Reads.getD
    | apply Reads.add
    | exact fixed _

private theorem feasible_of_verified {i : ParallelProcessorTotalFlowTimeInstance}
    {rows : List Row} (h : verified i rows) :
    WellFormed i ∧ ParallelProcessorTotalFlowTimeFeasible i := by
  obtain ⟨hm, hk, ⟨hlen, hlocal⟩, hsteps, hbound, hpairs⟩ := h
  let row (t : Fin i.1.length) : Row := rows.get (t.cast hlen)
  have hl (t : Fin i.1.length) : localOK i.2.1 (i.1.get t) (row t) := hlocal t
  have hmem (t : Fin i.1.length) : row t ∈ rows := List.get_mem _ _
  have hex (a : Row) (ha : a ∈ rows) : ∃ t, row t = a := by
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨t, hlen ▸ ht⟩, he⟩
  have hpos (a : Row) (ha : a ∈ rows) : 0 < a.flow := by
    obtain ⟨t, rfl⟩ := hex a ha
    obtain ⟨hl, _, _, hr, he, hf⟩ := hl t
    omega
  obtain ⟨hsum, hord, _⟩ := steps_sound sentinel rows hsteps hpos
  have hdistinct {t u : Fin i.1.length} (hne : t ≠ u) : (row t).total ≠ (row u).total := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ne_of_gt (List.pairwise_iff_get.mp hord (t.cast hlen) (u.cast hlen) hlt)
    · exact ne_of_lt (List.pairwise_iff_get.mp hord (u.cast hlen) (t.cast hlen) hlt)
  refine ⟨⟨?_, hm, hk⟩, fun t => (row t).start, fun t => ⟨(row t).proc, (hl t).2.2.1⟩,
    ?_, fun t => (hl t).2.2.2.1, ?_⟩
  · intro j hj
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hj
    exact ⟨(hl ⟨t, ht⟩).1, (hl ⟨t, ht⟩).2.1⟩
  · intro t u hne heq
    have hp := hpairs _ (hmem t) _ (hmem u)
    have hproc : (row t).proc = (row u).proc := congrArg Fin.val heq
    have hover := ((hp.resolve_left (hdistinct hne)).resolve_left (not_not_intro hproc))
    simpa only [taskLength, ← (hl t).2.2.2.2.1, ← (hl u).2.2.2.2.1] using hover
  · have hflow (t : Fin i.1.length) :
        (row t).start + taskLength (tasks i) t - releaseTime (tasks i) t = (row t).flow := by
      obtain ⟨_, _, _, _, he, hf⟩ := hl t
      change (row t).start + (i.1.get t).1 - (i.1.get t).2 = _
      omega
    simp only [hflow]
    have hlist : List.ofFn (fun t => (row t).flow) = rows.map Row.flow := by
      apply List.ext_getElem
      · simpa using hlen
      · intro n hn hn'
        simp [row, List.getElem_ofFn, List.get_eq_getElem]
    rw [← List.sum_ofFn, hlist, ← hsum]
    exact hbound


private def core (a : Row) : ℕ × ℕ × ℕ × ℕ :=
  (a.start, a.proc, a.finish, a.flow)

private def annotate : List (ℕ × ℕ × ℕ × ℕ) → List Row
  | [] => []
  | (s, p, e, f) :: as =>
    let tail := annotate as
    (s, p, e, f, f + headTotal tail) :: tail

private theorem annotate_core (as : List (ℕ × ℕ × ℕ × ℕ)) :
    (annotate as).map core = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨s, p, e, f⟩ := a
    simp [annotate, core, ih]

private theorem steps_annotate (as : List (ℕ × ℕ × ℕ × ℕ)) (prev : Row)
    (hp : stepOK prev ((annotate as).headD sentinel)) : steps prev (annotate as) = true := by
  induction as generalizing prev with
  | nil => simpa [annotate, steps] using hp
  | cons a as ih =>
    obtain ⟨s, p, e, f⟩ := a
    simp only [annotate, List.headD_cons] at hp ⊢
    rw [steps_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hp, ih _ (Or.inr rfl)⟩

private theorem certificate {x : List Bool} {i : ParallelProcessorTotalFlowTimeInstance}
    (hi : bitDecode x = some i) (hw : WellFormed i)
    (hf : ParallelProcessorTotalFlowTimeFeasible i) :
    ∃ rows : List Row, verified i rows ∧
      (bitEncode rows).length ≤ x.length * (18 * (x.length + 2) + 9) := by
  obtain ⟨σ, proc, hover, hrel, hsum⟩ := hf
  let finish (t : Fin i.1.length) := σ t + taskLength (tasks i) t
  let flow (t : Fin i.1.length) := finish t - releaseTime (tasks i) t
  let as := List.ofFn fun t => (σ t, (proc t).val, finish t, flow t)
  let rows := annotate as
  have hcore : rows.map core = as := annotate_core _
  have hlen : i.1.length = rows.length := by
    simpa only [List.length_map, as, List.length_ofFn] using (congrArg List.length hcore).symm
  let row (t : Fin i.1.length) := rows.get (t.cast hlen)
  have hrow (t : Fin i.1.length) : core (row t) = (σ t, (proc t).val, finish t, flow t) := by
    have ht : t.val < (rows.map core).length := by simp [← hlen]
    have h := congrArg (fun l : List (ℕ × ℕ × ℕ × ℕ) => l[t.val]?) hcore
    have ht' : t.val < as.length := by simp [as]
    have hget := List.getElem?_eq_getElem ht
    have hget' := List.getElem?_eq_getElem ht'
    change (rows.map core)[t.val]? = as[t.val]? at h
    rw [hget, hget', Option.some.injEq] at h
    simpa [as, row, List.get_eq_getElem] using h
  have hex (a : Row) (ha : a ∈ rows) : ∃ t, row t = a := by
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨t, hlen ▸ ht⟩, he⟩
  have hs (t : Fin i.1.length) : (row t).start = σ t := congrArg Prod.fst (hrow t)
  have hp (t : Fin i.1.length) : (row t).proc = (proc t).val :=
    congrArg (fun a => a.2.1) (hrow t)
  have he (t : Fin i.1.length) : (row t).finish = finish t :=
    congrArg (fun a => a.2.2.1) (hrow t)
  have hf (t : Fin i.1.length) : (row t).flow = flow t :=
    congrArg (fun a => a.2.2.2) (hrow t)
  have hl (t : Fin i.1.length) : 0 < taskLength (tasks i) t :=
    (hw.1 _ (List.get_mem _ _)).1
  have hpos (a : Row) (ha : a ∈ rows) : 0 < a.flow := by
    obtain ⟨t, rfl⟩ := hex a ha
    rw [hf]
    have h₁ := hrel t
    have h₂ := hl t
    dsimp [flow, finish]
    omega
  have hsteps : steps sentinel rows = true := steps_annotate _ _ (Or.inl rfl)
  obtain ⟨ht, _, htot⟩ := steps_sound sentinel rows hsteps hpos
  have hsum' : (rows.map Row.flow).sum ≤ i.2.2 := by
    have h : rows.map Row.flow = List.ofFn flow := by
      have hm := congrArg (List.map fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.2) hcore
      simpa [List.map_map, core, Function.comp_def, as] using hm
    rw [h, List.sum_ofFn]
    exact hsum
  have hbound : headTotal rows ≤ i.2.2 := ht.trans_le hsum'
  refine ⟨rows, ⟨hw.2.1, hw.2.2, ⟨hlen, ?_⟩, hsteps, hbound, ?_⟩, ?_⟩
  · intro t
    change localOK _ _ (row t)
    have hj := hw.1 _ (List.get_mem i.1 t)
    refine ⟨hj.1, hj.2, by rw [hp]; exact (proc t).isLt, ?_, ?_, ?_⟩
    · simpa only [hs, releaseTime] using hrel t
    · rw [hs, he]
      rfl
    · rw [hf, he]
      have h₁ := hrel t
      change releaseTime (tasks i) t + flow t = finish t
      dsimp [flow, finish]
      omega
  · intro a ha b hb
    obtain ⟨t, rfl⟩ := hex a ha
    obtain ⟨u, rfl⟩ := hex b hb
    by_cases htu : t = u
    · exact Or.inl (htu ▸ rfl)
    · by_cases hpu : proc t = proc u
      · refine Or.inr (Or.inr ?_)
        rw [hs, hs, he, he]
        exact hover t u htu hpu
      · exact Or.inr (Or.inl (by rw [hp, hp]; exact fun h => hpu (Fin.ext h)))
  · let n := x.length + 2
    have hn : rows.length ≤ x.length := hlen ▸ decoded_fst_list_length_le hi
    refine (length_bitEncode_list_le (m := 9 * n + 4) ?_).trans (Nat.mul_le_mul hn (by omega))
    intro a ha
    obtain ⟨t, rfl⟩ := hex a ha
    obtain ⟨js, mk, hx, hj, hmk⟩ := decoded_pair_parts hi
    replace hx := congrArg List.length hx
    rw [List.length_append, length_delimit] at hx
    have hpair : i.2.1.size + i.2.2.size ≤ mk.length + 1 := by
      simpa only [BinaryNatEncoding.length_encodeNat] using NatPair.decoded_payload_length_le hmk
    have hr : (releaseTime (tasks i) t).size ≤ x.length + 1 := by
      have hb := sum_le_of_decode (fun j : ℕ × ℕ => j.2.size - 1) (fun b j h => by
        have hsize := NatPair.decoded_payload_length_le h
        simp only [BinaryNatEncoding.length_encodeNat] at hsize
        omega) hj
      have h := (List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun j : ℕ × ℕ => j.2.size - 1) (List.get_mem i.1 t))).trans hb
      change (i.1.get t).2.size ≤ _
      omega
    have hflow : flow t ≤ i.2.2 := (Finset.single_le_sum (f := flow)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hsum
    have hfinish : finish t = releaseTime (tasks i) t + flow t := by
      have := hrel t
      dsimp [finish, flow]
      omega
    have hF := Nat.size_le_size hflow
    have hE : (finish t).size ≤ n := by
      rw [hfinish]
      exact (size_add_le _ _).trans (Nat.succ_le_succ (max_le hr (by omega)))
    have hS := Nat.size_le_size (show σ t ≤ finish t from Nat.le_add_right _ _)
    have hP := Nat.size_le_size (proc t).isLt.le
    have hT := Nat.size_le_size ((htot _ ha).trans hbound)
    simp only [Row.start, Row.proc, Row.finish, Row.flow, Row.total] at hs hp he hf hT
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, hs, hp, he, hf]
    omega

/-- **PARALLEL PROCESSOR TOTAL FLOW TIME belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem parallelProcessorTotalFlowTime_mem_NP :
    parallelProcessorTotalFlowTimeDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable ParallelProcessorTotalFlowTimeInstance :=
    polyDecodable_prod (polyDecodable_list hp) hp
  have hc : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hp)))
  refine DecodedInputTests.mem_NP_of_checks (check := verified)
    (good := fun i => WellFormed i ∧ ParallelProcessorTotalFlowTimeFeasible i) hi hc
    (Polynomial.X * (Polynomial.C 18 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 9))
    (fun x => ?_) verifiedTests (fun _ _ => feasible_of_verified) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := ParallelProcessorTotalFlowTimeInstance) x <;>
      simp [parallelProcessorTotalFlowTimeDec, hx]
  · simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      using certificate hx hg.1 hg.2

end MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime
