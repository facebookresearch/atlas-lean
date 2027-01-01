/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Subperm

/-!
# SAT reduces to job sequencing with processing times

Use the VERTEX-COVER reduction to SUBSET-SUM, which always outputs a canonical instance,
even on malformed inputs. For target `t`, each number `a` becomes a job `(a, t, a)` and
the profit bound is `t`. The common deadline and the profit bound force equality.

The bit-string map uses a bounded loop over the number frames. A quadratic padding field
shrinks as the loop consumes input, making room for the repeated binary deadline.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

open BitstringEncoding ComplexityTheory Computability Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private theorem jobs_iff (as : List ℕ) (t : ℕ) :
    JobSequencingWithProcessingTimesFeasible (as.map (fun a => (a, t, a)), t) ↔
      ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
  let jobs := as.map (fun a => (a, t, a))
  have hget (j : ℕ) : (jobs.getD j (0, 0, 0)).1 = as.getD j 0 ∧
      (jobs.getD j (0, 0, 0)).2.2 = as.getD j 0 := by
    simp only [jobs, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases as[j]? <;> simp
  have hd (order : List ℕ) (hb : ∀ j ∈ order, j < as.length) (i : ℕ) (hi : i < order.length) :
      (jobs.getD (order.getD i 0) (0, 0, 0)).2.1 = t := by
    rw [List.getD_eq_getElem _ _ hi]
    have hj := hb order[i] (List.getElem_mem hi)
    simp [jobs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hr : (List.range as.length).map (as.getD · 0) = as := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [List.getElem?_eq_getElem hi]
  change JobSequencingWithProcessingTimesFeasible (jobs, t) ↔ _
  unfold JobSequencingWithProcessingTimesFeasible
  have hlen : jobs.length = as.length := List.length_map _
  simp only [hlen, fun j => (hget j).1, fun j => (hget j).2]
  constructor
  · rintro ⟨order, hn, hb, hlo, htime⟩
    have hhi : (order.map (as.getD · 0)).sum ≤ t := by
      by_cases h : order.length = 0
      · simp [List.length_eq_zero_iff.mp h]
      have hi : order.length - 1 < order.length := by omega
      specialize htime _ hi
      rw [hd order hb _ hi, Nat.sub_add_cancel (by omega : 1 ≤ order.length),
        List.take_length] at htime
      exact htime
    obtain ⟨idx, hp, hs⟩ := List.subperm_of_subset hn
      (show order ⊆ List.range as.length from fun j hj => List.mem_range.mpr (hb j hj))
    refine ⟨idx.map (as.getD · 0), ?_, (hp.map (as.getD · 0)).sum_eq.trans (le_antisymm hhi hlo)⟩
    simpa only [hr] using hs.map (as.getD · 0)
  · rintro ⟨l, hs, he⟩
    rw [← hr] at hs
    obtain ⟨order, ho, rfl⟩ := List.sublist_map_iff.mp hs
    have hb : ∀ j ∈ order, j < as.length := fun _ hj => List.mem_range.mp (ho.subset hj)
    refine ⟨order, List.nodup_range.sublist ho, hb, he.ge, fun i hi => ?_⟩
    rw [hd order hb i hi, ← he]
    exact ((List.take_sublist _ order).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-! ### Constructing the encoded jobs -/

private def paddedState (d r acc : List Bool) : List Bool :=
  let pad := List.replicate (3 * ((d ++ r).length + 1) ^ 2) false
  delimit d ++ (delimit r ++ (delimit pad ++ acc))

private theorem polyPaddedState {d r acc : List Bool → List Bool}
    (hd : IsPolyTime d) (hr : IsPolyTime r) (ha : IsPolyTime acc) :
    IsPolyTime fun x => paddedState (d x) (r x) (acc x) := by
  have hp := (polyAppend hd hr).comp (polySize (Polynomial.C 3 * (Polynomial.X + 1) ^ 2))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hp
  exact polyPack hd (polyPack hr (polyPack hp ha))

private def jobFrame (d a : List Bool) : List Bool :=
  delimit (delimit a ++ (delimit d ++ a))

private def advance (s : List Bool) : List Bool :=
  let d := firstFrame s
  let r := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame (afterFrame s))
  paddedState d (afterFrame r) (acc ++ jobFrame d (firstFrame r))

-- The guard bounds the length even on bit strings that are not loop states.
private def step (s : List Bool) : List Bool :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if decide ((advance s).length ≤ s.length) then advance s else s

private theorem polyStep : IsPolyTime step := by
  have hid : IsPolyTime (fun s : List Bool => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hr := polyAfterFrame.comp polyFirstFrame
  have ha := hr.comp polyFirstFrame
  have hjob := (polyPack ha (polyPack polyFirstFrame ha)).comp polyDelimit
  have hacc := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hnext : IsPolyTime advance :=
    polyPaddedState polyFirstFrame (hr.comp polyAfterFrame) (polyAppend hacc hjob)
  exact polyIte (hr.comp polyIsEmpty) hid
    (polyIte ((polyPair hid hnext).comp polyLengthLe) hnext hid)

private theorem step_frame (d a r acc : List Bool) :
    step (paddedState d (delimit a ++ r) acc) = paddedState d r (acc ++ jobFrame d a) := by
  have hn : (delimit a ++ r).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_append, length_delimit]
    omega
  have hlen : (paddedState d r (acc ++ jobFrame d a)).length ≤
      (paddedState d (delimit a ++ r) acc).length := by
    simp only [paddedState, jobFrame, List.length_append, length_delimit, List.length_replicate]
    simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  simp only [step, advance, paddedState, firstFrame_delimit, afterFrame_delimit, hn,
    Bool.false_eq_true, ite_false]
  exact ite_eq_left (decide_eq_true hlen)

private def numbers (as : List ℕ) : List Bool :=
  as.flatMap fun a => delimit (encodeNat a)

private theorem emit_jobs (d : List Bool) (as : List ℕ) (acc : List Bool) (n : ℕ)
    (hn : as.length ≤ n) :
    step^[n] (paddedState d (numbers as) acc) =
      paddedState d [] (acc ++ as.flatMap fun a => jobFrame d (encodeNat a)) := by
  induction as generalizing acc n with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil, show numbers [] = [] from rfl]
    apply Function.iterate_fixed
    simp only [step, paddedState, firstFrame_delimit, afterFrame_delimit,
      List.isEmpty_nil, ite_true]
  | cons a as ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      change step^[n + 1] (paddedState d (delimit (encodeNat a) ++ numbers as) acc) = _
      rw [Function.iterate_succ_apply, step_frame, ih _ n (by simpa using hn),
        List.flatMap_cons, List.append_assoc]

private def toJobs (x : List Bool) : List Bool :=
  let s := paddedState (firstFrame x) (afterFrame x) []
  let final := step^[(bitEncode s).length + 1] s
  delimit (afterFrame (afterFrame (afterFrame final))) ++ firstFrame x

private theorem polyToJobs : IsPolyTime toJobs := by
  have hinit := polyPaddedState polyFirstFrame polyAfterFrame (polyConst [])
  have hloop := IsPolyTime.iterate polyStep 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split_ifs <;> simp_all
  exact polyPack ((((hinit.comp hloop).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame) polyFirstFrame

private theorem toJobs_encode (as : List ℕ) (t : ℕ) :
    toJobs (encodeSS as t) = bitEncode (as.map (fun a => (a, t, a)), t) := by
  have hb : as.length ≤ (numbers as).length := by
    unfold numbers
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, length_delimit, List.length_cons]
      omega
  have hn : as.length ≤ (bitEncode (paddedState (encodeNat t) (numbers as) [])).length + 1 := by
    simp only [length_bitEncode_bits, paddedState, List.length_append, length_delimit]
    omega
  change toJobs (delimit (encodeNat t) ++ numbers as) = _
  simp only [toJobs, firstFrame_delimit, afterFrame_delimit, emit_jobs _ _ _ _ hn,
    List.nil_append]
  simp only [paddedState, afterFrame_delimit]
  change delimit _ ++ encodeNat t =
    delimit ((((as.map fun a => (a, t, a)).map bitEncode).map delimit).flatten) ++ encodeNat t
  simp only [List.flatMap_def, List.map_map, Function.comp_def]
  rfl

/-- **SAT reduces to JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SEQUENCING WITH DEADLINES AND PROFITS (arbitrary processing times); R. M.
Karp, "Reducibility among combinatorial problems" (1972). -/
public theorem satDec_polyManyOneRed_jobSequencingWithProcessingTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec jobSequencingWithProcessingTimesDec := by
  refine satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans ?_))
  refine ⟨toJobs ∘ reduceSS, isPolyTime_reduceSS.comp polyToJobs, fun x => ?_⟩
  obtain ⟨as, t, h⟩ : ∃ as t, reduceSS x = encodeSS as t := by
    unfold reduceSS
    split
    · split
      · exact ⟨_, _, rfl⟩
      · exact ⟨[], 1, rfl⟩
    · exact ⟨[], 1, rfl⟩
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS, Function.comp_apply, h, toJobs_encode,
    Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true]
  simp [jobSequencingWithProcessingTimesDec, bitDecode_bitEncode, jobs_iff]

end MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes
