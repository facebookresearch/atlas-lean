/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# 3-DEDICATED PROCESSOR SCHEDULING belongs to NP

A certificate for an instance `(tasks, K)` is a list of start times, one for each task. The check
`check i s` asks that the instance is well formed, that there are as many start times as tasks,
that every task finishes by `K`, and that any two tasks at different positions whose processors
meet run one after the other: one finishes no later than the other starts.

* `check_sound`: the entries of a passing certificate are the start times of a schedule within the
  bound, and the instance is well formed.
* `check_complete`: a well-formed instance `i` with a schedule within the bound has a passing
  certificate, the list of the start times of the schedule, whose encoding has at most
  `|e(i)| (2 |e(i)| + 1)` bits, where `e(i)` is the encoding of `i`.
* `threeDedicatedProcessorScheduling_mem_NP`: 3-DEDICATED PROCESSOR SCHEDULING belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- A task passes when its length is positive and its processors are a nonempty list without
repetitions of processors below `3`. -/
private def taskOk (t : ℕ × List ℕ) : Bool :=
  decide (0 < t.1) && !t.2.isEmpty && decide t.2.Nodup && t.2.all fun k => decide (k < 3)

/-- Two tasks, each paired with its start, are apart when they have no common processor or one of
them finishes no later than the other starts. -/
private def apart (p q : (ℕ × List ℕ) × ℕ) : Bool :=
  !(p.1.2.any fun k => decide (k ∈ q.1.2)) || decide (p.2 + p.1.1 ≤ q.2) ||
    decide (q.2 + q.1.1 ≤ p.2)

/-- The check of a list `s` of start times against a decoded instance `(tasks, K)`: the tasks pass
and `0 < K`; there are as many start times as tasks; every task finishes by `K`; and any two tasks
at different positions are apart. -/
private def check (i : ThreeDedicatedProcessorSchedulingInstance) (s : List ℕ) : Bool :=
  i.1.all taskOk && decide (0 < i.2) && decide (s.length = i.1.length) &&
    (i.1.zip s).all (fun p => decide (p.2 + p.1.1 ≤ i.2)) &&
    decide ((i.1.zip s).Pairwise fun p q => apart p q = true)

private theorem apart_iff {p q : (ℕ × List ℕ) × ℕ} : apart p q = true ↔
    ((∃ k ∈ p.1.2, k ∈ q.1.2) → p.2 + p.1.1 ≤ q.2 ∨ q.2 + q.1.1 ≤ p.2) := by
  rw [apart, Bool.or_assoc, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    ← imp_iff_not_or]
  simp

private theorem check_iff {i : ThreeDedicatedProcessorSchedulingInstance} {s : List ℕ} :
    check i s = true ↔ WellFormed i ∧ s.length = i.1.length ∧
      (∀ p ∈ i.1.zip s, p.2 + p.1.1 ≤ i.2) ∧
      (i.1.zip s).Pairwise fun p q => apart p q = true := by
  simp only [check, taskOk, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, and_assoc]

/-- **Soundness.** A passing certificate gives a well-formed instance with a schedule: its entries
are the start times. -/
private theorem check_sound {i : ThreeDedicatedProcessorSchedulingInstance} {s : List ℕ}
    (h : check i s = true) : WellFormed i ∧ ThreeDedicatedProcessorSchedulingFeasible i := by
  obtain ⟨hw, hs, hK, hp⟩ := check_iff.1 h
  have hz (j : Fin i.1.length) : (j : ℕ) < (i.1.zip s).length := by simp [hs]
  refine ⟨hw, fun j => s[j], fun j => ?_, fun j j' hne hm => ?_⟩
  · simpa using hK _ (List.getElem_mem (hz j))
  · rw [List.pairwise_iff_getElem] at hp
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simpa using apart_iff.1 (hp j j' (hz j) (hz j') hlt) (by simpa using hm)
    · simpa [or_comm, and_comm] using
        apart_iff.1 (hp j' j (hz j') (hz j) hlt) (by simpa [and_comm] using hm)

/-- **Completeness.** A well-formed instance `i` with a schedule within the bound has a passing
certificate, the list of the start times of the schedule, whose encoding has at most
`|e(i)| (2 |e(i)| + 1)` bits, where `e(i)` is the encoding of `i`. -/
private theorem check_complete {i : ThreeDedicatedProcessorSchedulingInstance} (hw : WellFormed i)
    (hf : ThreeDedicatedProcessorSchedulingFeasible i) : ∃ s : List ℕ, check i s = true ∧
      (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨s, hK, hdis⟩ := hf
  refine ⟨List.ofFn s, check_iff.2 ⟨hw, List.length_ofFn, fun p hp => ?_,
    List.pairwise_iff_getElem.2 fun j j' hj hj' hlt => ?_⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    simpa using hK ⟨j, by simpa using hj⟩
  · simp only [List.length_zip, List.length_ofFn, min_self] at hj hj'
    simpa [apart_iff] using hdis ⟨j, hj⟩ ⟨j', hj'⟩ (by simpa using hlt.ne)
  · refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
      exact (PolyRaw.length_encode_nat_mono (le_of_add_le_left (hK j))).trans
        (PolyRaw.length_encode_snd_le i)
    · rw [List.length_ofFn]
      exact (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le i)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check :
    PolyRaw fun z : ThreeDedicatedProcessorSchedulingInstance × List ℕ => check z.1 z.2 := by
  have hz : PolyRaw fun z : ThreeDedicatedProcessorSchedulingInstance × List ℕ =>
      z.1.1.zip z.2 := (PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip
  unfold check taskOk
  simp only [← List.dedup_eq_self]
  refine PolyRaw.and_comp (by fun_prop) (PolyRaw.listPairwise hz ?_)
  unfold apart
  fun_prop

/-- **3-DEDICATED PROCESSOR SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDedicatedProcessorScheduling_mem_NP :
    threeDedicatedProcessorSchedulingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_list cn))) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn))) dn)
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ ThreeDedicatedProcessorSchedulingFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ h => check_sound h) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i hi => ?_
  · cases hx : bitDecode (α := ThreeDedicatedProcessorSchedulingInstance) x <;>
      simp [threeDedicatedProcessorSchedulingDec, hx]
  · simpa using check_complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling
