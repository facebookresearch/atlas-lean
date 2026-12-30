/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesMemNP
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SEQUENCING WITH DEADLINES AND SET-UP TIMES with equal set-up times belongs to NP

This module proves `sequencingWithDeadlinesAndEqualSetUpTimes_mem_NP`, the membership half of the
NP-completeness statement in
`WantedExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimesWanted`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- Every set-up time listed in the first frame of a raw instance `x` equals the first one, compared
-- by value.
private def setUpsAgree (x : List Bool) : Bool :=
  allF (fun c p => decide (decodeNat c = decodeNat p)) (firstFrame (firstFrame x)) (firstFrame x)

-- On a decodable instance the raw test is the equal-set-up condition of `WellFormed`.
private theorem setUpsAgree_iff {x : List Bool}
    {i : SequencingWithDeadlinesAndEqualSetUpTimesInstance} (hx : bitDecode x = some i) :
    setUpsAgree x = true ↔ ∀ a ∈ i.1, ∀ b ∈ i.1, a = b := by
  obtain ⟨S, ts⟩ := i
  have hS : bitDecode (firstFrame x) = some S := (decode_pair_fields hx).1
  rw [setUpsAgree, allF_decode (Q := fun a => decide (decodeNat (firstFrame (firstFrame x)) = a))
    hS fun p a hp => by rw [Option.some.inj hp]]
  simp only [List.all_eq_true, decide_eq_true_eq]
  -- The first frame of the set-up times is the numeral of the first set-up time.
  obtain ⟨bs, hb, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hS
  rw [hb]
  cases hf with
  | nil => simp
  | cons h₀ _ =>
    rw [List.map_cons, List.flatten_cons, firstFrame_delimit, Option.some.inj h₀]
    exact ⟨fun h a ha b hb => (h a ha).symm.trans (h b hb), fun h a ha => h _ (by simp) a ha⟩

-- The decision is the decision of SEQUENCING WITH DEADLINES AND SET-UP TIMES together with the
-- raw test, which reads the extra condition on undecodable strings too.
private theorem decision_iff (x : List Bool) :
    sequencingWithDeadlinesAndEqualSetUpTimesDec x = true ↔
      SequencingWithDeadlinesAndSetUpTimes.sequencingWithDeadlinesAndSetUpTimesDec x = true ∧
        setUpsAgree x = true := by
  unfold sequencingWithDeadlinesAndEqualSetUpTimesDec
    SequencingWithDeadlinesAndSetUpTimes.sequencingWithDeadlinesAndSetUpTimesDec
  cases hx : bitDecode (α := SequencingWithDeadlinesAndEqualSetUpTimesInstance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq]
    simp only [WellFormed, SequencingWithDeadlinesAndEqualSetUpTimesFeasible, setUpsAgree_iff hx]
    tauto

/-- **SEQUENCING WITH DEADLINES AND SET-UP TIMES with equal set-up times belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem sequencingWithDeadlinesAndEqualSetUpTimes_mem_NP :
    sequencingWithDeadlinesAndEqualSetUpTimesDec ∈ Cslib.Complexity.NP := by
  -- A certificate of the general problem, checked by its verifier, with the raw test of the
  -- instance alongside.
  obtain ⟨p, V, hV, hv⟩ :=
    SequencingWithDeadlinesAndSetUpTimes.sequencingWithDeadlinesAndSetUpTimes_mem_NP
  have ht : IsPolyTime setUpsAgree :=
    polyAllF (P := fun c p => decide (decodeNat c = decodeNat p))
      (polyNatEq polyFirstFrame polyAfterFrame) (polyFirstFrame.comp polyFirstFrame) polyFirstFrame
  refine ⟨p, fun q => V q && setUpsAgree q.1,
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hV
      (Cslib.Complexity.isPolyTime_fst.comp ht), fun x => ?_⟩
  simp only [decision_iff, hv, Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes
