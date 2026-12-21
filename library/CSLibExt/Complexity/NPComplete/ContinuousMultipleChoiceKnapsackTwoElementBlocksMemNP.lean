/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocksDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements belongs to NP

The problem has the instances and the feasibility of CONTINUOUS MULTIPLE CHOICE KNAPSACK, and its
well-formedness adds that every block has at most two elements. The verifier runs the verifier of
`continuousMultipleChoiceKnapsack_mem_NP` on the input and the certificate, and checks on the
input that no encoded block has a third element.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocks

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)
open ContinuousMultipleChoiceKnapsack (ContinuousMultipleChoiceKnapsackInstance
  continuousMultipleChoiceKnapsackDec continuousMultipleChoiceKnapsack_mem_NP)

-- Every block listed in the first frame of the input has at most two frames.
private def smallBlocks (x : List Bool) : Bool :=
  allF (fun _ g => !frameLt (bitEncode (2 : ℕ)) g) [] (firstFrame x)

private theorem polySmallBlocks : IsPolyTime smallBlocks := by
  unfold smallBlocks
  exact polyAllF (P := fun _ g => !frameLt (bitEncode (2 : ℕ)) g)
    (polyNotB (polyFrameLt (polyConst (bitEncode (2 : ℕ))) polyAfterFrame)) (polyConst [])
    polyFirstFrame

private theorem smallBlocks_iff {x : List Bool} {i : ContinuousMultipleChoiceKnapsackInstance}
    (hx : bitDecode x = some i) : smallBlocks x = true ↔ ∀ g ∈ i.1, g.length ≤ 2 := by
  have h2 : decodeNat (bitEncode (2 : ℕ)) = 2 := decode_encodeNat 2
  rw [smallBlocks, allF_decode (Q := fun g : List (ℕ × ℕ) => decide (g.length ≤ 2))
    (decode_pair_fields hx).1 fun b g hb => by
      simp only [frameLt_decode hb, h2]
      exact Bool.eq_iff_iff.mpr (by simp)]
  simp only [List.all_eq_true, decide_eq_true_eq]

-- The decision problem accepts exactly the inputs accepted by the unrestricted problem whose
-- blocks have at most two elements.
private theorem accept_iff (x : List Bool) :
    continuousMultipleChoiceKnapsackTwoElementBlocksDec x = true ↔
      continuousMultipleChoiceKnapsackDec x = true ∧ smallBlocks x = true := by
  classical
  unfold continuousMultipleChoiceKnapsackTwoElementBlocksDec continuousMultipleChoiceKnapsackDec
  cases hx : bitDecode (α := ContinuousMultipleChoiceKnapsackInstance) x with
  | none => simp
  | some i =>
    rw [decide_eq_true_iff, decide_eq_true_iff, smallBlocks_iff hx, WellFormed]
    tauto

/-- **CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem continuousMultipleChoiceKnapsackTwoElementBlocks_mem_NP :
    continuousMultipleChoiceKnapsackTwoElementBlocksDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, spec⟩ := continuousMultipleChoiceKnapsack_mem_NP
  refine ⟨p, _, polyCombinePair hR (Cslib.Complexity.isPolyTime_fst.comp polySmallBlocks),
    fun x => ?_⟩
  rw [accept_iff, spec]
  simp only [Function.comp_apply, Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocks
