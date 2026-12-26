/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to two-processor scheduling with total weighted completion time

`satDec_polyManyOneRed_twoProcessorTaskSizeWeightedCompletion` assigns unit weights to the
jobs in the output of the unweighted scheduling reduction. A scan emits one weight per
task frame, leaving the raw tasks and bound intact, including noncanonical encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion

section Helpers

open BitstringEncoding ComplexityTheory TwoProcessorTaskSizeTotalCompletion
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open Cslib.Complexity.PolynomialEncoding StreamScan
open FrameLoop (firstFrame polyFirstFrame polyPack)

private def addUnitWeights (x : List Bool) : List Bool :=
  delimit x ++ marks (delimit (bitEncode (1 : ℕ))) (firstFrame x)

private theorem polyAddUnitWeights : IsPolyTime addUnitWeights :=
  polyPack isPolyTime_id (polyFirstFrame.comp (polyBlocks [] (fun _ => []) _))

private theorem decodeUnitWeights {x : List Bool} {i : TwoProcessorTaskSizeTotalCompletionInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := List ℕ) (marks (delimit (bitEncode (1 : ℕ))) (firstFrame x)) =
      some (List.replicate i.1.length 1) := by
  obtain ⟨p, r, he, hp, _⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  change (undelimitBlocks p).bind (List.mapM bitDecode) = some i.1 at hp
  obtain ⟨ps, hps, hi⟩ := Option.bind_eq_some_iff.mp hp
  rw [he, FrameLoop.firstFrame_delimit, blocks_decode_sound hps, marks_frames,
    length_eq_of_mapM_eq_some bitDecode hi]
  have hEncode : bitEncode (List.replicate ps.length (1 : ℕ)) =
      (List.replicate ps.length (delimit (bitEncode (1 : ℕ)))).flatten := by
    change (((List.replicate ps.length (1 : ℕ)).map bitEncode).map delimit).flatten = _
    rw [List.map_replicate, List.map_replicate]
  rw [← hEncode, bitDecode_bitEncode]

private theorem decodeAddUnitWeights (x : List Bool) :
    bitDecode (α := TwoProcessorTaskSizeWeightedCompletionInstance) (addUnitWeights x) =
      (bitDecode (α := TwoProcessorTaskSizeTotalCompletionInstance) x).map
        (fun i => (i, List.replicate i.1.length 1)) := by
  rw [addUnitWeights, bitDecode_prod_eq, undelimit_delimit, Option.bind_some]
  cases hx : bitDecode (α := TwoProcessorTaskSizeTotalCompletionInstance) x with
  | none => rfl
  | some i => rw [Option.bind_some, decodeUnitWeights hx]; rfl

private theorem unitWeight (i : TwoProcessorTaskSizeTotalCompletionInstance)
    (j : Fin i.1.length) : weight (i, List.replicate i.1.length 1) j = 1 := by
  have hj : (j : ℕ) < (List.replicate i.1.length (1 : ℕ)).length := by
    simp
  unfold weight
  exact (List.getD_eq_getElem _ _ hj).trans (by simp)

private theorem totalCompletion_polyManyOneRed_weightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      twoProcessorTaskSizeTotalCompletionDec twoProcessorTaskSizeWeightedCompletionDec := by
  refine ⟨addUnitWeights, polyAddUnitWeights, fun x => ?_⟩
  unfold twoProcessorTaskSizeTotalCompletionDec twoProcessorTaskSizeWeightedCompletionDec
  rw [decodeAddUnitWeights]
  cases bitDecode (α := TwoProcessorTaskSizeTotalCompletionInstance) x with
  | none => rfl
  | some i =>
    rw [Bool.eq_iff_iff]
    simp only [Option.map_some, decide_eq_true_eq]
    simp only [WellFormed, List.length_replicate, and_true,
      TwoProcessorTaskSizeWeightedCompletionFeasible, TwoProcessorTaskSizeTotalCompletionFeasible,
      unitWeight, one_mul]

end Helpers

/-- **SAT reduces to TWO-PROCESSOR TASKS, TOTAL WEIGHTED COMPLETION TIME `P2|size_i|Σw_iC_i`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lee and Cai (1999), as recorded in the Brucker-Knust
classification. -/
public theorem satDec_polyManyOneRed_twoProcessorTaskSizeWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorTaskSizeWeightedCompletionDec := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    TwoProcessorTaskSizeTotalCompletion.satDec_polyManyOneRed_twoProcessorTaskSizeTotalCompletion
    totalCompletion_polyManyOneRed_weightedCompletion

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion
