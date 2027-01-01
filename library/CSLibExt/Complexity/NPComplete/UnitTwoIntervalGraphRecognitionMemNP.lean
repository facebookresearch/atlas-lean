/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognitionDefs
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionMemNP
import Mathlib.Data.Set.Disjoint

/-!
# Unit 2-interval graph recognition belongs to NP

A unit `d`-interval representation requires pairwise disjointness at each vertex. For `d = 2`
this is equivalent to the empty intersection required here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition

open MetaMathlibExt.BitstringEncoding
open IntervalNumberAtMostK (IntervalNumberAtMostKInstance)
open UnitMultipleIntervalRecognition

/-- **UNIT 2-INTERVAL GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unitTwoIntervalGraphRecognition_mem_NP :
    unitTwoIntervalGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  suffices unitTwoIntervalGraphRecognitionDec = unitMultipleIntervalRecognitionDec 2 by
    rw [this]
    exact unitMultipleIntervalRecognition_mem_NP 2
  funext x
  rw [unitTwoIntervalGraphRecognitionDec, unitMultipleIntervalRecognitionDec]
  cases bitDecode (α := IntervalNumberAtMostKInstance) x with
  | none => rfl
  | some i =>
    refine decide_eq_decide.mpr (and_congr Iff.rfl ?_)
    refine exists_congr fun l => and_congr ?_ Iff.rfl
    refine forall_congr' fun v => ?_
    simp [Fin.forall_fin_two, ← Set.disjoint_iff_inter_eq_empty, disjoint_comm]

end MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition
