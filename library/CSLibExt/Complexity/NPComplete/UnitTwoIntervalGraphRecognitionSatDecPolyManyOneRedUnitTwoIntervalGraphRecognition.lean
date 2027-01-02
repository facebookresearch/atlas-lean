/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognitionDefs
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionHardness

/-!
# SAT reduces to unit 2-interval graph recognition

The theorem `satDec_polyManyOneRed_unitTwoIntervalGraphRecognition` is the case `d = 2` of
`UnitMultipleIntervalRecognition.satDec_polyManyOneRed_unitMultipleIntervalRecognition`: the two
decision problems are equal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition

open UnitMultipleIntervalRecognition (IsUnitMultipleIntervalGraph unitMultipleIntervalRecognitionDec
  satDec_polyManyOneRed_unitMultipleIntervalRecognition)

/-- Two intervals with empty intersection are pairwise disjoint. -/
private theorem isUnitTwoIntervalGraph_iff {n : ℕ} (H : SimpleGraph (Fin n)) :
    IsUnitTwoIntervalGraph H ↔ IsUnitMultipleIntervalGraph 2 H := by
  refine exists_congr fun l => and_congr_left fun _ => forall_congr' fun v => ?_
  simp [Fin.forall_fin_two, Set.disjoint_iff_inter_eq_empty, Set.inter_comm]

/-- The case `d = 2` of the recognition of unit `d`-interval graphs is the same decision problem. -/
private theorem unitTwoIntervalGraphRecognitionDec_eq :
    unitTwoIntervalGraphRecognitionDec = unitMultipleIntervalRecognitionDec 2 := by
  funext x
  unfold unitTwoIntervalGraphRecognitionDec unitMultipleIntervalRecognitionDec
  split <;> rename_i h
  · rw [h]
    exact decide_eq_decide.mpr (and_congr_right fun _ => isUnitTwoIntervalGraph_iff _)
  · rw [h]

/-- **SAT reduces to UNIT 2-INTERVAL GRAPH RECOGNITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Ardévol Martínez, Rizzi, Sikora and Vialette (2025),
Theorem 18 (Theorem 17 in arXiv:2309.11908). -/
public theorem satDec_polyManyOneRed_unitTwoIntervalGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitTwoIntervalGraphRecognitionDec := by
  rw [unitTwoIntervalGraphRecognitionDec_eq]
  exact satDec_polyManyOneRed_unitMultipleIntervalRecognition 2 le_rfl

end MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition
