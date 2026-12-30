/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LeafPowerRecognitionLeafPowerRecognitionMemNP

/-!
# The verifier for leaf power recognition

The verifier characterization applies to encodings of three-vertex graphs and rejects a
truncated instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.LeafPowerRecognitionLeafPowerRecognitionMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition

/-- A single verifier with a polynomial certificate bound handles an edge and an isolated vertex,
an edge duplicated in the opposite orientation, and a truncated input. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    ((∃ w : List Bool, w.length ≤ p.eval
        (bitEncode ((3, [(0, 1)]) : LeafPowerRecognitionInstance)).length ∧
        R (bitEncode ((3, [(0, 1)]) : LeafPowerRecognitionInstance), w)) ↔
        LeafPowerRecognitionFeasible (3, [(0, 1)])) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode ((3, [(0, 1), (1, 0)]) : LeafPowerRecognitionInstance)).length →
      R (bitEncode ((3, [(0, 1), (1, 0)]) : LeafPowerRecognitionInstance), w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := leafPowerRecognition_mem_NP
  refine ⟨p, R, hR, ?_, ?_, ?_⟩
  · refine (h _).symm.trans ?_
    have hw : WellFormed (3, [(0, 1)]) := by unfold WellFormed; decide
    simp [leafPowerRecognitionDec, hw]
  · intro w hw
    refine Bool.eq_false_iff.mpr fun hr => ?_
    have hc := (h (bitEncode ((3, [(0, 1), (1, 0)]) : LeafPowerRecognitionInstance))).mpr
      ⟨w, hw, hr⟩
    have hn : ¬WellFormed (3, [(0, 1), (1, 0)]) := by unfold WellFormed; decide
    simp [leafPowerRecognitionDec, hn] at hc
  · intro w hw
    refine Bool.eq_false_iff.mpr fun hr => ?_
    have hc := (h [true]).mpr ⟨w, hw, hr⟩
    have hd : bitDecode (α := LeafPowerRecognitionInstance) [true] = none := rfl
    simp [leafPowerRecognitionDec, hd] at hc

end CSLibExtTest.Complexity.NPComplete.LeafPowerRecognitionLeafPowerRecognitionMemNP
