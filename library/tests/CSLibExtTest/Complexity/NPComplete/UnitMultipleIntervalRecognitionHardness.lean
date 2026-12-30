/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionHardness
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Drawing
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Encoding
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Unit multiple interval hardness at the lower bound and above it
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition
open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete
open Switch

-- All three columns refer to the same variable. The two copies of each occurrence
-- give two clause cycles, both broken by the one true value.
example (d : ℕ) (hd : 2 ≤ d) :
    UnitMultipleIntervalRecognitionFeasible d
      (output d (1, [[(0, true), (0, true), (0, true)]])) := by
  let a : Source := (1, [[(0, true), (0, true), (0, true)]])
  have hw : MonotoneThreeSat.WellFormed a := by simp [a, MonotoneThreeSat.WellFormed]
  have hs : MonotoneThreeSat.MonotoneThreeSatFeasible a := by
    exact ⟨[true], rfl, by simp [a]⟩
  obtain ⟨D⟩ := realize ((source_iff a hw).mpr hs)
  exact ((output_spec d a).mpr ⟨hw, extend _ d hd D⟩).2

-- A row of the wrong length cannot yield a well-formed feasible instance.
example (d : ℕ) : ¬(WellFormed (output d (0, [[]])) ∧
    UnitMultipleIntervalRecognitionFeasible d (output d (0, [[]]))) := by
  rw [output_spec]
  simp [MonotoneThreeSat.WellFormed]

example : PolyManyOneRed Cslib.CookLevin.satDec (unitMultipleIntervalRecognitionDec 2) :=
  satDec_polyManyOneRed_unitMultipleIntervalRecognition 2 le_rfl

example : NPHard (unitMultipleIntervalRecognitionDec 3) :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    (satDec_polyManyOneRed_unitMultipleIntervalRecognition 3 (by decide))

example (d : ℕ) : unitMultipleIntervalRecognitionDec d
    (bitEncode ((0, [(0, 0)]) : UnitMultipleIntervalRecognitionInstance)) = false := by
  simp [unitMultipleIntervalRecognitionDec, bitDecode_bitEncode, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition.WellFormed]
