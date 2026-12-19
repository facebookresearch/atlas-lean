/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AchromaticNumberAchromaticNumberMemNP

/-!
# ACHROMATIC NUMBER NP membership tests

The tests decide concrete instances: the path `0 - 1 - 2 - 3` has a complete coloring
`0, 1, 2, 0` with three colors, the triangle one with three colors, and the empty graph on no
vertices one with no colors, so all three are yes-instances; two isolated vertices have no
complete coloring with two colors, a self-loop is malformed, and an undecodable bit string is
rejected. They then extract the verifier promised by NP membership and check that it accepts a
short certificate of the path and of the triangle, and no certificate of the two isolated
vertices.
-/

namespace CSLibExtTest.Complexity.NPComplete.AchromaticNumberAchromaticNumberMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber

/-- A decision with any instance of a false proposition is `false`. -/
private theorem decide_false_of_not {p : Prop} (inst : Decidable p) (h : ¬ p) :
    @decide p inst = false := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

/-- The path `0 - 1 - 2 - 3` with bound `3` is a yes-instance: the coloring `0, 1, 2, 0`. -/
private theorem path_yes :
    achromaticNumberDec
      (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 3) : AchromaticNumberInstance)) = true := by
  simp only [achromaticNumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], 3, le_rfl, [0, 1, 2, 0], rfl, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The triangle with bound `3` is a yes-instance: the coloring `0, 1, 2`. -/
private theorem triangle_yes :
    achromaticNumberDec
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : AchromaticNumberInstance)) = true := by
  simp only [achromaticNumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], 3, le_rfl, [0, 1, 2], rfl, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The graph with no vertices and bound `0` is a yes-instance, with no colors. -/
example : achromaticNumberDec (bitEncode ((0, [], 0) : AchromaticNumberInstance)) = true := by
  simp only [achromaticNumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], 0, le_rfl, [], rfl, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Two isolated vertices have no complete coloring with two colors: no edge carries the colors
`0` and `1`. -/
private theorem isolated_infeasible :
    ¬ AchromaticNumberFeasible ((2, [], 2) : AchromaticNumberInstance) := by
  rintro ⟨q, hq, _, -, -, -, -, hpairs⟩
  have hq2 : 2 ≤ q := hq
  obtain ⟨e, he, -⟩ := hpairs 0 (by omega) 1 (by omega) (by decide)
  exact absurd he (List.not_mem_nil)

/-- Two isolated vertices with bound `2` are a no-instance. -/
private theorem isolated_no :
    achromaticNumberDec (bitEncode ((2, [], 2) : AchromaticNumberInstance)) = false := by
  simp only [achromaticNumberDec, bitDecode_bitEncode]
  exact decide_false_of_not _ fun h => isolated_infeasible h.2

/-- A self-loop is malformed, so the instance is rejected. -/
example : achromaticNumberDec (bitEncode ((2, [(0, 0)], 1) : AchromaticNumberInstance)) =
    false := by
  simp only [achromaticNumberDec, bitDecode_bitEncode]
  exact decide_false_of_not _ fun h => (h.1.2 (0, 0) (by simp)).2.2.1 rfl

/-- The empty bit string does not decode and is rejected. -/
example : achromaticNumberDec [] = false := rfl

/-- The verifier of NP membership accepts short certificates of the path and of the triangle,
and rejects every certificate of the two isolated vertices. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 3) : AchromaticNumberInstance)).length ∧
      R (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 3) : AchromaticNumberInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : AchromaticNumberInstance)).length ∧
      R (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : AchromaticNumberInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [], 2) : AchromaticNumberInstance)).length →
      R (bitEncode ((2, [], 2) : AchromaticNumberInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := achromaticNumber_mem_NP
  refine ⟨p, R, hR, (h _).mp path_yes, (h _).mp triangle_yes, fun w hw => ?_⟩
  cases hr : R (bitEncode ((2, [], 2) : AchromaticNumberInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [isolated_no] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.AchromaticNumberAchromaticNumberMemNP
