/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StripPackingMemNP

/-!
# STRIP PACKING NP membership tests

The tests check that the verifier provided by `stripPacking_mem_NP` accepts a bounded certificate
for two rectangles separated horizontally in a `3 × 2` strip, two rectangles separated vertically
in a `2 × 2` strip, and an empty rectangle list in a `0 × 0` strip, and rejects every bounded
certificate for two unit squares in a `1 × 1` strip, an unrotated `2 × 1` rectangle in a `1 × 2`
strip, a unit square in a `0 × 1` strip, malformed instances with a zero-width or zero-height
rectangle, and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.StripPackingMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.StripPacking

private def packableHoriz : StripPackingInstance := ([(2, 2), (1, 1)], 3, 2)

private def packableVert : StripPackingInstance := ([(2, 1), (2, 1)], 2, 2)

private def emptyInst : StripPackingInstance := ([], 0, 0)

private def tight : StripPackingInstance := ([(1, 1), (1, 1)], 1, 1)

private def unrotated : StripPackingInstance := ([(2, 1)], 1, 2)

private def zeroStrip : StripPackingInstance := ([(1, 1)], 0, 1)

private def zeroWidth : StripPackingInstance := ([(0, 1), (1, 1)], 1, 1)

private def zeroHeight : StripPackingInstance := ([(1, 0)], 1, 1)

private theorem packableHoriz_accepted : stripPackingDec (bitEncode packableHoriz) = true := by
  classical
  simp only [stripPackingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed packableHoriz; decide, [(0, 0), (2, 0)], rfl, by decide, by decide⟩

private theorem packableVert_accepted : stripPackingDec (bitEncode packableVert) = true := by
  classical
  simp only [stripPackingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed packableVert; decide, [(0, 0), (0, 1)], rfl, by decide, by decide⟩

private theorem empty_accepted : stripPackingDec (bitEncode emptyInst) = true := by
  classical
  simp only [stripPackingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed emptyInst; decide, [], rfl, by decide, by decide⟩

private theorem tight_rejected : stripPackingDec (bitEncode tight) = false := by
  classical
  simp only [stripPackingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, p, -, hin, hsep⟩
  have h0 := hin 0 (by decide)
  have h1 := hin 1 (by decide)
  have h01 := hsep 0 (by decide) 1 (by decide) (by decide)
  simp only [tight, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h01
  omega

private theorem unrotated_rejected : stripPackingDec (bitEncode unrotated) = false := by
  classical
  simp only [stripPackingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, p, -, hin, -⟩
  have h0 := hin 0 (by decide)
  simp only [unrotated, List.getD_cons_zero] at h0
  omega

private theorem zeroStrip_rejected : stripPackingDec (bitEncode zeroStrip) = false := by
  classical
  simp only [stripPackingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, p, -, hin, -⟩
  have h0 := hin 0 (by decide)
  simp only [zeroStrip, List.getD_cons_zero] at h0
  omega

private theorem zeroWidth_rejected : stripPackingDec (bitEncode zeroWidth) = false := by
  classical
  simp only [stripPackingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd (hw (0, 1) (by simp [zeroWidth])) (by decide)

private theorem zeroHeight_rejected : stripPackingDec (bitEncode zeroHeight) = false := by
  classical
  simp only [stripPackingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd (hw (1, 0) (by simp [zeroHeight])) (by decide)

private theorem truncated_rejected : stripPackingDec [true] = false := by
  have h : bitDecode (α := StripPackingInstance) [true] = none := rfl
  simp [stripPackingDec, h]

/-- The verifier given by `stripPacking_mem_NP` accepts bounded certificates for the yes-instances
and rejects every bounded certificate for the no-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ x ∈ [bitEncode packableHoriz, bitEncode packableVert, bitEncode emptyInst],
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    ∀ x ∈ [bitEncode tight, bitEncode unrotated, bitEncode zeroStrip, bitEncode zeroWidth,
        bitEncode zeroHeight, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := stripPacking_mem_NP
  refine ⟨p, R, hR, fun x hx => ?_, fun x hx w hw => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (h _).mp packableHoriz_accepted
    · exact (h _).mp packableVert_accepted
    · exact (h _).mp empty_accepted
  · have hno : stripPackingDec x = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [tight_rejected, unrotated_rejected, zeroStrip_rejected, zeroWidth_rejected,
        zeroHeight_rejected, truncated_rejected]
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hno] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.StripPackingMemNP
