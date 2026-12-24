/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircularOnesMatrixAugmentationCircularOnesMatrixAugmentationMemNP

/-!
# Tests for circular ones matrix augmentation

A two-row matrix uses both consecutiveness alternatives and has a bounded NP certificate.
A second witness changes exactly one entry. Malformed rows, a zero budget and undecodable
input are rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace CircularOnesMatrixAugmentationCircularOnesMatrixAugmentationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation
open MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation

private def sample : ConsecutiveOnesMatrixAugmentationInstance :=
  (4, [[true, false, false, true], [false, true, true, false]], 1)

-- In the identity order the first row uses consecutive zeros, the second consecutive ones.
private theorem sample_feasible : CircularOnesMatrixAugmentationFeasible sample := by
  refine ⟨entry sample, fun _ _ => id, by simp, Equiv.refl _, ?_⟩
  unfold MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix.EntriesConsecutive
  decide +kernel

private theorem sample_yes : circularOnesMatrixAugmentationDec (bitEncode sample) = true := by
  simp only [circularOnesMatrixAugmentationDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed, sample], sample_feasible⟩

-- The bound also permits an actual zero-to-one change at row zero, column one.
example : ∃ B : Fin sample.2.1.length → Fin sample.1 → Bool,
    (∀ r c, entry sample r c = true → B r c = true) ∧
      (Finset.univ.filter fun p : Fin sample.2.1.length × Fin sample.1 =>
        entry sample p.1 p.2 = false ∧ B p.1 p.2 = true).card = 1 ∧
      HasCircularOnes B := by
  let B : Fin sample.2.1.length → Fin sample.1 → Bool := fun r c =>
    entry sample r c || decide (r.val = 0 ∧ c.val = 1)
  refine ⟨B, ?_, ?_, Equiv.refl _, ?_⟩
  · intro r c h
    simp [B, h]
  · decide +kernel
  · unfold MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix.EntriesConsecutive
    decide +kernel

-- NP membership supplies a polynomially bounded accepting certificate for this matrix.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
      ∃ w, w.length ≤ p.eval (bitEncode sample).length ∧
        v (bitEncode sample, w) = true := by
  obtain ⟨p, v, hp, hv⟩ := circularOnesMatrixAugmentation_mem_NP
  exact ⟨p, v, hp, (hv _).mp sample_yes⟩

-- A nonempty matrix with positive budget still needs rows of the specified width.
example : circularOnesMatrixAugmentationDec
    (bitEncode ((4, [[true, false, true], [false, true, true, false]], 1) :
      ConsecutiveOnesMatrixAugmentationInstance)) = false := by
  simp [circularOnesMatrixAugmentationDec, WellFormed]

-- The positive-budget condition is independent of the circular ones property.
example : circularOnesMatrixAugmentationDec
    (bitEncode ((4, [[true, false, false, true], [false, true, true, false]], 0) :
      ConsecutiveOnesMatrixAugmentationInstance)) = false := by
  simp [circularOnesMatrixAugmentationDec, WellFormed]

example : circularOnesMatrixAugmentationDec [true] = false := by
  rfl

end CircularOnesMatrixAugmentationCircularOnesMatrixAugmentationMemNP
end CSLibExtTest.Complexity.NPComplete
