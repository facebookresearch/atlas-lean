/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreePartitionMemNP

/-!
# 3-PARTITION NP membership tests

The tests extract the verifier that NP membership provides. It accepts some short certificate for
the yes-instance `([1, 2, 3, 2, 2, 2], 6)`, whose numbers split into the triples `{1, 2, 3}` and
`{2, 2, 2}`, and no certificate for the no-instance `([1, 2, 3], 5)`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreePartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreePartition

-- `{1, 2, 3}` and `{2, 2, 2}` both sum to `6`.
private def twoTriples : ThreePartitionInstance := ([1, 2, 3, 2, 2, 2], 6)

private theorem twoTriples_accepted : threePartitionDec (bitEncode twoTriples) = true := by
  have hw : WellFormed twoTriples := by unfold WellFormed twoTriples; decide
  have hf : ThreePartitionFeasible twoTriples :=
    ⟨[0, 0, 0, 1, 1, 1], rfl, by decide, by decide⟩
  simp [threePartitionDec, bitDecode_bitEncode, hw, hf]

-- The only triple is `{1, 2, 3}`, which sums to `6`, not to `5`.
private def wrongTarget : ThreePartitionInstance := ([1, 2, 3], 5)

private theorem wrongTarget_rejected : threePartitionDec (bitEncode wrongTarget) = false := by
  have hf : ¬ ThreePartitionFeasible wrongTarget := by
    rintro ⟨assign, -, hlt, h⟩
    have h0 := hlt 0 (by decide)
    have h1 := hlt 1 (by decide)
    have h2 := hlt 2 (by decide)
    have hs := (h 0 (by decide)).2
    simp [wrongTarget] at h0 h1 h2 hs
    simp [Finset.sum_range_succ, h0, h1, h2] at hs
  simp [threePartitionDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoTriples).length ∧
      R (bitEncode twoTriples, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode wrongTarget).length →
      R (bitEncode wrongTarget, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := threePartition_mem_NP
  refine ⟨p, R, hR, (h _).mp twoTriples_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode wrongTarget, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [wrongTarget_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ThreePartitionMemNP
