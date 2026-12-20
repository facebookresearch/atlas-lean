/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CosineProductIntegrationMemNP

/-!
# COSINE PRODUCT INTEGRATION (nonzero form): NP membership tests

The tests decide instances through PARTITION of the absolute values: a balanced pair, an
unbalanced pair, mixed signs, an odd total, and a pair with both parts nonzero. They also run
the decision problem on canonical encodings and state the membership theorem.
-/

namespace CSLibExtTest.Complexity.NPComplete.CosineProductIntegrationMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration

/-- `cos θ · cos θ`: the absolute values `1, 1` split evenly. -/
example : CosineProductIntegrationNonzeroFeasible [(1, 0), (1, 0)] :=
  (cosineProductIntegrationNonzeroFeasible_iff _).2 ⟨[1], by decide, by decide⟩

/-- `cos θ · cos 2θ`: the absolute values `1, 2` have an odd total. -/
example : ¬ CosineProductIntegrationNonzeroFeasible [(1, 0), (2, 0)] := by
  rw [cosineProductIntegrationNonzeroFeasible_iff]
  rintro ⟨s, -, hs⟩
  simp [intOf] at hs
  omega

/-- Mixed signs `3, -1, -2`: the absolute values split as `3` against `1 + 2`. -/
example : CosineProductIntegrationNonzeroFeasible [(3, 0), (0, 1), (0, 2)] :=
  (cosineProductIntegrationNonzeroFeasible_iff _).2 ⟨[3], by decide, by decide⟩

/-- A pair with both parts nonzero stands for their difference: `(2, 1)` and `(0, 1)` stand for
`1` and `-1`. -/
example : CosineProductIntegrationNonzeroFeasible [(2, 1), (0, 1)] :=
  (cosineProductIntegrationNonzeroFeasible_iff _).2 ⟨[1], by decide, by decide⟩

/-- `cos θ · cos 2θ · cos 4θ`: the absolute values `1, 2, 4` have an odd total. -/
example : ¬ CosineProductIntegrationNonzeroFeasible [(1, 0), (0, 2), (4, 0)] := by
  rw [cosineProductIntegrationNonzeroFeasible_iff]
  rintro ⟨s, -, hs⟩
  simp [intOf] at hs
  omega

/-- The decision problem accepts the canonical encoding of `1, -2, 3`, which splits as `1 + 2`
against `3`. -/
example : cosineProductIntegrationNonzeroDec
    (bitEncode ([(1, 0), (0, 2), (3, 0)] : CosineProductIntegrationInstance)) = true := by
  have hw : WellFormed ([(1, 0), (0, 2), (3, 0)] : CosineProductIntegrationInstance) := by
    unfold WellFormed
    decide
  have hf : CosineProductIntegrationNonzeroFeasible [(1, 0), (0, 2), (3, 0)] :=
    (cosineProductIntegrationNonzeroFeasible_iff _).2 ⟨[1, 2], by decide, by decide⟩
  simp [cosineProductIntegrationNonzeroDec, bitDecode_bitEncode, hw, hf]

/-- The decision problem rejects the canonical encoding of `1, 2`. -/
example : cosineProductIntegrationNonzeroDec
    (bitEncode ([(1, 0), (2, 0)] : CosineProductIntegrationInstance)) = false := by
  have hf : ¬ CosineProductIntegrationNonzeroFeasible [(1, 0), (2, 0)] := by
    rw [cosineProductIntegrationNonzeroFeasible_iff]
    rintro ⟨s, -, hs⟩
    simp [intOf] at hs
    omega
  simp [cosineProductIntegrationNonzeroDec, bitDecode_bitEncode, hf]

/-- The decision problem belongs to NP. -/
example : cosineProductIntegrationNonzeroDec ∈ Cslib.Complexity.NP :=
  cosineProductIntegrationNonzero_mem_NP

end CSLibExtTest.Complexity.NPComplete.CosineProductIntegrationMemNP
