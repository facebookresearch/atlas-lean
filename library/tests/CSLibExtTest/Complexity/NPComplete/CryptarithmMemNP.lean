/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CryptarithmMemNP

/-! # A carry, unequal word lengths and an impossible sum in base two -/

namespace CSLibExtTest.Complexity.NPComplete.CryptarithmMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Cryptarithm

private abbrev carry : CryptarithmInstance := (2, [1], [0, 1], [1, 0])
private abbrev overflow : CryptarithmInstance := (2, [1], [1], [0])

private theorem accepts : cryptarithmDec (bitEncode carry) = true := by
  simp only [cryptarithmDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, id, ?_, Set.injOn_id _, by decide⟩
  simp [letters]

private theorem rejects : cryptarithmDec (bitEncode overflow) = false := by
  simp only [cryptarithmDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, f, hd, hi, he⟩
  have hz : f 0 < 2 := hd 0 (by simp [letters])
  have hne : f 1 ≠ f 0 := fun h => one_ne_zero (hi (x₁ := 1) (x₂ := 0)
    (by simp [letters]) (by simp [letters]) h)
  change f 1 + f 1 = f 0 at he
  omega

-- The same polynomial-time verifier accepts a short witness for `1 + 01 = 10` and rejects
-- every short witness for `1 + 1 = 0`.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode carry).length ∧ v (bitEncode carry, w) = true) ∧
    ∀ w, w.length ≤ p.eval (bitEncode overflow).length → v (bitEncode overflow, w) = false := by
  obtain ⟨p, v, hv, hs⟩ := cryptarithm_mem_NP
  refine ⟨p, v, hv, (hs _).mp accepts, fun w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  exact Bool.false_ne_true (rejects.symm.trans ((hs _).mpr ⟨w, hw, h⟩))

end CSLibExtTest.Complexity.NPComplete.CryptarithmMemNP
