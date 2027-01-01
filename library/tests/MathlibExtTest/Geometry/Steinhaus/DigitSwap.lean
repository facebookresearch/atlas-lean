/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.DigitSwap
import Mathlib.Tactic.NormNum.Prime

namespace MathlibExt.Geometry.Steinhaus

example : ∃ A, Net 25 A ∧ (0 : ℤ × ℤ) ∈ A := by
  have hn : Net 1 {0} := by simp [Net]
  obtain ⟨B, hb, h⟩ := hn.refine_prime (p := 5) (by decide) (by norm_num)
  obtain ⟨A, ha, k⟩ := hb.refine_prime (p := 5) (by decide) (by norm_num)
  refine ⟨A, ha, ?_⟩
  have h0 := k _ (h 0 (by simp))
  simpa using h0

example : sqLen ((3 : ℤ) • ((1, 2) : ℤ × ℤ)) = 45 := by
  rw [sqLen_smul]
  norm_num [sqLen]

end MathlibExt.Geometry.Steinhaus
