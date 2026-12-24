/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Circuit

/-!
# Tests of the diagonal array
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- The two singleton rows would force two hits in the last row. -/
example : ¬∃ d, Fits d (circuit (2, [[0], [1], [0, 1]])) := by
  rw [fits_circuit_iff _ (by unfold ExactHittingSet.WellFormed; decide)]
  rintro ⟨W, _, h⟩
  have ha := h [0] (by simp)
  have hb := h [1] (by simp)
  have hc := h [0, 1] (by simp)
  by_cases h₀ : 0 ∈ W <;> by_cases h₁ : 1 ∈ W <;> simp_all

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
