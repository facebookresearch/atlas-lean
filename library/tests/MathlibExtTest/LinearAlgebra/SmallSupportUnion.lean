/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SmallSupportUnion
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Tests for the support union of the small-support vectors of a subspace -/

namespace MathlibExtTest.LinearAlgebra.SmallSupportUnion

-- The zero subspace has no vector with nonzero coordinates, so its support union is empty.
example (K : Type*) [Field K] (s : ℕ) :
    Submodule.smallSupportUnion (⊥ : Submodule K (Fin 3 → K)) s = ∅ := by
  ext i
  simp [Submodule.smallSupportUnion]

-- In `ℚ ^ 2`, the line spanned by `(1, 1)` has no vector with exactly one nonzero coordinate,
-- and the bound `1 * finrank = 1` holds.
example : (Submodule.smallSupportUnion (Submodule.span ℚ {![(1 : ℚ), 1]}) 1).ncard ≤ 1 := by
  have h : (![(1 : ℚ), 1] : Fin 2 → ℚ) ≠ 0 := fun h => by simpa using congrFun h 0
  have := Submodule.ncard_smallSupportUnion_le (Submodule.span ℚ {![(1 : ℚ), 1]}) 1
  rwa [finrank_span_singleton h, one_mul] at this

end MathlibExtTest.LinearAlgebra.SmallSupportUnion
