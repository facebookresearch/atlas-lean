/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.IndependentCoordinates

/-! # Separate averages on the two coordinates of a square -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments
open scoped BigOperators

example (f g : Fin 4 → ℝ) :
    𝔼 w : Fin 2 → Fin 4, f (w 0) * g (w 1) = (𝔼 i, f i) * 𝔼 i, g i := by
  have hf : DependsOn (fun w : Fin 2 → Fin 4 => f (w 0)) {0} :=
    fun _ _ h => congrArg f (h 0 rfl)
  have hg : DependsOn (fun w : Fin 2 → Fin 4 => g (w 1)) ({0} : Set (Fin 2))ᶜ :=
    fun _ _ h => congrArg g (h 1 (by decide))
  rw [expect_mul_compl hf hg, expect_coord, expect_coord]

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
