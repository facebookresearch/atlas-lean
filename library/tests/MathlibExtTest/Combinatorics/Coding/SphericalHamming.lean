/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SphericalHamming

open MathlibExt.Combinatorics.Coding.SphericalHamming
open scoped RealInnerProductSpace

-- The ternary simplex has off-diagonal inner product -1/2, not the binary value -1.
example : ∃ u v : EuclideanSpace ℝ (Fin 2 × Fin 3),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = -(1 / 2 : ℝ) := by
  obtain ⟨f, hnorm, hin⟩ := exists_unit_representation (q := 3) (n := 2) (by decide) (by decide)
  let a : Fin 2 → Fin 3 := fun _ ↦ 0
  let b : Fin 2 → Fin 3 := fun _ ↦ 1
  refine ⟨f a, f b, hnorm _, hnorm _, ?_⟩
  rw [hin, show hammingDist a b = 2 by decide +kernel]
  norm_num
