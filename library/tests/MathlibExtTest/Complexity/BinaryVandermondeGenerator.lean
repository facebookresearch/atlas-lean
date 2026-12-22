/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryVandermondeGenerator

open MathlibExt.Complexity.SmallBias Finset
open scoped BigOperators

-- At k=1 only the leading row is needed; four columns are allowed.
example : ∃ H : Matrix (Fin 1) (Fin 4) (ZMod 2), ∀ j, H.col j ≠ 0 := by
  obtain ⟨H, h⟩ := exists_binary_column_generator 2 (by decide) (0 : Fin 4)
  refine ⟨H, fun j => ?_⟩
  simpa using h {j} (singleton_nonempty j) (by simp)
