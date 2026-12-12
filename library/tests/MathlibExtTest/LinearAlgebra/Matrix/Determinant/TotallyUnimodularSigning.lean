/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.Determinant.TotallyUnimodularSigning
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Instances of the signing criterion for total unimodularity. -/

open Matrix

namespace TotallyUnimodularSigningTest

private theorem mem_range_signType_cast {x : ℤ} (h : x = 0 ∨ x = 1 ∨ x = -1) :
    x ∈ Set.range SignType.cast := by
  rcases h with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨-1, rfl⟩]

-- The signed incidence matrix of the directed triangle `0 → 1 → 2 → 0`, one arc per column, with
-- `-1` at the tail and `1` at the head: all row signs `1`.
private def triangle : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 1; 1, -1, 0; 0, 1, -1]

example : triangle.IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_signing (s := fun _ => 1) (fun _ => Or.inl rfl) ?_ ?_ ?_
  · intro i j
    apply mem_range_signType_cast
    fin_cases i <;> fin_cases j <;> simp [triangle]
  · decide
  · decide

-- The unsigned incidence matrix of the path `0 - 1 - 2`, one edge per column: the signs `1` and
-- `-1` alternate along the path.
private def path : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; 1, 1; 0, 1]

example : path.IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_signing (s := ![1, -1, 1]) (fun i => ?_) ?_ ?_ ?_
  · fin_cases i <;> simp
  · intro i j
    apply mem_range_signType_cast
    fin_cases i <;> fin_cases j <;> simp [path]
  · decide
  · decide

end TotallyUnimodularSigningTest
