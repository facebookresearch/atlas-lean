/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.SingleInputStructuralControllability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.SingleInputStructuralControllability

open WantedExt.Biology.SingleInputStructuralControllabilityWanted

-- Two-node network exercising both ways a node can carry a parameter: node `0` has
-- nonzero intrinsic dynamics, while node `1` has a self-link but zero intrinsic
-- dynamics. So no node lacks both, and the nodal hypothesis holds.
private def testA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 3]

private def testP : Fin 2 → ℝ := ![2, 0]

private theorem testNodal :
    ∀ i j, testP i = 0 → testA i i = 0 → testP j = 0 → testA j j = 0 → i = j := by
  intro i _ hp hA _ _
  fin_cases i
  · norm_num [testP] at hp
  · norm_num [testA, Matrix.diagonal_apply_eq] at hA

-- The two-node network admits a controllable realization with the all-ones input.
example : HasControllableRealization testA testP (fun _ (_ : Fin 1) => 1) :=
  (singleInput_structuralControllability (by norm_num) testA testP testNodal).1

-- One input is the least number admitting a controllable realization: it is
-- attainable, and zero inputs never suffice.
example : (1 : ℕ) ∈ {P : ℕ | ∃ B : Matrix (Fin 2) (Fin P) ℝ,
      HasControllableRealization testA testP B} ∧
    (0 : ℕ) ∉ {P : ℕ | ∃ B : Matrix (Fin 2) (Fin P) ℝ,
      HasControllableRealization testA testP B} := by
  have hleast :=
    (singleInput_structuralControllability (by norm_num) testA testP testNodal).2
  refine ⟨hleast.1, fun h0 => ?_⟩
  have hle : (1 : ℕ) ≤ 0 := mem_lowerBounds.mp hleast.2 0 h0
  omega

end DomainsTest.Biology.SingleInputStructuralControllability
