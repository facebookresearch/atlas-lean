/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.BarycentricSpanner
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for barycentric spanners

* In the plane, the two unit vectors form a barycentric spanner of the set made of them and their
  sum: no exchange raises the absolute determinant $1$.
* Every finite set that spans $\mathbb{R}^d$ has a barycentric spanner.

Every hypothesis of the statements is proved.
-/

open Cslib.MachineLearning.Bandit.BarycentricSpanner

namespace CSLibExtTest.MachineLearning.Bandit.BarycentricSpanner

-- The two unit vectors of the plane and their sum.
example : IsSpanner 1 ({![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℝ)) ![![1, 0], ![0, 1]] := by
  refine isSpanner_of_swap (fun a => by fin_cases a <;> simp) (by simp [Matrix.det_fin_two])
    fun a x hx => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  fin_cases a <;> rcases hx with rfl | rfl | rfl <;>
    simp [Matrix.det_fin_two, Function.update]

-- Every finite set that spans the space has a barycentric spanner.
example {d : ℕ} {S : Finset (Fin d → ℝ)} (hS : Submodule.span ℝ (S : Set (Fin d → ℝ)) = ⊤) :
    ∃ B : Fin d → Fin d → ℝ, IsSpanner 1 S B := by
  obtain ⟨B, hB, -, hmax⟩ := exists_forall_abs_det_le hS
  exact ⟨B, isSpanner_one_of_forall_abs_det_le hS hB hmax⟩

end CSLibExtTest.MachineLearning.Bandit.BarycentricSpanner
