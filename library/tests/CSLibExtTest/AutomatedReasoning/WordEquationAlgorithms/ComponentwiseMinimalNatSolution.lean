/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.ComponentwiseMinimalNatSolution
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for componentwise-minimal natural solutions

The definition unfolds to the source's wording (a natural solution below which every natural
solution is equal to it), and for the single inequality $x \ge 1$ in one unknown, with no
equations, $x = 1$ is a componentwise-minimal natural solution and $x = 2$ is not.
-/

public section

namespace CSLibExtTest.AutomatedReasoning.WordEquationAlgorithms.ComponentwiseMinimalNatSolution

open Cslib.AutomatedReasoning.MinimalSolutions Matrix

example {m p r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ) (C : Matrix (Fin p) (Fin r) ℤ)
    (b : Fin m → ℤ) (d : Fin p → ℤ) (x : Fin r → ℤ) :
    IsComponentwiseMinimalNatSolution A C b d x ↔
      ((∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧ ∀ i, d i ≤ (C *ᵥ x) i) ∧
        ∀ y : Fin r → ℤ, ((∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧ ∀ i, d i ≤ (C *ᵥ y) i) → y ≤ x →
          y = x := by
  rw [IsComponentwiseMinimalNatSolution, minimal_iff]
  exact and_congr_right fun _ =>
    ⟨fun h y hy hle => (h hy hle).symm, fun h y hy hle => (h y hy hle).symm⟩

example : IsComponentwiseMinimalNatSolution (0 : Matrix (Fin 0) (Fin 1) ℤ) !![1] ![] ![1]
    ![1] := by
  refine ⟨⟨fun j => by fin_cases j; simp, Subsingleton.elim _ _, fun i => ?_⟩, ?_⟩
  · fin_cases i
    simp [mulVec, dotProduct]
  · rintro y ⟨-, -, hC⟩ hle
    intro j
    fin_cases j
    have h1 := hC 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one] at h1
    simpa using h1

example : ¬ IsComponentwiseMinimalNatSolution (0 : Matrix (Fin 0) (Fin 1) ℤ) !![1] ![] ![1]
    ![2] := by
  rintro ⟨-, h⟩
  have := h (y := ![1]) ⟨fun j => by fin_cases j; simp, Subsingleton.elim _ _, fun i => by
    fin_cases i; simp [mulVec, dotProduct]⟩ (fun j => by fin_cases j; simp)
  have h0 := this 0
  simp at h0

end CSLibExtTest.AutomatedReasoning.WordEquationAlgorithms.ComponentwiseMinimalNatSolution
