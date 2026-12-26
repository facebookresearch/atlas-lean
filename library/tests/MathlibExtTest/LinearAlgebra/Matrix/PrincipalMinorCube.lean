/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PrincipalMinorCube
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace PrincipalMinorCubeTest
open Matrix Matrix.PrincipalMinorCube Finset

private def A : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 2, 3; 1, 1, 2, -1; 2, 2, 2, 1; 3, -1, 1, 4]

private def outer : Fin 3 ↪ Fin 4 := ⟨Fin.succ, Fin.succ_injective _⟩

-- The base minor is zero although none of the other seven minors is zero.

private def faceData (top : ℤ) (s : Finset (Fin 4)) : ℤ :=
  if s = {0, 1} then - 1 else if s = {0, 2} then - 4 else if s = {0, 3} then - 9 else
  if s = {0, 1, 2} then 2 else if s = {0, 1, 3} then - 19 else if s = {0, 2, 3} then - 22 else
  if s = univ then top else 0

example : ∀ S : Finset (Fin 3), minor A ({0} ∪ S.map outer) = faceData 47 ({0} ∪ S.map outer) := by
  intro S
  fin_cases S <;> decide

-- Changing just the top minor by one breaks the relation, so the zero in the first test is
-- genuine cancellation, not a face on which all the quartic monomials vanish.
example : faceQuartic (faceData 47) {0} outer = 0 ∧ faceQuartic (faceData 48) {0} outer = -144 := by
  decide

example : faceQuartic (minor (A.map (Int.castRingHom ℝ))) {0} outer = 0 := by
  apply faceQuartic_minor_eq_zero
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> decide

-- Without symmetry there is a counterexample already on the empty-core face. A directed
-- 3-cycle has unit determinant and vanishing one- and two-dimensional principal minors.
example : let M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    faceQuartic (minor M) ∅ (Function.Embedding.refl _) = 1 := by decide

end PrincipalMinorCubeTest
