/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GrinbergPrincipalMinor
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Grinberg's identity for a defective matrix and over a ring with zero divisors -/

namespace GrinbergPrincipalMinorTest

open Matrix Polynomial

-- This matrix has a length-two Jordan chain at zero: the difference of the first two rows
-- is zero, and A(0,1,1) = (1,1,0) while A(1,1,0) = 0.
private def A : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, 2; 1, -1, 2; 2, -2, 2]

example : A *ᵥ ![0, 1, 1] = ![1, 1, 0] ∧ A *ᵥ ![1, 1, 0] = 0 ∧ (![1, 1, 0] : Fin 3 → ℤ) ≠ 0 := by
  decide

-- At the simple eigenvalue 2 the two vectors are different and the chosen coordinate product
-- is −1. The minor recovers the derivative at 2 despite the defective block elsewhere.
example : A.charpoly.derivative.eval 2 = 4 := by
  have h := eigenvector_principal_minor_identity A 2 ![1, 1, 1] ![1, -1, 1]
    (by decide) (by decide) 1
  have hm : (A.submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove).charpoly.eval 2 = -4 := by
    rw [eval_charpoly, det_fin_two]
    decide
  rw [hm] at h
  have he : (![1, -1, 1] : Fin 3 → ℤ) ⬝ᵥ ![1, 1, 1] = 1 := by decide
  simpa [he] using congrArg Neg.neg h

-- At the defective eigenvalue the pairing vanishes, but the principal minor need not.
example : A.charpoly.derivative.eval 0 = 0 ∧
    (A.submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove).charpoly.eval 0 = -2 := by
  have h := eigenvector_principal_minor_identity A 0 ![1, 1, 0] ![-1, 1, 0]
    (by decide) (by decide) 1
  have he : (![-1, 1, 0] : Fin 3 → ℤ) ⬝ᵥ ![1, 1, 0] = 0 := by decide
  refine ⟨by simpa [he] using h, ?_⟩
  rw [eval_charpoly, det_fin_two]
  decide

-- Over ℤ/6 even p_A(0) need not vanish when a nonzero null vector exists. The pairing 2
-- is not a unit, and the common weighted quantity is the nonzero residue 4.
example : let B : Matrix (Fin 2) (Fin 2) (ZMod 6) := !![1, 1; 4, 1]
    B.charpoly.eval 0 = 3 ∧ (4 : ZMod 6) * B.charpoly.derivative.eval 0 = 4 := by
  intro B
  have h := eigenvector_principal_minor_identity B 0 ![2, 4] ![2, 4] (by decide) (by decide) 0
  have hm : (B.submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove).charpoly.eval 0 = 5 := by
    rw [eval_charpoly, det_fin_one]; decide
  have he : (![2, 4] : Fin 2 → ZMod 6) ⬝ᵥ ![2, 4] = 2 := by decide
  rw [he, hm] at h
  refine ⟨?_, ?_⟩
  · rw [eval_charpoly, det_fin_two]; decide
  · exact h.trans (by decide)

end GrinbergPrincipalMinorTest
