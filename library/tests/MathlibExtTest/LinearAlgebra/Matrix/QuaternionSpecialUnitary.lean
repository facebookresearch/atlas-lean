/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.QuaternionSpecialUnitary

open scoped Quaternion Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.QuaternionSpecialUnitary

open Quaternion

-- The three Hamilton units lock in the signs and order of the Pauli matrices.
example : pauliMatrix (⟨0, 1, 0, 0⟩ : ℍ) = !![0, -Complex.I; -Complex.I, 0] ∧
    pauliMatrix (⟨0, 0, 1, 0⟩ : ℍ) = !![0, -1; 1, 0] ∧
    pauliMatrix (⟨0, 0, 0, 1⟩ : ℍ) = !![-Complex.I, 0; 0, Complex.I] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [pauliMatrix, Complex.I]

-- This tests the squared norm, not the norm or just the determinant on unit quaternions.
example : (pauliMatrix (⟨1, 2, 3, 4⟩ : ℍ)).det = 30 := by
  rw [det_pauliMatrix]
  norm_num [normSq_def']

-- Applying the group isomorphism really does restrict the declared algebra representation.
example (q : unitary ℍ) :
    (unitaryEquivSpecialUnitaryFinTwo q).val = pauliMatrix q.val := rfl

-- The inverse recovers the coordinates of an arbitrary special unitary matrix, not just one
-- known in advance to have arisen from a quaternion.
example (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (unitaryEquivSpecialUnitaryFinTwo.symm U).val =
      (⟨(U.val 0 0).re, -(U.val 0 1).im, -(U.val 0 1).re, -(U.val 0 0).im⟩ : ℍ) := by
  let q := unitaryEquivSpecialUnitaryFinTwo.symm U
  have h : pauliMatrix q.val = U.val := congrArg Subtype.val
    (unitaryEquivSpecialUnitaryFinTwo.apply_symm_apply U)
  rw [← h]
  apply Quaternion.ext <;> simp [pauliMatrix, q]

end MathlibExtTest.LinearAlgebra.Matrix.QuaternionSpecialUnitary
