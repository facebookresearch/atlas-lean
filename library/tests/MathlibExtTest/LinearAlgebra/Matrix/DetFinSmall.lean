/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.DetFinSmall

@[expose] public section

/-!
# Tests for `MathlibExt.LinearAlgebra.Matrix.DetFinSmall`
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.DetFinSmall

open MetaMathlibExt

-- A `4 × 4` determinant, evaluated by `decide` through the closed form.
example :
    detFinFourInt !![2, 0, 1, 3; 1, 1, 0, 2; 0, 3, 1, 1; 4, 1, 2, 0] = -32 := by
  decide

example : (!![2, 0, 1, 3; 1, 1, 0, 2; 0, 3, 1, 1; 4, 1, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ).det =
    -32 := by
  rw [detFinFourInt_eq]
  decide

-- A `5 × 5` determinant, evaluated the same way.
example :
    detFinFiveInt
      !![1, 2, 0, 1, 3; 0, 1, 4, 2, 1; 2, 0, 1, 1, 0; 3, 1, 0, 2, 1; 1, 1, 2, 0, 1] = -20 := by
  decide

example :
    (!![1, 2, 0, 1, 3; 0, 1, 4, 2, 1; 2, 0, 1, 1, 0; 3, 1, 0, 2, 1; 1, 1, 2, 0, 1] :
      Matrix (Fin 5) (Fin 5) ℤ).det = -20 := by
  rw [detFinFiveInt_eq]
  decide

-- The identity matrix has determinant `1`.
example : detFinFiveInt (1 : Matrix (Fin 5) (Fin 5) ℤ) = 1 := by
  rw [← detFinFiveInt_eq, Matrix.det_one]

end MathlibExtTest.LinearAlgebra.Matrix.DetFinSmall
