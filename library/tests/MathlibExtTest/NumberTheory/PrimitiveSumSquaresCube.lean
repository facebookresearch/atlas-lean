/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveSumSquaresCube

open MetaMathlibExt

-- The Gaussian cube (2+i)³ gives the non-axis primitive solution (2,11,5).
example : (2 : ℤ)^2 + 11^2 = 5^3 := by
  apply (primitive_sq_add_sq_eq_cube_iff 2 11 5 ⟨-5, 1, by decide⟩).mpr
  exact ⟨2, 1, isCoprime_one_right, by decide, by decide, by decide⟩
