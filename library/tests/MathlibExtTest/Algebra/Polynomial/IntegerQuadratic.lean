/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.IntegerQuadratic

open IntegerQuadratic Polynomial

-- Start with the scalar equation rather than a root of the mapped polynomial.
example (c d : ℤ) (hd : 0 < d) (r : ℚ) (hr : r * (r + d) + c = 0) :
    ∃ z : ℤ, (z : ℚ) = r := by
  obtain ⟨_, he, hroot⟩ := rules c d hd r
  exact hroot (he.trans hr)

-- For c = 1 and d = 2, the root is negative and repeated.
example : ((poly 1 2).map (Int.castRingHom ℚ)).IsRoot (-1) := by
  rw [IsRoot.def, (rules 1 2 (by decide) (-1)).2.1]
  simp [← one_add_one_eq_two]
