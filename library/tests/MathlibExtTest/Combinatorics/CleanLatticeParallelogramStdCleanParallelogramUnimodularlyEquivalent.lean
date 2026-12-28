/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogramStdCleanParallelogramUnimodularlyEquivalent

/-!
# Tests for unimodular equivalences between the parallelograms `P_{b,n}`
-/

open MetaMathlibExt

-- For `n = 7` and `a = 2` the inverse is `a' = 4`, since `2 * 4 = 8 ≡ 1 (mod 7)`.
example :
    UnimodularlyEquivalent (stdCleanParallelogram 2 7) (stdCleanParallelogram 5 7) ∧
      UnimodularlyEquivalent (stdCleanParallelogram 2 7) (stdCleanParallelogram 4 7) ∧
      UnimodularlyEquivalent (stdCleanParallelogram 2 7) (stdCleanParallelogram 3 7) :=
  stdCleanParallelogram_unimodularlyEquivalent (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

-- The first conjunct: reflecting `P_{3,10}` gives `P_{7,10}`.
example : UnimodularlyEquivalent (stdCleanParallelogram 3 10) (stdCleanParallelogram 7 10) :=
  (stdCleanParallelogram_unimodularlyEquivalent (ai := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).1

-- The second conjunct: `3 * 7 = 21 ≡ 1 (mod 10)`, so `P_{3,10}` is equivalent to `P_{7,10}`.
example : UnimodularlyEquivalent (stdCleanParallelogram 3 10) (stdCleanParallelogram 7 10) :=
  (stdCleanParallelogram_unimodularlyEquivalent (ai := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).2.1

-- The third conjunct: for `n = 11`, `a = 3` and `a' = 4` it gives `P_{3,11} ≅ P_{7,11}`.
example : UnimodularlyEquivalent (stdCleanParallelogram 3 11) (stdCleanParallelogram 7 11) :=
  (stdCleanParallelogram_unimodularlyEquivalent (ai := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).2.2

-- A consequence: the vertex `(5, 7)` of `P_{5,7}` is the image of a point of `P_{2,7}` under an
-- integer affine map whose matrix has determinant `±1`.
example : ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (u : ℤ × ℤ), (M.det = 1 ∨ M.det = -1) ∧
    ∃ z ∈ stdCleanParallelogram 2 7, unimodularMap M u z = (5, 7) := by
  obtain ⟨M, u, hdet, himage⟩ :=
    (stdCleanParallelogram_unimodularlyEquivalent (a := 2) (n := 7) (ai := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hvertex : ((5 : ℝ), (7 : ℝ)) ∈ stdCleanParallelogram 5 7 :=
    ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, by norm_num⟩
  rw [← himage] at hvertex
  obtain ⟨z, hz, hzv⟩ := hvertex
  exact ⟨M, u, hdet, z, hz, hzv⟩
