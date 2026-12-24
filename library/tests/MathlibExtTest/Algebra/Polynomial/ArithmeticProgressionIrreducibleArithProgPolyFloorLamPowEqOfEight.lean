/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyFloorLamPowEqOfEight
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot
import Mathlib.Tactic.NormNum

/-!
# Exact floors at $\lambda^p$, $1 \le p \le m - 1$, for genuine auxiliary roots when $m^2 d^2 < 8a$
-/

namespace MathlibExtTest.Algebra.Polynomial.ArithProgPolyFloorLamPowEqOfEight

open MetaMathlibExt

-- `m = 4`, `a = 5`, `d = 1`: `16 < 40`, so the floors at `λ`, `λ ^ 2` and `λ ^ 3` are all exact.
example : ∃ lam : ℝ, 0 < lam ∧ ⌊5 * lam⌋ = 5 ∧ ⌊5 * lam ^ 2⌋ = 6 ∧ ⌊5 * lam ^ 3⌋ = 7 := by
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ :=
    (arithProgPoly_eq3_existsUnique_pos (m := 4) (a := 5) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)).1
  have h := fun p (h1 : 1 ≤ p) (h2 : p ≤ 4 - 1) ↦
    arithProgPoly_floor_lam_pow_eq_of_eight (by norm_num : 2 ≤ 4) (by norm_num : 0 < 5)
      (by norm_num : 0 < 1) (by norm_num) lam hlam hG p h1 h2
  refine ⟨lam, hlam, ?_, ?_, ?_⟩
  · simpa using h 1 (by norm_num) (by norm_num)
  · simpa using h 2 (by norm_num) (by norm_num)
  · simpa using h 3 (by norm_num) (by norm_num)

-- `m = 3`, `a = 5`, `d = 2`: `36 < 40`, so both floors are exact.
example : ∃ lam : ℝ, 0 < lam ∧ ⌊5 * lam⌋ = 6 ∧ ⌊5 * lam ^ 2⌋ = 8 := by
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ :=
    (arithProgPoly_eq3_existsUnique_pos (m := 3) (a := 5) (d := 2)
      (by norm_num) (by norm_num) (by norm_num)).1
  have h := fun p (h1 : 1 ≤ p) (h2 : p ≤ 3 - 1) ↦
    arithProgPoly_floor_lam_pow_eq_of_eight (by norm_num : 2 ≤ 3) (by norm_num : 0 < 5)
      (by norm_num : 0 < 2) (by norm_num) lam hlam hG p h1 h2
  refine ⟨lam, hlam, ?_, ?_⟩
  · simpa using h 1 (by norm_num) (by norm_num)
  · simpa using h 2 (by norm_num) (by norm_num)

end MathlibExtTest.Algebra.Polynomial.ArithProgPolyFloorLamPowEqOfEight
