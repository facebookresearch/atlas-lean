/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyIrreducible
import Mathlib.Tactic.NormNum

/-!
# Tests for arithmetic-progression irreducibility

Concrete examples cover a nonmonic cubic with `d > 1`, an even degree, and all three
small cases of the proof.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 2.
-/

open Polynomial

namespace MathlibExtTest.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyIrreducible

example : Irreducible (C (5 : ℤ) * X ^ 3 + C 7 * X ^ 2 + C 9 * X + C 11) := by
  convert
    (MetaMathlibExt.arithProgPoly_irreducible (m := 3) (a := 5) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)) using 1
  norm_num [Finset.sum_range_succ]

example : Irreducible (C (3 : ℤ) * X ^ 4 + C 4 * X ^ 3 + C 5 * X ^ 2 + C 6 * X + C 7) := by
  convert
    (MetaMathlibExt.arithProgPoly_irreducible (m := 4) (a := 3) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)) using 1
  norm_num [Finset.sum_range_succ]

example : Irreducible (X ^ 2 + C (2 : ℤ) * X + C 3) := by
  convert
    (MetaMathlibExt.arithProgPoly_irreducible (m := 2) (a := 1) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)) using 1
  norm_num [Finset.sum_range_succ]

example : Irreducible (C (3 : ℤ) * X ^ 2 + C 5 * X + C 7) := by
  convert
    (MetaMathlibExt.arithProgPoly_irreducible (m := 2) (a := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)) using 1
  norm_num [Finset.sum_range_succ]

example : Irreducible (C (2 : ℤ) * X ^ 3 + C 3 * X ^ 2 + C 4 * X + C 5) := by
  convert
    (MetaMathlibExt.arithProgPoly_irreducible (m := 3) (a := 2) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)) using 1
  norm_num [Finset.sum_range_succ]

end MathlibExtTest.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyIrreducible
