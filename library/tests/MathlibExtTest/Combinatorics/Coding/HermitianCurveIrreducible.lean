/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.HermitianCurveIrreducible
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

open MathlibExt.Combinatorics.Coding.HermitianCurve

namespace MathlibExtTest.Combinatorics.Coding.HermitianCurveIrreducible

/-- **Binary and ternary Hermitian equations.** The cubic $Y^2+Y-X^3$ over the field of
four elements and the quartic $Y^3+Y-X^4$ over the field of nine elements are irreducible.
In each case the $Y$-partial derivative is one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23(2), p. 111, asks for prime-exponent
irreducibility. The fields of four and nine elements give two instances; the derivative checks
are additional. -/
public theorem binary_and_ternary :
    Irreducible (equation (GaloisField 2 2) 2) ∧ Irreducible (equation (GaloisField 3 2) 3) ∧
      MvPolynomial.pderiv 1 (equation (GaloisField 2 2) 2) = 1 ∧
      MvPolynomial.pderiv 1 (equation (GaloisField 3 2) 3) = 1 :=
  ⟨irreducible_equation _ (by decide), irreducible_equation _ (by decide),
    pderiv_Y_eq_one _ (p := 2) (by decide), pderiv_Y_eq_one _ (p := 3) (by decide)⟩

-- The minus sign matters in odd characteristic: (1,2) is on the ternary equation,
-- while (1,1) is not. Variables are ordered X,Y.
example : MvPolynomial.eval (![1, 2] : Fin 2 → ZMod 3) (equation (ZMod 3) 3) = 0 ∧
    MvPolynomial.eval (![1, 1] : Fin 2 → ZMod 3) (equation (ZMod 3) 3) ≠ 0 := by
  simp only [equation, map_sub, map_add, map_pow, MvPolynomial.eval_X]
  decide

-- The restriction q≥2 cannot just be dropped in characteristic two: at q=1 the two
-- Y terms cancel, and the actual bivariate polynomial is a square of a nonunit.
example : ¬Irreducible (equation (ZMod 2) 1) := by
  let x : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
  have h : equation (ZMod 2) 1 = x * x := by
    simp [equation, x, CharTwo.add_self_eq_zero, CharTwo.neg_eq, pow_two]
  have hn : ¬IsUnit x := by
    intro hu
    have he := hu.map (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ZMod 2)))
    simp [x] at he
  exact fun hi ↦ (hi.isUnit_or_isUnit h).elim hn hn

end MathlibExtTest.Combinatorics.Coding.HermitianCurveIrreducible
