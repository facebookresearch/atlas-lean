/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Rational roots of a monic integer quadratic -/

open Polynomial

namespace IntegerQuadratic

/-- The integer polynomial `X * (X + C d) + C c`, written in ascending powers of `X`. -/
public noncomputable abbrev poly (c d : ℤ) : ℤ[X] := trinomial 0 1 2 c d 1

private theorem poly_eq (c d : ℤ) : poly c d = X * (X + C d) + C c := by
  rw [poly, trinomial_def, pow_zero, mul_one, pow_one, C_1, one_mul, sq, mul_add, X_mul (p := C d)]
  ac_rfl

/-- For integers `c, d` with `0 < d`, the polynomial `X(X + d) + c` is monic. Its image over
`ℚ` takes the value `r(r + d) + c` at every rational `r`, and every rational root is an integer.
Positivity of `d` specifies the family and is not used in the proof.

The monicity and root assertions specialize `Polynomial.trinomial_monic` and
`IsIntegrallyClosed.isIntegral_iff`, using `Polynomial.eval_map` to identify the evaluation.

Source: Lenny Jones and Alicia Lamarche, *The irreducibility of polynomials related to a question
of Schur*, https://msp.org/involve/2016/9-3/involve-v9-n3-p09-s.pdf, Involve 9 (2016), no. 3,
453–464, monic rational-root step in the deduction of Theorem 3.2(1), printed p. 457, from
Proposition 3.1, printed p. 456, in the case m = 2 (not read; unverified). -/
public theorem rules (c d : ℤ) (_hd : 0 < d) (r : ℚ) :
    (poly c d).Monic ∧ ((poly c d).map (Int.castRingHom ℚ)).eval r = r * (r + d) + c ∧
      (((poly c d).map (Int.castRingHom ℚ)).IsRoot r → ∃ z : ℤ, (z : ℚ) = r) := by
  have hm : (poly c d).Monic := trinomial_monic zero_lt_one one_lt_two
  refine ⟨hm, by simp [poly_eq], fun hr => ?_⟩
  have hi : IsIntegral ℤ r := ⟨poly c d, hm, by simpa [IsRoot, eval_map, aeval_def] using hr⟩
  exact IsIntegrallyClosed.isIntegral_iff.mp hi

end IntegerQuadratic
