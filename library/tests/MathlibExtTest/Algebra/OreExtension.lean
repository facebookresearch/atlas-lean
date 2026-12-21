/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.OreExtension
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Init

/-! Instances of Ore skew-polynomial rings. -/

open OreExtension

namespace OreExtensionTest

-- The first Weyl algebra over `ℚ`: differential operators with polynomial coefficients.
private abbrev Weyl := OreExtension (Polynomial ℚ) (RingHom.id _)
  (SigmaDerivation.polynomialDerivative ℚ)

-- The Leibniz rule `∂ x = x ∂ + 1`.
example : (X * C Polynomial.X : Weyl) = C Polynomial.X * X + 1 :=
  (X_mul_C_X_specializations ℚ 0).1

-- The Weyl algebra is not commutative.
example : (X * C Polynomial.X : Weyl) ≠ C Polynomial.X * X := by
  have : IsDomain Weyl := (isDomain_and_natDegree_mul Function.injective_id).1
  rw [(X_mul_C_X_specializations ℚ 0).1]
  intro h
  simp at h

-- The Weyl algebra is a domain, and degrees in `∂` add.
example : IsDomain Weyl := (isDomain_and_natDegree_mul Function.injective_id).1

example (p q : Weyl) (hp : p ≠ 0) (hq : q ≠ 0) :
    natDegree (p * q) = natDegree p + natDegree q :=
  (isDomain_and_natDegree_mul Function.injective_id).2 p q hp hq

-- The multiplication satisfies the commutation rule and is determined by it.
example (a : Polynomial ℚ) :
    (monomial 1 1 * monomial 0 a : Weyl) = monomial 1 a + monomial 0 (Polynomial.derivative a) :=
  ((eq_mul_iff (fun p q : Weyl => p * q)).mp rfl).2.2.2.2.2.2 a

-- Shift operators: `S x = (x + 1) S`.
example :
    (X * C Polynomial.X : OreExtension (Polynomial ℚ)
      (Polynomial.compRingHom (Polynomial.X + 1 : Polynomial ℚ)) 0) =
      C (Polynomial.X + 1) * X :=
  (X_mul_C_X_specializations ℚ 0).2.1

-- `q`-dilation operators for `q = 2`: `Q x = 2 x Q`.
example :
    (X * C Polynomial.X : OreExtension (Polynomial ℚ)
      (Polynomial.compRingHom (Polynomial.C 2 * Polynomial.X)) 0) =
      C (Polynomial.C 2 * Polynomial.X) * X :=
  (X_mul_C_X_specializations ℚ 2).2.2.2

-- Constants act by the module structure, and monomials are products of constants and powers of
-- `∂`.
example (a : Polynomial ℚ) (k : ℕ) : (monomial k a : Weyl) = C a * X ^ k := monomial_eq k a

example (a : Polynomial ℚ) (p : Weyl) : C a * p = a • p := C_mul a p

end OreExtensionTest
