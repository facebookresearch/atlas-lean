/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AffinePolynomialFrobeniusCongruences

example :
    Nat.card {x : ZMod 120 × ZMod 120 //
      (Polynomial.C x.1 * Polynomial.X + Polynomial.C x.2) ^ 9 =
        Polynomial.C x.1 * Polynomial.X ^ 9 + Polynomial.C x.2} = 729 :=
  (MetaMathlibExt.affine_polynomial_frobenius_congruences 120 9 (by decide) (by decide)).2.trans
    (by decide +kernel)

example :
    Nat.card {x : ZMod 360 × ZMod 360 //
      (Polynomial.C x.1 * Polynomial.X + Polynomial.C x.2) ^ 9 =
        Polynomial.C x.1 * Polynomial.X ^ 9 + Polynomial.C x.2} = 405 :=
  (MetaMathlibExt.affine_polynomial_frobenius_congruences 360 9 (by decide) (by decide)).2.trans
    (by decide +kernel)
