/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PythagoreanSideDivisibility

-- The common factor of a scaled triple does not affect the product divisibilities.
example : (60 : ℤ) ∣ 6 * 8 * 10 :=
  (PythagoreanTriple.side_product_divisibilities (a := 6) (b := 8) (c := 10) (by
    change (6 : ℤ) * 6 + 8 * 8 = 10 * 10; decide)).2.2.2

#print axioms PythagoreanTriple.side_product_divisibilities
#print axioms PythagoreanTriple.hypotenuse_prime_mod_four
