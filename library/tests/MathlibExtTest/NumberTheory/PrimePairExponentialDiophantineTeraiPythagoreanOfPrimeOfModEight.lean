/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTeraiPythagoreanOfPrimeOfModEight

/-!
# Tests of Terai's conjecture with a prime hypotenuse

Tests both directions for arbitrary positive candidates using the primitive triples
`(4, 3, 5)` and `(12, 5, 13)`, covering both residues of the odd leg modulo eight.
-/

namespace MathlibExtTest.NumberTheory.PrimePairExponentialDiophantineTeraiPythagoreanOfPrimeOfModEight

example {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 + 3 ^ y = 5 ^ z) : x = 4 ∧ y = 2 ∧ z = 2 := by
  have hsol := (MetaMathlibExt.terai_pythagorean_of_prime_of_mod_eight
    (a := 4) (b := 3) (c := 5) (by decide) (by decide) (by decide) (by decide) hx hy hz).mp h
  simpa only [Prod.mk.injEq] using hsol

example {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 + 5 ^ y = 13 ^ z) : x = 12 ∧ y = 2 ∧ z = 2 := by
  have hsol := (MetaMathlibExt.terai_pythagorean_of_prime_of_mod_eight
    (a := 12) (b := 5) (c := 13) (by decide) (by decide) (by decide) (by decide) hx hy hz).mp h
  simpa only [Prod.mk.injEq] using hsol

example {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (x, y, z) = (4, 2, 2)) : x ^ 2 + 3 ^ y = 5 ^ z := by
  exact (MetaMathlibExt.terai_pythagorean_of_prime_of_mod_eight
    (a := 4) (b := 3) (c := 5) (by decide) (by decide) (by decide) (by decide) hx hy hz).mpr h

example {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (x, y, z) = (12, 2, 2)) : x ^ 2 + 5 ^ y = 13 ^ z := by
  exact (MetaMathlibExt.terai_pythagorean_of_prime_of_mod_eight
    (a := 12) (b := 5) (c := 13) (by decide) (by decide) (by decide) (by decide) hx hy hz).mpr h

end MathlibExtTest.NumberTheory.PrimePairExponentialDiophantineTeraiPythagoreanOfPrimeOfModEight
