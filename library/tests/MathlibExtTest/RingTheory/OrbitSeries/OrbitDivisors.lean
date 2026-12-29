/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.OrbitDivisors

open MvPolynomial MathlibExt.OrbitSeries

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))}

-- No chosen factorization or primality assumption on the divisor is required.
example {f g : MvPolynomial (Fin n) (ZMod p)} {d : ℕ}
    (h : (f * g).IsHomogeneous d) (hf : f ≠ 0) (hg : g ≠ 0) :
    g.IsHomogeneous g.totalDegree :=
  homogeneous_of_dvd h (mul_ne_zero hf hg) (dvd_mul_left _ _)

-- No nonzero determinant hypothesis is needed to recover a polynomial after substitution.
example (g : G) (a : MvPolynomial (Fin n) (ZMod p)) : substBy g (substBy g⁻¹ a) = a := by
  simpa using substBy_inv g⁻¹ a
