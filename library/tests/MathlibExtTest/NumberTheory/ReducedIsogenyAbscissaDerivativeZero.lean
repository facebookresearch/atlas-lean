/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedIsogenyAbscissaDerivativeZero

#print axioms MathlibExt.NumberTheory.reduced_isogeny_abscissa_derivative_zero

open MathlibExt.NumberTheory Polynomial

/-- The derivative of $X/1$ is nonzero over any field (first equivalence). -/
example {K : Type*} [Field K] : reducedAbscissaDerivative (RatFunc.mk (X : K[X]) 1) ≠ 0 := by
  intro hz
  have := ((reduced_isogeny_abscissa_derivative_zero (X : K[X]) 1 isCoprime_one_right
    one_ne_zero).1.mp hz).1
  simp at this

/-- The derivative of $X^p/1$ is zero in prime characteristic $p$ (second equivalence). -/
example {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : p.Prime) :
    reducedAbscissaDerivative (RatFunc.mk ((X : K[X]) ^ p) 1) = 0 :=
  ((reduced_isogeny_abscissa_derivative_zero ((X : K[X]) ^ p) 1 isCoprime_one_right
    one_ne_zero).2.1 p hp).mpr ⟨X, 1, by simp, by simp⟩
