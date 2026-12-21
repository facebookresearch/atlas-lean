/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarlitzPolynomialShape

#print axioms MathlibExt.NumberTheory.carlitz_polynomial_shape

open Polynomial MathlibExt.NumberTheory

example (c : ZMod 3) : carlitzAction 3 (C c) = C (C c) * X := carlitzAction_C 3 c

example : carlitzAction 2 X = X ^ 2 + C X * X := carlitzAction_X 2

example (M N : (ZMod 5)[X]) :
    carlitzAction 5 (M + N) = carlitzAction 5 M + carlitzAction 5 N := carlitzAction_add 5 M N

example (c : ZMod 5) (M : (ZMod 5)[X]) :
    carlitzAction 5 (C c * M) = C (C c) * carlitzAction 5 M := carlitzAction_C_mul 5 c M

/-- The Carlitz polynomial of $T^2$ for $p=2$ is $X^4+(T^2+T)X^2+T^2X$. -/
example : carlitzAction 2 (X ^ 2) = X ^ 4 + C (X ^ 2 + X) * X ^ 2 + C (X ^ 2) * X := by
  have h2 : (2 : ((ZMod 2)[X])[X]) = 0 := CharTwo.two_eq_zero
  rw [(carlitzAction_X_pow_succ 2 1).1, pow_one, carlitzAction_X]
  simp only [map_add, map_pow]
  linear_combination (C X * X ^ 3) * h2

example : (carlitzAction 2 (X ^ 2)).natDegree = 4 := by
  simpa using (carlitz_polynomial_shape 2 (X ^ 2) (pow_ne_zero 2 X_ne_zero)).1
