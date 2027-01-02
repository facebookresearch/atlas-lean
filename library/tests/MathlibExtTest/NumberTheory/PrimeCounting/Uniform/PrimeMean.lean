/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.PrimeMean

open Chebyshev PerronKernel

#print axioms Chebyshev.exists_primeMean_error

example : primeClassWeight (0 : ZMod 2) 4 = 0 := by
  simp [primeClassWeight, show ¬ Nat.Prime 4 by decide]

example : primeClassWeight (1 : ZMod 2) 3 = Real.log 3 := by
  have he : (3 : ZMod 2) = 1 := by decide
  simp [primeClassWeight, Nat.prime_three, ArithmeticFunction.vonMangoldt.residueClass,
    he, ArithmeticFunction.vonMangoldt_apply_prime]
