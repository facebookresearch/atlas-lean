/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatPrimeGeneratorThree

open MathlibExt.NumberTheory

example : orderOf (3 : ZMod 17) = 16 :=
  orderOf_three_fermatPrime (k := 2) (by decide) (by decide +kernel)

#print axioms orderOf_three_fermatPrime
