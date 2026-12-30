/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA190969CubeModulusCongruenceHolds

/-!
# Cube modulus congruence for the three residue classes

The primes 29, 23 and 11 represent the classes 1, 2 and 4 modulo 7, respectively.
-/

open MathlibExt.NumberTheory.OeisA190969Wanted

namespace MathlibExtTest.NumberTheory.OeisA190969CubeModulusCongruenceHolds

example : modularSum 29 3 = 0 :=
  cubeModulusCongruence_holds 29 (by decide) (by decide) (by decide)

example : modularSum 23 3 = 0 :=
  cubeModulusCongruence_holds 23 (by decide) (by decide) (by decide)

example : modularSum 11 3 = 0 :=
  cubeModulusCongruence_holds 11 (by decide) (by decide) (by decide)

end MathlibExtTest.NumberTheory.OeisA190969CubeModulusCongruenceHolds
