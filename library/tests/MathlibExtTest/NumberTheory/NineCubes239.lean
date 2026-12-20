/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NineCubes239

open MathlibExt.NumberTheory WieferichNineCubesWanted.NumberTheory

example : ¬ IsSumOfCubes 8 239 := fun h ↦ (by decide : ¬9 ≤ 8) (isLeast_nine_cubes_239.2 h)

example : IsSumOfCubes 9 239 := isLeast_nine_cubes_239.1

#print axioms isLeast_nine_cubes_239
