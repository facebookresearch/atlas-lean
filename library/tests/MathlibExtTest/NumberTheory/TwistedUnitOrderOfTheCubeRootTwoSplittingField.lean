/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwistedUnitOrderOfTheCubeRootTwoSplittingField

open MetaMathlibExt Polynomial

example :
    let f : ℤ[X] := X ^ 6 + 3 * X ^ 5 - 5 * X ^ 3 + 3 * X + 1
    let e := AdjoinRoot.root f
    let t := -5 * 1 - 5 * e + 10 * e ^ 2 + 3 * e ^ 3 - 5 * e ^ 4 - 2 * e ^ 5
    (Ideal.span {2 * t}).toAddSubgroup.index = 256 :=
  twisted_cube_root_two_unit_order.2.2.2.2.2.2.1
