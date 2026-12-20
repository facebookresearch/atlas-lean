/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatCubicPointCount

open scoped LinearAlgebra.Projectivization

-- In characteristic two the cubic has three projective points.
example : Nat.card {P : ℙ (ZMod 2) (Fin 3 → ZMod 2) //
    P.rep 0 ^ 3 + P.rep 1 ^ 3 + P.rep 2 ^ 3 = 0} = 3 :=
  Projectivization.natCard_fermatCubic 2 (by decide)
