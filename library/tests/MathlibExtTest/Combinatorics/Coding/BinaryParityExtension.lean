/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.BinaryParityExtension

open MathlibExt.Combinatorics.Coding.ParityExtension

-- The parity bit changes an odd separation, but not an even one.
example : hammingDist (extend (![0, 0, 0] : Fin 3 → ZMod 2)) (extend ![1, 1, 1]) = 4 ∧
    hammingDist (extend (![0, 0, 0] : Fin 3 → ZMod 2)) (extend ![1, 0, 1]) = 2 := by
  decide +kernel
