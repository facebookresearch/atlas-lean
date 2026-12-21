/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralTransposeObstruction
import Mathlib.Algebra.Field.ZMod

example : let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, -5; 3, -1]
    ∃ U : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ, U.val * A = A.transpose * U.val :=
  Matrix.integral_transpose_obstruction.2 (ZMod 2)
