/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SymmetricNAEBarrier
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 5 → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (same : ∀ i j : Fin 5, boolFourierCoeff 5 f {i} = boolFourierCoeff 5 f {j}) :=
  symmetric_nae_barrier f sign same
