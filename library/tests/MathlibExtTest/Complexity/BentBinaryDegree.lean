/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BentBinaryDegree
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 4 → Bool) (a : Finset (Fin 4) → ZMod 2)
    (flat : ∀ U, |boolFourierCoeff 4 (fun x => cubeVal (f x)) U| = 1/(2:ℝ)^2)
    (rep : ∀ T : Finset (Fin 4), (if f (fun i => decide (i ∉ T)) then (1:ZMod 2) else 0) =
      ∑ U ∈ T.powerset,a U) : a univ=0 :=
  bent_binary_degree 2 (by decide) f a flat rep univ (by decide)
