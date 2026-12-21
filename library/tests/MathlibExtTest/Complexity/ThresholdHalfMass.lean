/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdHalfMass
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (cut : ∀ x, 0 < f x*(1/2+∑ i : Fin 3,cubeVal (x i))) :
    (1/2:ℝ) ≤ ∑ S : Finset (Fin 3) with S.card ≤ 1, boolFourierCoeff 3 f S^2 := by
  apply threshold_half_mass f (fun _ => 1) (1/2) sg
  simpa using cut
