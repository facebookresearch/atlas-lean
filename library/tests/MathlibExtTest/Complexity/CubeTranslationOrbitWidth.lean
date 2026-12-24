/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeTranslationOrbitWidth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (z : BoolCube n) :
    (𝔼 x, (f (cubeMul x z) - (∑ S : Finset (Fin n),
      (boolFourierCoeff n f S * cubeChi n S z) * cubeChi n S x))^2) = 0 := by
  have h := (cube_translation_orbit_width f univ 0
    (fun _ _ => sq_nonneg _) (by simp)).1 z
  simpa using h
