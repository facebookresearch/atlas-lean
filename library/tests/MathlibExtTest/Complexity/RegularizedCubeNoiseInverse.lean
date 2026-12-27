/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RegularizedCubeNoiseInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (l : ℝ) (hl : 0 < l) :
    ∃ h : BoolCube n → ℝ, boolFourierCoeff n h ∅ = boolFourierCoeff n f ∅ / (1+l) ∧
      ∀ S : Finset (Fin n), S.Nonempty → boolFourierCoeff n h S = 0 := by
  obtain ⟨h,cf,_⟩ := regularized_cube_noise_inverse f 0 l hl
  refine ⟨h,by simpa using cf ∅,fun S hs => ?_⟩; rw [cf]; simp [zero_pow (ne_of_gt hs.card_pos)]
