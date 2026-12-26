/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingularCubeDeconvolution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (h f : BoolCube n → ℝ) (S : Finset (Fin n))
    (hz : boolFourierCoeff n h S=0) (nz : boolFourierCoeff n f S≠0) :
    ¬ ∃ g : BoolCube n → ℝ,boolConv h g=f := by
  rintro ⟨g,rfl⟩; exact nz (by rw [boolFourierCoeff_boolConv,hz,zero_mul])

example {n : ℕ} (h f : BoolCube n → ℝ) : ∃ u : BoolCube n → ℝ,∀ S,
    boolFourierCoeff n h S=0 → boolFourierCoeff n u S=0 := by
  obtain ⟨u,hc,_⟩ := singular_cube_deconvolution h f
  exact ⟨u,fun S z => by rw [hc,z,div_zero]⟩
