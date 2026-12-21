/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MordellCubeMinusSquareObstruction

import Mathlib.Tactic.Ring
open MetaMathlibExt

example (x y : ℤ) : y^2 ≠ x^3 + 215 := by
  have h := mordell_cube_minus_square_obstruction 6 1 (by decide) ⟨0,rfl⟩
    (fun p hp _ hh ↦ hp.not_dvd_one (by exact_mod_cast hh)) x y
  convert h using 1; ring
