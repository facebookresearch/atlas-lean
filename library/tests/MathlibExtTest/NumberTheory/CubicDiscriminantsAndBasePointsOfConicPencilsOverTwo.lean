/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CubicDiscriminantsAndBasePointsOfConicPencilsOverTwo

import Mathlib

open Finset MetaMathlibExt

example : ((univ : Finset (BitVec 6 × BitVec 6)).filter
    (fun p ↦ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < (p.1 ^^^ p.2))).card = 651 := by
  obtain ⟨_, _, _, _, _, _, hp, _⟩ :=
    cubic_discriminants_and_base_points_of_conic_pencils_over_two
  exact hp
