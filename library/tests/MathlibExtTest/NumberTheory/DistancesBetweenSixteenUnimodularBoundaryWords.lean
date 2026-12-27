/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DistancesBetweenSixteenUnimodularBoundaryWords

import Mathlib

open MetaMathlibExt

example : ∃ d : Fin 16 → Fin 16 → ℕ, d 0 15 = 6 := by
  obtain ⟨_, _, d, _, _, bound, _⟩ := distances_between_sixteen_unimodular_boundary_words
  exact ⟨d, ((bound 0 15 (by decide)).2).mpr ⟨rfl, rfl⟩⟩
