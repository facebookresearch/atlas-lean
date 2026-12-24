/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeCoordinatePotentialCriterion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (h : Fin n → BoolCube n → ℝ) (f g : BoolCube n → ℝ)
    (sf : ∀ i,(fun x => (f x-f (flipCoord x i))/2)=h i)
    (sg : ∀ i,(fun x => (g x-g (flipCoord x i))/2)=h i) (x y : BoolCube n) :
    g x-f x=g y-f y := by
  obtain ⟨a,ha⟩ := ((cube_coordinate_potential_criterion h).2.2 f sf g).mp sg
  rw [ha,ha]; linarith
