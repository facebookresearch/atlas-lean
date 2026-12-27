/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneCubeRepairCover
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → Bool) (A : Finset (BoolCube n)) (x y : BoolCube n)
    (keepX : x∉A) (keepY : y∉A) (le : x≤y) (badX : f x=true) (badY : f y=false) :
    ¬ ∃ g : BoolCube n → Bool, Monotone g ∧ ∀ z,z∉A → g z=f z := by
  intro repair
  have h := (monotone_cube_repair_cover f (fun _ => 1) (fun _ => zero_le_one)).1 A |>.mpr repair
  exact (h x y le badX badY).elim keepX keepY
