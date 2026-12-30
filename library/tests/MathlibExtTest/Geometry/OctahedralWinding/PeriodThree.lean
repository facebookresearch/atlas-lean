/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.PeriodThree
import Mathlib.Tactic

open Matrix renaming vecCons → put
open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

-- The three-period statement also allows an empty zero set.
example :
    ∃ k : ℤ, ∀ᶠ ρ in localized (0 : Coord 2),
      mass (put 0 (0 : Coord 1)) (put 3 1) ρ (fun _ => 1) (fun _ => 1) = 3 * (k : ℝ) :=
  multiple_three (n := 1) (f := fun _ => 1) (g := fun _ => 1) zero_le_one
    (fun _ _ => contDiffAt_const) (fun _ _ => continuousAt_const)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => one_ne_zero)
