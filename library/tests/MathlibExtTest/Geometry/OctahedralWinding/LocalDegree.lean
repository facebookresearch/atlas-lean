/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.LocalDegree
import Mathlib.Tactic

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

-- The period and cut hypotheses are sufficient without a regularity
-- assumption at zero. Here the cut is positive and all interior
-- solutions of the two equations are singular.
example :
    let f := fun z : Coord 2 => put (z 0 * (1 - z 0) - 1 / 4)
      (fun _ : Fin 1 => (rest z 0) ^ 2)
    ∃ k : ℤ, ∀ᶠ ρ in localized (0 : Coord 2),
      mass (put 0 (-1)) (put 1 1) ρ f (fun _ => 1) = k := by
  refine periodic_integer (n := 1) (by exact neg_le_self zero_le_one) zero_le_one
    (fun z _ => ?_) (fun _ _ => continuousAt_const) ?_ ?_
  · dsimp
    unfold rest
    fun_prop
  · simp
  · intro z _ h he
    rcases h with h | ⟨i, h⟩
    · exact one_ne_zero h
    fin_cases i
    have e := congrFun (congrArg rest he) 0
    simp at h e
    rcases h with h | h <;> rw [h] at e <;> norm_num [rest] at e

-- Box membership is coordinatewise, including a degenerate first interval.
example (x a b : Coord 3) (t : ℝ) :
    put t x ∈ Icc (put t a) (put t b) ↔ x ∈ Icc a b := by rw [put_mem]; simp
