/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeStabilityGapRealization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Polynomial

example {n : ℕ} (P : ℝ[X]) (deg : P.natDegree ≤ n) (nonzero : P ≠ 0)
    (z : P.eval 0 = 0) (o : P.eval 1 = 0) : ∃ f g : BoolCube n → ℝ,
    ∀ r, boolNoiseStab r f = boolNoiseStab r g ↔ P.eval r = 0 := by
  obtain ⟨s,f,g,pos,_,_,_,_,_,_,gap⟩ := cube_stability_gap_realization P deg nonzero z o
  exact ⟨f,g,fun r => by rw [←sub_eq_zero,gap]; simp [pos.ne']⟩
