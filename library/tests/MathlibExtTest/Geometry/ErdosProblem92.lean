/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92

open Filter MathlibExt.Geometry.ErdosProblem92Wanted

-- The wording as a strict violation past every cutoff, rather than only at one size.
example (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ^ (c / (n : ℝ).log.log) < f n := by
  by_contra! h
  exact conjectureStrong_refuted ⟨c, hc, eventually_atTop.mpr ⟨N, h⟩⟩

-- Erasing the center leaves no distance in a singleton.
example (x : EuclideanSpace ℝ (Fin 2)) : maxEquidistantPointsAt x {x} = 0 := by
  classical
  simp [maxEquidistantPointsAt]

#print axioms MathlibExt.Geometry.ErdosProblem92Wanted.conjectureStrong_refuted
