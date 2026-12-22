/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import MathlibExt.Analysis.BoundedAnalyticInfiniteRadialLength

/-!
# Finite radial variation for a quadratic map
-/

namespace MathlibExtTest.Analysis.BoundedAnalyticInfiniteRadialLength

open MathlibExt.Analysis.BoundedAnalyticInfiniteRadialLengthWanted
open Metric MeasureTheory

example : ∃ θ : ℝ, IntegrableOn
    (fun r => ‖deriv (radial (fun z => z * z + z) θ) r‖) (Set.Ioo (0 : ℝ) 1) volume := by
  by_contra! h
  apply conjecture_refuted
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) (ball 0 1) := differentiableOn_id
  refine ⟨fun z => z * z + z, (hid.mul hid).add hid, ⟨2, ?_⟩, h⟩
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa using (mem_ball.mp hz).le
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hmul := (mul_le_of_le_one_right (norm_nonneg z) hz').trans hz'
  exact (add_le_add hmul hz').trans (by norm_num)

end MathlibExtTest.Analysis.BoundedAnalyticInfiniteRadialLength
