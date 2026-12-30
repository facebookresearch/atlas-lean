/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HorizontalRadialVariation

open MathlibExt.AlgebraicGeometry.HorizontalRadial
open Filter Topology Metric
open scoped ContDiff

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (u : E) :
    ∃ f : ℝ → E, f 0 = u ∧ ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ f t 1 = 0 := by
  let A : ℝ → ℝ →L[ℝ] E →L[ℝ] E := fun _ => 0
  obtain ⟨f, he, h⟩ := exists_horizontal (A := A) (r := 1) (fun _ _ => contDiffAt_const)
    (by intros; simp [A]) zero_lt_one u
  exact ⟨f, he, h.mono fun t ht => by simpa [A] using ht.2 1⟩
