/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecificLimits.ConcentratingPeaks

open Set Real Filter Topology

-- The zero index gives the zero function; for a positive index the two sides have opposite signs.
example (x : ℝ) : concentratingPeak 0 x = 0 := by simp [concentratingPeak]

example : concentratingPeak 2 (1/2) = 1/2 ∧ concentratingPeak 2 (-1/2) = -1/2 := by
  norm_num [concentratingPeak]

example (x : ℝ) : |concentratingPeak 3 x| ≤ 1/2 := (concentratingPeak_attains_half (by decide)).2 x

-- The fixed endpoint values converge even though moving maxima retain their height.
example : Tendsto (fun n => concentratingPeak n (-1)) atTop (𝓝 0) :=
  concentratingPeak_compact_counterexample.2.2.1 _ (by norm_num)

example : ¬ UniformEquicontinuous (fun (n : ℕ) (x : Icc (-1 : ℝ) 1) => concentratingPeak n x) :=
  concentratingPeak_compact_counterexample.2.2.2.1

-- In particular the even indices cannot converge uniformly, even to a nonzero candidate.
example (g : ℝ → ℝ) : ¬ TendstoUniformlyOn (fun k : ℕ => concentratingPeak (2 * k)) g atTop
    (Icc (-1 : ℝ) 1) := fun h => concentratingPeak_compact_counterexample.2.2.2.2
      ⟨fun k => 2 * k, g, fun i j hij => by dsimp; omega, h⟩
