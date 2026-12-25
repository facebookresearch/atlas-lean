/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HarmonicAnalysis.Carleson
import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Tiles

/-!
# Tests for Carleson's theorem

Check the smallest packet scale, shifted negative frequencies and the half-open
selector boundary. Apply the real-line statement to a discontinuous square wave.
-/

open Filter Topology MeasureTheory
open MathlibExt.Analysis.HarmonicAnalysis.Carleson
open MathlibExt.Analysis.HarmonicAnalysis.CarlesonWanted
open MathlibExt.Analysis.FourierConvergenceWanted.Analysis

example : Fits 1023 12 := by unfold Fits; decide

example : base (-3) 12 (-4) = -4099 := by decide

example : (Tile.mk 12 0 (-3)).right 2045 ∧ ¬(Tile.mk 12 0 (-3)).right 4093 := by
  unfold Tile.right; decide

example {f : ℝ → ℂ} (hp : Function.Periodic f (2 * Real.pi))
    (h : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    ∀ᵐ x ∂volume, Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x)) :=
  carleson_ae_tendsto hp h

private noncomputable def squareWave (x : ℝ) : ℂ := if 0 ≤ Real.sin x then 1 else -1

example : ∀ᵐ x ∂volume,
    Tendsto (fun N : ℕ => fourierPartialSum squareWave N x) atTop (𝓝 (squareWave x)) := by
  apply carleson_ae_tendsto
  · intro x; simp only [squareWave, Real.sin_add_two_pi]
  · have hm : Measurable squareWave := measurable_const.ite
      (measurableSet_le measurable_const Real.continuous_sin.measurable) measurable_const
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      unfold squareWave; split <;> simp)
