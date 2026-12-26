/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannCylinder.LevelSets

/-!
# The zero-source case on a shorter cylinder
-/

open MeasureTheory Set
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "SpaceTime" => EuclideanSpace ℝ (Fin 3) × ℝ
open MathlibExt.Analysis.PDE.NeumannCylinder

example {Ω : Set Space} {β T S s : ℝ} (hΩ : Bornology.IsBounded Ω) (hβ : 0 < β)
    (hS : 1 ≤ S) (hSob : SpatialEstimate Ω S) (hTest : TruncationEnergy Ω β T)
    (hs : 0 < s) (hsT : s ≤ T) {y yt L : SpaceTime → ℝ} {D : Fin 3 → SpaceTime → ℝ}
    (ht : HasWeakTimeDerivInitial Ω T y yt 0) (hL : HasNeumannLaplacian Ω T y D L)
    (he : ∀ᵐ z ∂volume.restrict (cylinder Ω s), β * yt z = L z) :
    y =ᵐ[volume.restrict (cylinder Ω s)] 0 := by
  obtain ⟨C, _, h⟩ := phase_sup_bound hΩ hβ hS hSob hTest
  have hzero := h s hs hsT y yt L 0 D ht hL MemLp.zero (by
    filter_upwards [he] with z hz using sub_eq_zero.mpr hz)
  filter_upwards [hzero] with z hz
  simpa using hz
