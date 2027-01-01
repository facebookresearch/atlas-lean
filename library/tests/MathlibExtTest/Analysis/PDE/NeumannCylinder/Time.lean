/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannCylinder.Time

/-!
# Uniform phase bound from the weak equations
-/

open MeasureTheory Set
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "SpaceTime" => EuclideanSpace ℝ (Fin 3) × ℝ
open MathlibExt.Analysis.PDE.NeumannCylinder

example {Ω : Set Space} {β T : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ T →
      ∀ (y yt L f : SpaceTime → ℝ) (D : Fin 3 → SpaceTime → ℝ),
      HasWeakTimeDerivInitial Ω T y yt 0 → HasNeumannLaplacian Ω T y D L →
      MemLp f 4 (volume.restrict (cylinder Ω s)) →
      (∀ᵐ z ∂volume.restrict (cylinder Ω s), β * yt z - L z = f z) →
      ∀ᵐ z ∂volume.restrict (cylinder Ω s),
        |y z| ≤ C * lpNorm f 4 (volume.restrict (cylinder Ω s)) := by
  obtain ⟨S, hS, h⟩ := spatial_estimate hΩ
  exact phase_sup_bound hΩ.isBounded hβ hS h (truncation_energy hΩ hβ T)
