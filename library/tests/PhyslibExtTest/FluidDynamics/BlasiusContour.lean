/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.BlasiusContour

/-!
# Tests for the Blasius force and moment on a general contour

Checked consumers:

- on a constant loop the pressure force and the pitching moment vanish;
- a fluid at rest (`W = 0`, uniform pressure `p₀` off the body) exerts no net pressure force and
  no pitching moment on the body, by the Blasius theorem.
-/

namespace PhyslibExtTest.FluidDynamics.BlasiusContour

open FluidDynamics.IdealAirfoilModels.BlasiusContour

-- On a constant loop the pressure force and the pitching moment vanish.
example (z₀ : ℂ) (p : ℂ → ℝ) :
    pressureForceX (Path.refl z₀) p = 0 ∧ pressureForceY (Path.refl z₀) p = 0 ∧
      pitchingMoment (Path.refl z₀) p = 0 := by
  simp [pressureForceX, pressureForceY, pitchingMoment]

-- A fluid at rest exerts no net pressure force and no pitching moment on the body.
example {ρ p₀ : ℝ} {K : Set ℂ} {z₀ : ℂ} (γ : Path z₀ z₀) {p : ℂ → ℝ} (hρ : 0 < ρ)
    (hK : IsCompact K)
    (hγ : γ.IsPiecewiseC1) (hsimple : Set.InjOn γ {t | (t : ℝ) < 1})
    (hC : Set.range γ = frontier K) (hpos : ∀ w ∈ interior K, Complex.windingNumber γ w = 1)
    (hp : ContinuousOn p (closure Kᶜ)) (hrest : ∀ z ∈ Kᶜ, p z = p₀) :
    pressureForceX γ p = 0 ∧ pressureForceY γ p = 0 ∧ pitchingMoment γ p = 0 := by
  obtain ⟨hF, hM⟩ := blasius_force_and_moment (ρ := ρ) (p₀ := p₀) (W := fun _ => 0) γ hρ hK hγ
    hsimple hC hpos (differentiableOn_const 0) continuousOn_const hp
    (fun z hz => by simp [hrest z hz]) (fun t _ => by simp)
  have h0 : ∀ f : ℂ → ℂ, (∀ z, f z = 0) → (∫ᶜ z in γ, f z • (1 : ℂ →L[ℂ] ℂ)) = 0 := by
    intro f hf
    simp [hf]
  rw [h0 _ (fun z => by simp)] at hF hM
  have hre := congrArg Complex.re hF
  have him := congrArg Complex.im hF
  simp at hre him hM
  exact ⟨hre, him, hM⟩

end PhyslibExtTest.FluidDynamics.BlasiusContour
