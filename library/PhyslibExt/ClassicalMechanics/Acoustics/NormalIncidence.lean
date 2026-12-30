/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.ClassicalMechanics.Acoustics.InterfaceReflectance

/-!
# Acoustic reflection at normal incidence

## i. Overview

The two outputs are the fraction of incident intensity reflected and the reflected intensity
itself. Both refer to the interface, before any attenuation on the return path.

## ii. Key results

- `Acoustics.normalIncidenceReflection` gives both outputs from the two fluids and an incident
  intensity, with the ratio specified by `Acoustics.intensityReflectance`.

## iii. Table of contents

- A. Reflection at a flat interface

## iv. References

- P. P. Urone and R. Hinrichs, *College Physics 2e*, OpenStax (2022), §17.7 (not read; unverified).
-/

@[expose] public section

namespace Acoustics

/-! ## A. Reflection at a flat interface -/

/-- **Intensity reflectance at an acoustic interface.** Consider a plane wave incident normally
on a flat boundary between homogeneous lossless fluids. For positive densities `ρ₁, ρ₂`, sound
speeds `c₁, c₂` and incident intensity `I`, return the reflectance and reflected intensity
`(R, J)` at the boundary. With `Z₁ = ρ₁ c₁` and `Z₂ = ρ₂ c₂`, we have `Z₁ + Z₂ > 0` and
`R = J / I = ((Z₂ - Z₁) / (Z₂ + Z₁))²`. Equal impedances give `R = 0`.

Source: P. P. Urone and R. Hinrichs, *College Physics 2e*, OpenStax (2022),
§17.7 (not read; unverified). -/
noncomputable def normalIncidenceReflection (ρ₁ c₁ ρ₂ c₂ I : {x : ℝ // 0 < x}) :
    let Z₁ := ρ₁.val * c₁.val
    let Z₂ := ρ₂.val * c₂.val
    {p : ℝ × ℝ // 0 < Z₁ + Z₂ ∧ p.1 = p.2 / I.val ∧ p.1 = intensityReflectance Z₁ Z₂ ∧
      (Z₁ = Z₂ → p.1 = 0)} :=
  let R := intensityReflectance (ρ₁.val * c₁.val) (ρ₂.val * c₂.val)
  have hZ := add_pos (mul_pos ρ₁.property c₁.property) (mul_pos ρ₂.property c₂.property)
  ⟨(R, R * I.val), hZ, (mul_div_cancel_right₀ R I.property.ne').symm, rfl,
    (intensityReflectance_eq_zero_iff hZ).mpr⟩

end Acoustics
