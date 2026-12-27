/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Tidal energy at fixed angular momentum

Orbital angular momentum, spin difference and signed eccentricity parametrize the energy.

## i. Overview

The first vector is the orbital angular momentum. Subtracting it from the total
angular momentum gives the combined spin angular momentum. The second vector
is the difference of the two angular velocities.

## ii. Key results

`OrbitCoord.Valid` excludes zero orbital angular momentum and bounds the eccentricity.
`IsReducedCritical` tests the first variation of `reducedEnergy` along admissible curves.

## iii. Table of contents

- A. Coordinates and admissibility
- B. Energy and critical points

## iv. References

- Mathlib, `Data.Matrix.Mul`, for the real dot product.
- Mathlib, `Analysis.Calculus.Deriv.Basic`, for derivatives of real curves.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix

noncomputable section

/-! ## A. Coordinates and admissibility -/

/-- The orbital angular momentum vector, the difference of the two spin vectors,
and the signed eccentricity, in that order. -/
public abbrev OrbitCoord := (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ

/-- The orbital vector is nonzero and the eccentricity has magnitude less than one. -/
@[expose] public def OrbitCoord.Valid (z : OrbitCoord) : Prop :=
  0 < z.1 ⬝ᵥ z.1 ∧ z.2.2 ^ 2 < 1

/-! ## B. Energy and critical points -/

/-- Energy at total angular momentum `L`. For moments of inertia `C₁` and `C₂`,
`C` is their sum and `D = C₁ C₂ / C`. The orbital term uses `H = μ³ (G M)²`
for reduced mass `μ`, total mass `M` and gravitational constant `G`. -/
@[expose] public def reducedEnergy (C D H : ℝ) (L : Fin 3 → ℝ) (z : OrbitCoord) : ℝ :=
  ((z.1 - L) ⬝ᵥ (z.1 - L)) / (2 * C) + D * (z.2.1 ⬝ᵥ z.2.1) / 2 -
    H * (1 - z.2.2 ^ 2) / (2 * (z.1 ⬝ᵥ z.1))

/-- The energy derivative vanishes along every globally admissible curve through `z`
that is differentiable at zero. Admissibility of `z` itself is a separate hypothesis. -/
@[expose] public def IsReducedCritical (C D H : ℝ) (L : Fin 3 → ℝ) (z : OrbitCoord) : Prop :=
  ∀ γ : ℝ → OrbitCoord, γ 0 = z → DifferentiableAt ℝ γ 0 → (∀ t, OrbitCoord.Valid (γ t)) →
    deriv (fun t => reducedEnergy C D H L (γ t)) 0 = 0

end

end PhyslibExt.EarthScience.TidalEquilibrium
