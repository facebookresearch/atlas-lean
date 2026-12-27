/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Front speed of a gravity current

## i. Overview

In the inertial regime a box model replaces the depth profile of a spreading current
by one thickness. The density contrast sets the reduced gravity. Together with the
thickness it sets a speed scale, which the prescribed Froude number multiplies.

## ii. Key results

- `EarthScience.gravityCurrentFrontSpeed` gives the outward speed relative to still fluid.

## iii. Table of contents

- A. Constant Froude number model

## iv. References

- [E. H. Fyhn, K. Y. Lervåg, Å. Ervik and Ø. Wilhelmsen, *A consistent reduction of the
  two-layer shallow-water equations to an accurate one-layer spreading model*
  (arXiv:1902.04648v3, §I, pp. 1–2, Eqs. (1) and (3))][fyhn2019spreading]
- [F. A. Blanchette, *Sedimentation in a Stratified Ambient*
  (§3.1, pp. 52–54, Eq. (3.6) and the box approximation after (3.10))][blanchette2003sedimentation]
-/

namespace EarthScience

/-! ## A. Constant Froude number model -/

/-- Outward front speed of an inertia-dominated gravity current spreading horizontally
relative to a still ambient fluid. For gravitational acceleration `g > 0` and fluid
densities `0 < ρ₁ < ρ₂`, the denser fluid sets the reference in `g′ = g * (1 - ρ₁ / ρ₂)`.

The box has uniform thickness `h > 0`, the current volume divided by its footprint area.
The constant dimensionless Froude number `Fr > 0` is prescribed using this thickness
in place of the local depth at the nose. The model speed is `Fr * √(g′ * h)`.
The formula is total on real inputs. Outside the physical regime, division by zero
and the square root of a negative real both return zero in Lean.

Source: [E. H. Fyhn, K. Y. Lervåg, Å. Ervik and Ø. Wilhelmsen, *A consistent reduction
of the two-layer shallow-water equations to an accurate one-layer spreading model*,
Physics of Fluids 31 (2019), 122103 (arXiv:1902.04648v3, §I, pp. 1–2, Eqs. (1) and (3),
reduced gravity and mean depth)][fyhn2019spreading] and [F. A. Blanchette, *Sedimentation
in a Stratified Ambient*, MIT doctoral thesis (2003, §3.1, pp. 52–54, Eq. (3.6) and
the box approximation after (3.10))][blanchette2003sedimentation]. -/
@[expose] public noncomputable def gravityCurrentFrontSpeed (g ρ₁ ρ₂ h Fr : ℝ) : ℝ :=
  Fr * Real.sqrt (g * (1 - ρ₁ / ρ₂) * h)

end EarthScience
