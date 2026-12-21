/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Steady radial Fourier states in a cylindrical sleeve

The predicate of steady radial heat conduction through a cylindrical sleeve.

## i. Overview

For radii `0 < a < b`, sleeve length `L > 0` and conductivity `k > 0`, a steady radial Fourier state
is a temperature `T`, continuous on `[a, b]` and differentiable on `(a, b)`, with a single signed
heat rate `Q` such that `Q = -2πrLk T'(r)` at every interior radius. The definition
`steadyRadialFourierState` gives this predicate together with the proof that it is exactly that
condition.

## ii. Key results

- `WantedExt.Physics.steadyRadialFourierState`: the predicate of steady radial Fourier states.

## iii. Table of contents

- A. Steady radial Fourier states

## iv. References

- J. H. Lienhard V and J. H. Lienhard IV, *A Heat Transfer Textbook*, sixth edition, version 6.00,
  §2.1, Eq. (2.2) (Fourier's law), and §2.3, Example 2.4, steps 1–2 and 8, Eq. (2.21), p. 66 (the
  heat flow through a cylinder, independent of radius).
-/

@[expose] public section

namespace WantedExt.Physics

/-! ## A. Steady radial Fourier states -/

/-- For real radii `0 < a < b`, sleeve length `L > 0`, and constant positive isotropic
conductivity `k`, the wanted predicate characterizes exactly the steady radial Fourier states
`(T, Q)`: the temperature `T` is continuous on `[a, b]` and differentiable on `(a, b)`, and the
single signed heat rate `Q` satisfies `Q = -2πrLk T'(r)` at every interior radius.

The outward heat flux density is `-k T'(r)` and the lateral area normal to it is `2πrL`.
The same total heat rate crosses every concentric cylinder, while the flux density can depend
on radius. `Q` is measured in watts and is positive outward; negative values describe inward
transfer. Flux density is measured in watts per square meter, with lengths in meters.

The model assumes cylindrical symmetry, steady conditions, no internal heat generation, and
insulated ends or negligible axial transfer. Surface temperatures and fluxes are boundary data;
the predicate imposes no boundary values or endpoint derivative conditions.

Source: J. H. Lienhard V and J. H. Lienhard IV, *A Heat Transfer Textbook*, sixth edition,
version 6.00, Section 2.1, Eq. (2.2), and Section 2.3, Example 2.4, steps 1–2 and 8,
especially Eq. (2.21), p. 66.
https://ahtt.mit.edu/wp-content/uploads/2024/04/AHTTv600.pdf -/
def steadyRadialFourierState (a b L k : ℝ) (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hk : 0 < k) :
    { IsState : (ℝ → ℝ) → ℝ → Prop //
      ∀ (T : ℝ → ℝ) (Q : ℝ),
        IsState T Q ↔
          ContinuousOn T (Set.Icc a b) ∧ DifferentiableOn ℝ T (Set.Ioo a b) ∧
            ∀ r ∈ Set.Ioo a b, Q = -(2 * Real.pi * r * L) * k * deriv T r } :=
  ⟨fun T Q => ContinuousOn T (Set.Icc a b) ∧ DifferentiableOn ℝ T (Set.Ioo a b) ∧
      ∀ r ∈ Set.Ioo a b, Q = -(2 * Real.pi * r * L) * k * deriv T r,
    fun _ _ => Iff.rfl⟩

end WantedExt.Physics
