/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Spatial eigenvalues of beams with matching ends

## i. Overview

In the small-displacement equation `u_tt + K u_xxxx = 0`, the positive constant `K`
enters the time equation after separation, not the spatial equation `X'''' = μ X`.
The latter uses a single choice of boundary condition for both ends. A shape is represented
by a real function on the line, but only its restriction to the beam matters.

## ii. Key definitions

- `BeamModes.SatisfiesBeamEquation` describes the interior equation at a given time.
- `BeamModes.IsSpatialEigenvalue` asks for a witness to `BeamModes.IsSpatialMode`.

## iii. Table of contents

- A. Displacement and boundary traces
- B. The spatial eigenproblem

## iv. References

- [V. Ivrii, *Partial Differential Equations* (§4.2.2, Example 4.2.8, pp. 137–139)][ivrii2026pde].
-/

@[expose] public section

open Set

namespace BeamModes

/-! ## A. Displacement and boundary traces -/

open scoped Topology in
/-- For positive length `L` and positive constant `K`, at each `0 < x < L` the time slice
`u(x, ·)` is differentiable throughout a neighborhood of `t` and its derivative is
differentiable at `t`. The spatial derivatives of `u(·, t)` through order four exist on
`(0,L)`, and `u_tt + K u_xxxx = 0` holds there at `t`. No end conditions are imposed.
The positivity and explicit derivative requirements are conventions of this model.

Source: [V. Ivrii, *Partial Differential Equations* (Example 4.2.8, p. 137,
(4.2.34))][ivrii2026pde]. -/
def SatisfiesBeamEquation (L K : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  0 < L ∧ 0 < K ∧ ∀ x ∈ Ioo 0 L,
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (u x) s) ∧
    DifferentiableAt ℝ (deriv (u x)) t ∧
    (∀ n : ℕ, n < 4 → DifferentiableAt ℝ (iteratedDeriv n (fun y => u y t)) x) ∧
    iteratedDeriv 2 (u x) t + K * iteratedDeriv 4 (fun y => u y t) x = 0

/-- The two choices of end condition: a clamp or a free end.

Source: [V. Ivrii, *Partial Differential Equations* (Example 4.2.8, p. 138,
(4.2.41)–(4.2.43))][ivrii2026pde]. -/
inductive BeamEnd where
  | clamped
  | free

/-- The trace equations at `x` for a shape `X`: a clamp sets the value and first derivative
to zero, a free end the second and third derivatives. Derivatives are taken within `[0,L]`
by convention; this predicate alone does not assert regularity or endpoint membership.

Source: [V. Ivrii, *Partial Differential Equations* (Example 4.2.8, p. 138,
(4.2.41)–(4.2.43); p. 139, free ends after (4.2.47))][ivrii2026pde]. -/
def BeamEnd.HoldsAt (bc : BeamEnd) (L : ℝ) (X : ℝ → ℝ) (x : ℝ) : Prop :=
  match bc with
  | .clamped => X x = 0 ∧ derivWithin X (Icc 0 L) x = 0
  | .free => iteratedDerivWithin 2 X (Icc 0 L) x = 0 ∧ iteratedDerivWithin 3 X (Icc 0 L) x = 0

/-! ## B. The spatial eigenproblem -/

/-- On a beam of length `L > 0`, the real shape `X` is `C⁴` on `[0,L]`, is nonzero somewhere
there and satisfies `X'''' = μ X` on `(0,L)`. At both ends the value and slope vanish for
`clamped`, or the second and third derivatives vanish for `free`. The closed-interval
regularity and one-sided endpoint derivatives are conventions of this formulation.

Source: [V. Ivrii, *Partial Differential Equations* (Example 4.2.8, p. 138, (4.2.39),
(4.2.41)–(4.2.43); p. 139, free ends after (4.2.47))][ivrii2026pde]. -/
structure IsSpatialMode (bc : BeamEnd) (L μ : ℝ) (X : ℝ → ℝ) : Prop where
  span_pos : 0 < L
  smooth : ContDiffOn ℝ 4 X (Icc 0 L)
  nonzero : ∃ x ∈ Icc 0 L, X x ≠ 0
  equation : ∀ x ∈ Ioo 0 L, iteratedDeriv 4 X x = μ * X x
  left : bc.HoldsAt L X 0
  right : bc.HoldsAt L X L

/-- A real `μ` is a spatial eigenvalue for length `L > 0` if a real `C⁴` function on `[0,L]`,
not identically zero there, solves `X'''' = μ X` on `(0,L)` with the same condition at `0`
and `L`: zero value and slope for clamps, or zero second and third derivatives for free ends.
Here `C⁴` up to the boundary and derivatives from inside the beam are explicit conventions.

Source: [V. Ivrii, *Partial Differential Equations* (Example 4.2.8, p. 138, (4.2.39)–(4.2.43);
p. 139, free ends after (4.2.47))][ivrii2026pde]. -/
def IsSpatialEigenvalue (bc : BeamEnd) (L μ : ℝ) : Prop :=
  ∃ X : ℝ → ℝ, IsSpatialMode bc L μ X

end BeamModes
