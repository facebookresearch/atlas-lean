/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Boundary types for the wave equation

At a regular point of a spacetime hypersurface the tests depend only on the unit normal
`ν = (νₜ, νₓ)` and the positive wave speed `c`. The spatial dimension is `n + 1` so that it is
positive. The sphere uses the Euclidean product norm, not the maximum of the component norms.
For the two face conditions the caller supplies the normal in the outward orientation.
-/

@[expose] public section

namespace WaveBoundary

variable {n : ℕ} (c : Set.Ioi (0 : ℝ))
  (ν : Metric.sphere (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) 1)

/-- At speed $c > 0$, a point with spacetime unit normal $ν$ is spacelike when
$|ν_t| > c‖ν_x‖$.

Source: [V. Ivrii, *Partial Differential Equations*
(§9.2.2, Definition 9.2.1, p. 290)][ivrii2021pde] (not read; unverified). -/
def IsSpacelike : Prop :=
  c.val * ‖ν.val.snd‖ < |ν.val.fst|

/-- At speed $c > 0$, a point with spacetime unit normal $ν$ is characteristic when
$|ν_t| = c‖ν_x‖$.

Source: [V. Ivrii, *Partial Differential Equations*
(§9.2.2, Definition 9.2.1, p. 290)][ivrii2021pde] (not read; unverified). -/
def IsCharacteristic : Prop :=
  c.val * ‖ν.val.snd‖ = |ν.val.fst|

/-- At speed $c > 0$, a point with spacetime unit normal $ν$ is timelike when
$|ν_t| < c‖ν_x‖$.

Source: [V. Ivrii, *Partial Differential Equations*
(§9.2.2, Definition 9.2.1, p. 290)][ivrii2021pde] (not read; unverified). -/
def IsTimelike : Prop :=
  |ν.val.fst| < c.val * ‖ν.val.snd‖

/-- The incoming face condition at speed $c > 0$ requires the outward spacetime unit normal
$ν$ to satisfy $c‖ν_x‖ ≤ -ν_t$, including equality.

Source: [V. Ivrii, *Partial Differential Equations*
(§9.2.3, before (9.2.5), p. 290)][ivrii2021pde] (not read; unverified). -/
def IsIncoming : Prop :=
  c.val * ‖ν.val.snd‖ ≤ -ν.val.fst

/-- The outgoing face condition at speed $c > 0$ requires the outward spacetime unit normal
$ν$ to satisfy $c‖ν_x‖ ≤ ν_t$, including equality.

Source: [V. Ivrii, *Partial Differential Equations*
(§9.2.3, before (9.2.5), p. 290)][ivrii2021pde] (not read; unverified). -/
def IsOutgoing : Prop :=
  c.val * ‖ν.val.snd‖ ≤ ν.val.fst

/-- For positive wave speed and an outward spacetime unit normal, the incoming and outgoing
conditions together cover exactly the spacelike and characteristic points. -/
theorem isOutgoing_or_isIncoming_iff :
    IsOutgoing c ν ∨ IsIncoming c ν ↔ IsSpacelike c ν ∨ IsCharacteristic c ν := by
  unfold IsOutgoing IsIncoming IsSpacelike IsCharacteristic
  rw [← le_abs, le_iff_lt_or_eq]

end WaveBoundary
