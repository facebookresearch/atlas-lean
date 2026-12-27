/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliardPonceletShared

/-!
# Billiard half-steps between two confocal ellipses

For semiaxes `a, b` and `A, B` of the table and caustic, respectively, the weighted
pairing uses the ratios `p = a / A` and `q = b / B`. A table point at parameter `t`
lies on the tangent at parameter `u` of the caustic precisely when the pairing is one.
Its symmetry lets the same relation describe both halves of a billiard side.
-/

@[expose] public section

open Real
open MathlibExt.Dynamics.EllipticBilliardPonceletShared

namespace MathlibExt.Dynamics.EllipticBilliard

/-- The symmetric expression in the tangent equation. -/
noncomputable def pairing (p q t u : ℝ) : ℝ :=
  p * cos t * cos u + q * sin t * sin u

/-- The directed half-step in the lifted eccentric anomalies. -/
def Link (p q t u : ℝ) : Prop :=
  t < u ∧ u < t + π ∧ pairing p q t u = 1

/-- The first partial derivative of the pairing. -/
noncomputable def slope (p q t u : ℝ) : ℝ :=
  -(p * sin t * cos u) + q * cos t * sin u

/-- Length between a point on the table and a point on the caustic. -/
noncomputable def spanLength (a b A B t u : ℝ) : ℝ :=
  euclidDist (ellipsePoint a b t) (ellipsePoint A B u)

end MathlibExt.Dynamics.EllipticBilliard
