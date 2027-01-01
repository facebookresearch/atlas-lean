/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Periodicity of the complex tangent

Mathlib's `Complex.tan_add_pi` applies even at poles because division by zero gives zero.
On the usual domain of tangent, we also record that the shifted denominator is nonzero.
-/

open scoped Real

namespace Complex

/-- If $z \in \mathbb{C}$ satisfies $\cos z \ne 0$, then $\cos(z+\pi) \ne 0$ and
$\tan(z+\pi) = \tan z$.

Source: M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*
(edition 1.6, §3.4, Proposition 3.4.5, p. 49) (not read; unverified).

Source: [R. Gardner, *Complex Variables* (§3.34, Note 3.34.B, p. 2, and the note after the
definition on p. 5) (not read; unverified)][gardner2024trigonometric]. -/
public theorem cos_add_pi_ne_zero_and_tan_add_pi {z : ℂ} (hz : cos z ≠ 0) :
    cos (z + π) ≠ 0 ∧ tan (z + π) = tan z :=
  ⟨by rwa [cos_add_pi, neg_ne_zero], tan_add_pi z⟩

end Complex
