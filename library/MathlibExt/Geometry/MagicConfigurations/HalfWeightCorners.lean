/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Three half-weight corner sums force the fourth

In the discharging argument for magic configurations, a blue quadrangle carries a weight on
each of its four sides, cyclically ordered. At a corner lying on one red circle and exactly
two blue circles, the weights of the two sides meeting there sum to one half. Three such
corners force the fourth sum to be one half as well: this is the arithmetic step of the proof
of Claim 6, and it holds for any four reals.

## References

* E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi and G. Rote, *There Are Not Too Many Magic
  Configurations*, Discrete Comput. Geom. 39 (2008), 3–16, the proof of Claim 6,
  https://doi.org/10.1007/s00454-007-9023-0 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Geometry.MagicConfigurations

/-- **Three half-weight corner sums force the fourth.** For four cyclically ordered side
weights `w₁, w₂, w₃, w₄`, if the first three consecutive pairs each sum to one half, so does
the fourth, `w₄ + w₁`.

The source's weights are positive, by its Theorem 3; the hypotheses `_hw₁`, `_hw₂`, `_hw₃`
and `_hw₄` record that and carry a leading underscore because the conclusion holds for any
four reals.

Source: E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi and G. Rote, *There Are Not Too Many
Magic Configurations*, Discrete Comput. Geom. 39 (2008), 3–16, the three equalities and their
consequence in the proof of Claim 6, with the positivity of the weights from Theorem 3,
https://doi.org/10.1007/s00454-007-9023-0 (not read; unverified). -/
theorem add_eq_half_of_three_half_corners {w₁ w₂ w₃ w₄ : ℝ}
    (_hw₁ : 0 < w₁) (_hw₂ : 0 < w₂) (_hw₃ : 0 < w₃) (_hw₄ : 0 < w₄)
    (h₁₂ : w₁ + w₂ = 1 / 2) (h₂₃ : w₂ + w₃ = 1 / 2) (h₃₄ : w₃ + w₄ = 1 / 2) :
    w₄ + w₁ = 1 / 2 := by
  linarith

end MathlibExt.Geometry.MagicConfigurations
