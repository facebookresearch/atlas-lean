/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.WeakMordellWeil
import Mathlib.Tactic.NormNum

/-!
# Tests for the weak Mordell–Weil theorem
-/

namespace MathlibExtTest.AlgebraicGeometry.EllipticCurve.WeakMordellWeil

open MathlibExt.AlgebraicGeometry.EllipticCurve

-- The test curve `y² = x³ - x` over `ℚ`.
private def curve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -1, 0⟩

private instance : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    isUnit_iff_ne_zero]

-- The points of `y² = x³ - x` over `ℚ` modulo their doubles form a finite group.
example : Finite (WeierstrassCurve.Projective.Point curve ⧸
    (nsmulAddMonoidHom 2 : WeierstrassCurve.Projective.Point curve →+ _).range) :=
  weakMordellWeil curve le_rfl

-- Equivalently, the subgroup of `n`-th multiples has finite index.
example {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] {n : ℕ}
    (hn : 2 ≤ n) :
    (nsmulAddMonoidHom n : WeierstrassCurve.Projective.Point W →+ _).range.FiniteIndex :=
  have := weakMordellWeil W hn
  AddSubgroup.finiteIndex_of_finite_quotient

end MathlibExtTest.AlgebraicGeometry.EllipticCurve.WeakMordellWeil
