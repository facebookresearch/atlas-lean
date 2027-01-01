/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnalyticPeriodSourcesBaseRealization

/-!
# Tests for the analytic base

Integral scalars are bounded by one on the stalks, while the inverse of the residue
characteristic is not integral.
-/

open MathlibExt.AlgebraicGeometry GeneralPadicCoefficientFields
open WantedExt.AlgebraicGeometry.AnalyticPeriodSources

variable (p : ℕ) [Fact p.Prime] (K : BaseField p)

example (a : BaseField.carrier p K) (ha : ‖a‖ ≤ 1) :
    let B := baseRealization p K
    ∀ x : B.model.valued.space, (B.model.valued.valuation x).vle
      (B.model.valued.space.presheaf.germ ⊤ x (by trivial) (B.model.globalRing (B.ring a))) 1 := by
  intro B x
  have h := (B.model.valuation_normalized x (B.ring a) 1).mpr
    ((B.model.point x).property.2 _ ((B.integers a).mpr ha))
  simpa only [map_one] using h

example :
    let B := baseRealization p K
    B.ring (p : BaseField.carrier p K)⁻¹ ∉ B.pair.plus := by
  intro B
  rw [B.integers]
  change ¬ ‖(p : BaseField.carrier p K)⁻¹‖ ≤ 1
  have hp : ‖(p : BaseField.carrier p K)‖ = ‖(p : ℚ_[p])‖ := by
    simpa only [map_natCast] using norm_algebraMap' (BaseField.carrier p K) (p : ℚ_[p])
  rw [norm_inv, hp, Padic.norm_p, inv_inv, not_le]
  exact_mod_cast (Fact.out : p.Prime).one_lt
