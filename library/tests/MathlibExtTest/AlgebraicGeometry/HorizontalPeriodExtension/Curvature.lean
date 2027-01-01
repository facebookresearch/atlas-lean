/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Curvature

/-! # Curvature at positive and zero density -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} (hz : 0 < z.im)
include hz

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

example (hn : (density H z).re = 0) : dz (density H) z = 0 := by
  have h := (density_curvature H hz).2.2
  rw [hn, zero_pow (by decide : 3 ≠ 0), zero_mul, zero_sub, mul_neg, neg_nonneg] at h
  by_contra he
  exact (mul_pos (gradingConstant_pos H) (sq_pos_of_pos (norm_pos_iff.mpr he))).not_ge h

example (hp : 0 < (density H z).re) :
    (density H z).re / gradingConstant H ≤
    ((density H z).re * (db (dz (density H)) z).re - ‖dz (density H) z‖ ^ 2) /
      (density H z).re ^ 2 := by
  rw [div_le_div_iff₀ (gradingConstant_pos H) (sq_pos_of_pos hp), mul_comm _ (gradingConstant H),
    ← pow_succ']
  exact (density_curvature H hz).2.2

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
