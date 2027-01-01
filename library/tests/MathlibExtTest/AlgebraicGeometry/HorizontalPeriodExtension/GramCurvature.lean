/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.GramCurvature

/-! # Laplacian sign for a local frame -/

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

example {k : ℕ} {p : ℤ} {s : Fin k → ℂ → E} (ds : ∀ i, AnalyticAt ℂ (s i) z)
    (hs : ∀ᶠ t in nhds z, IsFrame (level H p t) (fun i => s i t)) :
    Laplacian.laplacian (fun t => Real.log ‖(gram H (fun i => s i t)).det‖) z ≤ 0 := by
  rw [gram_laplacian H hz ds hs]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (project_energy H hz p).2

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
