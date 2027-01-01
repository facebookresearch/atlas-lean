/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.HorizontalJet

/-! # Horizontal derivatives and the trace estimate -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

example (z : ℂ) : dz (fun w : ℂ => w) z = 1 ∧ db (fun w : ℂ => w) z = 0 := by
  change dz id z = 1 ∧ db id z = 0
  simp [wirtinger, Complex.I_mul_I]
  norm_num

example (z : ℂ) : HorizontalAt (fun _ => (2 : ℂ)) (fun _ => 0) (fun _ => 0) z := by
  constructor <;> first | exact contDiffAt_const | simp [wirtinger]

example (z : ℂ) (W T R : ℂ → ℂ) (h : ∀ᶠ w in nhds z, HorizontalAt W T R w) :
    db T z = 0 := by
  rw [(horizontal_flat h).1, mul_comm, sub_self]

example (z : ℂ) (W T R : ℂ → ℂ) (h : ∀ᶠ w in nhds z, HorizontalAt W T R w)
    (hw : star (W z) = W z) (hr : R z = -star (T z)) (hy : db R z = -star (dz T z)) :
    0 ≤ (horizontalEnergy (ContinuousLinearMap.id ℂ ℂ) T R z).re := by
  let φ := Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)
  have eq : ∀ x, (ContinuousLinearMap.id ℂ ℂ) x = (φ x).trace := by
    intro x
    simp [φ, Matrix.trace, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  have ha (x : ℂ) : φ (star x) = star (φ x) := by
    simp [φ, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  exact (horizontal_curvature h φ eq (by rw [← ha, hw]) (by rw [hr, map_neg, ha])
    (by rw [hy, map_neg, ha])).2.1

example :
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let K := T * star T - star T * T
    (K * K).trace = 2 ∧ (star T * T).trace = 1 := by
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    Matrix.vecMul, dotProduct]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
