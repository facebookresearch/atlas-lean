/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.BochnerMartinelliForm

/-!
# Tests for the Bochner–Martinelli differential form

* For $n = 1$, the wedge $A_1$ is $d\zeta_1$.
* The real orientation takes the value $1$ on the standard basis.
* The form depends only on $\zeta - z$.
-/

open MathlibExt.Analysis.Complex.BochnerMartinelliForm

namespace MathlibExtTest.Analysis.Complex.BochnerMartinelliForm

-- For `n = 1`, removing `dζ̄₁` from `dζ̄₁, dζ₁` leaves `A₁ = dζ₁`.
example (v : EuclideanSpace ℝ (Fin (1 * 2))) : wedgeOmitting 1 0 ![v] = complexCoord 1 0 v := by
  let _ : Unique (Fin (1 * 2 - 1)) := inferInstanceAs (Unique (Fin 1))
  have h : omitIndex 1 0 default = finProdFinEquiv (0, 1) := by decide
  rw [wedgeOmitting, AlternatingMap.compLinearMap_apply]
  change Matrix.det (Matrix.of fun c r => orderedOneForm 1 (omitIndex 1 0 r) (![v] c)) = _
  rw [Matrix.det_unique]
  simp only [Matrix.of_apply, Matrix.cons_val_fin_one, orderedOneForm, h, Equiv.symm_apply_apply]
  rfl

-- The real orientation `dx₁ ∧ dy₁ ∧ ⋯ ∧ dxₙ ∧ dyₙ` is `1` on the standard basis.
example (n : ℕ) [NeZero n] : realOrientation n (fun c => EuclideanSpace.single c 1) = 1 := by
  have : (fun r c : Fin (n * 2) => (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ _) r) =
      (1 : Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ) := by
    ext r c
    simp [Matrix.one_apply]
  simp only [realOrientation, WantedExt.Geometry.BoundaryDifferentialFormsWanted.coordinateWedge,
    id]
  rw [this, Matrix.det_one]

-- The form depends only on `ζ - z`: `ω(ζ, z) = ω(ζ - z, 0)`.
example (n : ℕ) [NeZero n] (z ζ : EuclideanSpace ℝ (Fin (n * 2))) (h : ζ ≠ z) :
    bochnerMartinelliForm n z ζ h = bochnerMartinelliForm n 0 (ζ - z) (sub_ne_zero.mpr h) := by
  simp only [bochnerMartinelliForm, map_sub, map_zero, sub_zero]

end MathlibExtTest.Analysis.Complex.BochnerMartinelliForm
