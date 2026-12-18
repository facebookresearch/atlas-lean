/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.AutoCrossCovariance
import Mathlib.Tactic.NormNum

/-!
# Tests for the auto cross covariance transform
-/

open Domains.Biology.ComputationalBiology.AutoCrossCovariance

/-- With `p = 3` scales and lags up to `L = 5`, the ACC vectors of proteins of lengths `6` and
`100` are both points of `EuclideanSpace ℝ (Fin 45)`, so their Euclidean distance is defined. -/
example (z : Fin 3 → Fin 6 → ℝ) (z' : Fin 3 → Fin 100 → ℝ) :
    0 ≤ dist (accVector 5 z : EuclideanSpace ℝ (Fin 45)) (accVector 5 z') :=
  dist_nonneg

/-- The space of ACC vectors for `p = 3` and `L = 5` has dimension `3 ^ 2 * 5 = 45`. -/
example : Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 * 3 * 5))) = 3 ^ 2 * 5 := by
  simp

/-! A protein of length `4` encoded by two scales, `z 0 = (1, 2, 3, 4)` and `z 1 = (1, 0, 0, 0)`,
with lags up to `L = 2`: the component of index `(j * 2 + k) * 2 + (l - 1)` is the covariance of
scales `j` and `k` at lag `l`. -/

local notation "z₀" => (![![1, 2, 3, 4], ![1, 0, 0, 0]] : Fin 2 → Fin 4 → ℝ)

/-- The auto covariance of scale `0` at lag `1` is `(1 * 2 + 2 * 3 + 3 * 4) / 3 = 20 / 3`. -/
example : accVector 2 z₀ 0 = 20 / 3 := by
  norm_num [accVector, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Fin.divNat, Fin.modNat]

/-- The auto covariance of scale `0` at lag `2` is `(1 * 3 + 2 * 4) / 2 = 11 / 2`. -/
example : accVector 2 z₀ 1 = 11 / 2 := by
  norm_num [accVector, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Fin.divNat, Fin.modNat]

/-- Cross covariances are not symmetric: at lag `1`, scale `0` followed by scale `1` gives
`C 0 1 1 = 0`, while scale `1` followed by scale `0` gives `C 1 0 1 = (1 * 2) / 3 = 2 / 3`. -/
example : accVector 2 z₀ 2 = 0 ∧ accVector 2 z₀ 4 = 2 / 3 := by
  norm_num [accVector, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Fin.divNat, Fin.modNat]

/-- A lag outside the range `l < n`: for a protein of length `2` and the lag `l = 2`, no pair of
residues is `2` positions apart, and the component is `0`. -/
example (z : Fin 1 → Fin 2 → ℝ) : accVector 2 z 1 = 0 := by
  simp [accVector, Fin.divNat, Fin.modNat]
