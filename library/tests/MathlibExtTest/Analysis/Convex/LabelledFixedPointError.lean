/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LabelledFixedPointError
import Mathlib.Tactic

/-! # Tests for a fully labelled cell as an approximate fixed-point certificate -/

open Convexity Set MathlibExt.Analysis.Convex.LabelledFixedPointError

private abbrev D := StdSimplex ℝ (Fin 2)
private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def split (s : ℝ) (hs : s ∈ Icc 0 1) : D := by
  refine ⟨Finsupp.equivFunOnFinite.symm ![s, 1 - s], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hs.1
    · exact sub_nonneg.mpr hs.2
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i : Fin 2, ![s, 1 - s] i) = 1
    simp [Fin.sum_univ_two]

private noncomputable def mid : D := split (1 / 2) (by constructor <;> norm_num)
private noncomputable def left : D := split (1 / 4) (by constructor <;> norm_num)
private noncomputable def right : D := split (3 / 4) (by constructor <;> norm_num)
private noncomputable def cell : Affine.Simplex ℝ E 1 :=
  ⟨![coordinates left, coordinates right], affineIndependent_of_ne ℝ fun h => by
    have := congrArg (fun x : E => x 0) h
    change (1 / 4 : ℝ) = 3 / 4 at this
    norm_num at this⟩

-- The canonical modulus vanishes at every nonnegative radius for a constant self-map.
private theorem modulus_const (p : D) {r : ℝ} (hr : 0 ≤ r) :
    simplexModulus (ContinuousMap.const D p) r = 0 := by
  let K := {z : D × D | dist (coordinates z.1) (coordinates z.2) ≤ r}
  have hK : K.Nonempty := ⟨(p, p), by simpa [K] using hr⟩
  unfold simplexModulus
  simp only [ContinuousMap.const_apply, dist_self]
  rw [hK.image_const, csSup_singleton]

-- Neither endpoint is fixed. The decreasing coordinates are 1 at the left endpoint and 0 at
-- the right, so this checks a nonidentity labelling and the Euclidean norm on both residuals.
example : ∀ v : Fin 2,
    ‖coordinates mid - cell.points v‖ ^ 2 = 1 / 8 ∧
    ‖coordinates mid - cell.points v‖ ≤ Real.sqrt 2 * Metric.diam cell.closedInterior := by
  let z : Fin 2 → D := ![left, right]
  let label := Equiv.swap (0 : Fin 2) 1
  have hz (v) : coordinates (z v) = cell.points v := by fin_cases v <;> rfl
  have hdrop (v) : mid.weights (label v) < (z v).weights (label v) := by
    fin_cases v <;> norm_num [z, label, left, right, mid, split]
  have cert := labelled_simplex_residual_bound (ContinuousMap.const D mid) cell z hz le_rfl
    label label.surjective hdrop
  intro v
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases v
    · change ((1 / 2 : ℝ) - 1 / 4) ^ 2 + ((1 - 1 / 2) - (1 - 1 / 4)) ^ 2 = 1 / 8
      norm_num
    · change ((1 / 2 : ℝ) - 3 / 4) ^ 2 + ((1 - 1 / 2) - (1 - 3 / 4)) ^ 2 = 1 / 8
      norm_num
  · have h := (cert v).2
    rw [modulus_const mid Metric.diam_nonneg, add_zero, hz] at h
    norm_num at h ⊢
    exact h
