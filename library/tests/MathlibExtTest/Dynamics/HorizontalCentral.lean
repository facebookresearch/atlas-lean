/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Dynamics.HorizontalCentral

open Finset HorizontalCentral
open MathlibExt.Analysis.ViscositySolutionsWanted

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

-- The same tuple satisfies the existing no-collision predicate.
example {n : ℕ} {hn : 2 ≤ n} {m : Fin n → ℝ} {hm : ∀ i, 0 < m i} {q : Fin n → Plane}
    (h : normalized hn m hm q) :
    ViscositySolutions.WithoutCollisions (WithLp.toLp 2 q) :=
  fun i j hij => (h.1 i j hij).ne'

-- The first body is on the right. Unequal masses check which weight appears in each sum.
example : normalized (n := 2) le_rfl ![9, 18] (by norm_num [Fin.forall_fin_two])
    ![!₂[2, 0], !₂[-1, 0]] := by
  let q : Fin 2 → Plane := ![!₂[2, 0], !₂[-1, 0]]
  have hdist : ‖q 0 - q 1‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_eq_iff_eq_sq (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)]
    norm_num [q, Real.norm_eq_abs]
  have hne : q 0 ≠ q 1 := fun h => by simp [h] at hdist
  have hinj : Function.Injective q := Matrix.injective_pair_iff_ne.mpr hne
  apply (rules le_rfl ![9, 18] (by norm_num [Fin.forall_fin_two]) q).2.1.mpr
  refine ⟨hinj, rfl, ?_⟩
  have hdist' : ‖q 1 - q 0‖ = 3 := (norm_sub_rev _ _).trans hdist
  simp only [Fin.forall_fin_two, show univ.erase (0 : Fin 2) = {1} by decide,
    show univ.erase (1 : Fin 2) = {0} by decide, sum_singleton, hdist, hdist']
  norm_num [q]
