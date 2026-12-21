/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.CoordinateComplement
import Mathlib.Analysis.Complex.Basic

/-! # Coordinates on complements of subspheres -/

open Metric WithLp CoordinateSphere

noncomputable section

-- Keeping the sign matters even in the plane: this point lies on the negative open semicircle.
example :
    let z := toLp 2 ((3 / 5 : ℝ), (-4 / 5 : ℝ))
    ∃ x : Complement ℝ ℝ, x.val.val = z ∧ ((complementHomeomorph ℝ ℝ x).1 : ℝ) = -1 := by
  intro z
  have hz : ‖z‖ ^ 2 = 1 := by rw [prod_norm_sq_eq_of_L2]; norm_num [z, Real.norm_eq_abs]
  let x : Complement ℝ ℝ := ⟨⟨z, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg z])⟩,
    by change (-4 / 5 : ℝ) ≠ 0; norm_num⟩
  refine ⟨x, rfl, ?_⟩
  rw [complementHomeomorph_direction]
  norm_num [x, z, Real.norm_eq_abs]

-- In S³ ⊂ ℂ² both coordinate circles are genuine circles. At time one half, the complex
-- direction stays i while the unbounded chart coordinate 6+2i halves; this is not a fixed point.
example :
    let e := complementHomeomorph ℂ ℂ
    let v : sphere (0 : ℂ) 1 := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    let x := e.symm (v, 6 + 2 * Complex.I)
    let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    e (complementHomotopy ℂ ℂ (t, x)) = (v, 3 + Complex.I) := by
  intro e v x t
  have h : e x = (v, 6 + 2 * Complex.I) := e.apply_symm_apply _
  rw [complementHomotopy_coords, h]
  refine Prod.ext ?_ ?_
  · rfl
  · change (1 - 1 / 2 : ℝ) • (6 + 2 * Complex.I) = 3 + Complex.I
    rw [Complex.real_smul]; push_cast; ring

-- Even the empty-sphere case works (the second vector space is zero).
example : IsEmpty (Complement ℝ (Fin 0 → ℝ)) :=
  ⟨fun x => x.property (Subsingleton.elim _ _)⟩
