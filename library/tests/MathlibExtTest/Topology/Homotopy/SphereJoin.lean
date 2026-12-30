/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SphereJoin
import Mathlib.Tactic

/-! Check endpoint identifications and radii, including the join of two zero-spheres. -/

open TopologicalJoin Metric
noncomputable section
namespace SphereJoinTest

private def east : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
private def west : sphere (0 : ℝ) 1 := ⟨-1, by simp⟩

-- At zero both choices of second sign give one point, but the first sign is visible.
example : segment 0 east east = segment 0 east west ∧
    segment 0 east east ≠ segment 0 west east := by
  refine ⟨segment_eq_iff.mpr ⟨rfl, Or.inr rfl, Or.inl rfl⟩, fun h ↦ ?_⟩
  have e := (segment_eq_iff.mp h).2.1.resolve_left zero_ne_one
  have bad := congrArg Subtype.val e; norm_num [east, west] at bad

-- Squared radius is the parameter, not radius or its linear interpolation.
example : let t : unitInterval := ⟨16 / 25, by norm_num, by norm_num⟩
    (orthogonal ℝ ℝ (segment t west east)).val =
      WithLp.toLp 2 ((-3 / 5 : ℝ), (4 / 5 : ℝ)) := by
  intro t; rw [orthogonal_segment]; apply WithLp.ofLp_injective 2; apply Prod.ext
  · change Real.sqrt (1 - 16 / 25) * (-1) = _
    have e : Real.sqrt (1 - 16 / 25) = 3 / 5 := (Real.sqrt_eq_iff_eq_sq (by norm_num)
      (by norm_num)).mpr (by norm_num)
    rw [e]; norm_num
  · change Real.sqrt (16 / 25) * 1 = _
    rw [mul_one]; exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

-- The literal cylinder quotient is empty when one factor is empty. The sphere theorem
-- excludes the zero vector space in either factor; it does not silently adjoin an end.
example : IsEmpty (Space Empty Bool) := ⟨fun q ↦ by
  obtain ⟨⟨_, e, _⟩, _⟩ := Quotient.mk_surjective q; exact isEmptyElim e⟩

example : Space (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  spheres 1 1

end SphereJoinTest
