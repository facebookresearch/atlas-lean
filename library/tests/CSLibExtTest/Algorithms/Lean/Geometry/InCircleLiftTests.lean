/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.InCircleLift
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.NormNum

/-!
# Lifted in-circle test fixtures

For the triangle `(0,0), (2,0), (0,2)`, the center is `(1,1)`, the squared radius is `2`,
and the lifted plane has height `2x + 2y`. The three query points `(1,1)`, `(2,2)` and `(3,3)`
are inside, on and outside the circumcircle respectively. The corresponding determinants
are `8`, `0` and `-24`; swapping the second and third vertices reverses the sign.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "p₀" => (!₂[0, 0] : Plane)
local notation "p₁" => (!₂[2, 0] : Plane)
local notation "p₂" => (!₂[0, 2] : Plane)
local notation "z" => (fun u : Plane => u 0 ^ 2 + u 1 ^ 2)
local notation "row" => (fun u : Plane => ![u 0, u 1, z u, 1])

private noncomputable def triangle : Affine.Triangle ℝ Plane where
  points := ![p₀, p₁, p₂]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv i
    rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hv
    have hx := congrArg (fun u : Plane => u 0) hv
    have hy := congrArg (fun u : Plane => u 1) hv
    have hw' : w 0 + w 1 + w 2 = 0 := Fin.sum_univ_three w ▸ hw
    norm_num at hx hy
    have h₀ : w 0 = 0 := by linarith only [hw', hx, hy]
    fin_cases i
    · exact h₀
    · exact hx
    · exact hy

private noncomputable def height : Plane →ᵃ[ℝ] ℝ :=
  LinearMap.toAffineMap ((2 : ℝ) • EuclideanSpace.projₗ 0 + (2 : ℝ) • EuclideanSpace.projₗ 1)

private theorem height_interpolates (i : Fin 3) : height (triangle.points i) = z (triangle.points i) := by
  fin_cases i <;> norm_num [height, triangle]

private theorem center_eq : triangle.circumcenter = (!₂[1, 1] : Plane) := by
  symm
  apply triangle.eq_circumcenter_of_dist_eq (r := dist p₀ !₂[1, 1])
  · rw [triangle.affineSpan_eq_top finrank_euclideanSpace_fin]
    trivial
  · intro i
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    fin_cases i <;> norm_num [triangle, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

-- Direct metric check, independent of the in-circle theorem.
example :
    dist !₂[1, 1] triangle.circumcenter < triangle.circumradius ∧
    dist !₂[2, 2] triangle.circumcenter = triangle.circumradius ∧
    triangle.circumradius < dist !₂[3, 3] triangle.circumcenter := by
  rw [← triangle.dist_circumcenter_eq_circumradius 0, center_eq]
  refine ⟨(sq_lt_sq₀ dist_nonneg dist_nonneg).mp ?_, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_,
    (sq_lt_sq₀ dist_nonneg dist_nonneg).mp ?_⟩ <;>
    norm_num [triangle, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

-- Independently verify that the proposed height is the unique interpolant.
example : ∃! L : Plane →ᵃ[ℝ] ℝ, ∀ i, L (triangle.points i) = z (triangle.points i) := by
  refine ⟨height, height_interpolates, fun L h => ?_⟩
  apply AffineMap.ext_on (triangle.affineSpan_eq_top finrank_euclideanSpace_fin)
  rintro _ ⟨i, rfl⟩
  exact (h i).trans (height_interpolates i).symm

-- Check the three vertical positions directly.
example : z !₂[1, 1] < height !₂[1, 1] ∧ z !₂[2, 2] = height !₂[2, 2] ∧
    height !₂[3, 3] < z !₂[3, 3] := by
  norm_num [height]

private theorem fixture_det (u : Plane) : (Matrix.of ![row p₀, row p₁, row p₂, row u]).det =
    8 * u 0 + 8 * u 1 - 4 * z u := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

-- The determinant assertions do not use the theorem under test.
example : (Matrix.of ![row p₀, row p₁, row p₂, row !₂[1, 1]]).det = 8 ∧
    (Matrix.of ![row p₀, row p₁, row p₂, row !₂[2, 2]]).det = 0 ∧
    (Matrix.of ![row p₀, row p₁, row p₂, row !₂[3, 3]]).det = -24 := by
  rw [fixture_det !₂[1, 1], fixture_det !₂[2, 2], fixture_det !₂[3, 3]]
  norm_num

example : (Matrix.of ![row p₀, row p₂, row p₁, row !₂[1, 1]]).det = -8 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

-- Client: a positive determinant implies the lifted center is below the plane.
example : z !₂[1, 1] < height !₂[1, 1] := by
  have hs : (!₂[1, 1] : Plane) ∉ Set.range triangle.points := by
    rintro ⟨i, hi⟩
    have h₀ := congrArg (fun u : Plane => u 0) hi
    fin_cases i <;> norm_num [triangle] at h₀
  obtain ⟨_, hbelow, hdet⟩ := inside_circumcircle_iff_below_paraboloid_plane triangle !₂[1, 1] hs
  apply (hbelow height height_interpolates).mp
  refine (hdet ?_).mpr ?_
  · norm_num [triangle, cross_apply]
  · change 0 < (Matrix.of ![row p₀, row p₁, row p₂, row !₂[1, 1]]).det
    rw [fixture_det !₂[1, 1]]
    norm_num

end Cslib.Algorithms.Lean.Geometry
