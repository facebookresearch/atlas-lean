/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine distortion of full-dimensional simplices

Opposite points of the inscribed ball give a lower bound on the length available in every
unit direction. Applying an affine map to these points bounds its operator norm in terms
of the reference inradius and the diameter of the target.

The convention here uses the radius of the ball. J.-L. Guermond, *Local interpolation on
affine meshes*, M661 (Fall 2015), Chapter 5, Lemma 5.1 and Definition 5.2, pp. 59–60,
https://people.tamu.edu/~guermond/M661_FALL_2015/chap5.pdf, uses the diameter.
-/

@[expose] public section

namespace MathlibExt.Analysis.ShapeRegularAffineScalingWanted

open Affine

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The closed simplex, including its faces. -/
noncomputable def simplexSet (S : Simplex ℝ V d) : Set V :=
  convexHull ℝ (Set.range S.points)

variable [NeZero d]

/-- A uniform bound on the ratio of diameter to inradius. -/
def IsShapeRegular (𝒯 : Set (Set (Simplex ℝ V d))) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ 𝒯_h ∈ 𝒯, ∀ S ∈ 𝒯_h, 0 < S.inradius ∧
    Metric.diam (simplexSet S) / S.inradius ≤ σ

/-- The ball about the incenter of radius equal to the inradius lies in the filled simplex. -/
theorem closedBall_incenter_subset (S : Simplex ℝ V d) :
    Metric.closedBall S.incenter S.inradius ⊆ simplexSet S := by
  let B : AffineBasis (Fin (d + 1)) ℝ V :=
    ⟨S.points, S.independent, S.affineSpan_eq_top (by simp)⟩
  intro x hx
  change x ∈ convexHull ℝ (Set.range B)
  rw [B.convexHull_eq_nonneg_coord]
  intro i
  have hdist : S.signedInfDist i S.incenter - S.signedInfDist i x ≤ dist x S.incenter := by
    unfold Simplex.signedInfDist AffineSubspace.signedInfDist
    rw [signedDist_triangle_left]
    exact signedDist_le_dist _ _ _
  rw [S.signedInfDist_incenter] at hdist
  have hnonneg : 0 ≤ S.signedInfDist i x := by linarith [Metric.mem_closedBall.mp hx]
  have hcoord := S.signedInfDist_affineCombination i (B.sum_coord_apply_eq_one x)
  change S.signedInfDist i (Finset.univ.affineCombination ℝ B fun j => B.coord j x) =
    B.coord i x * ‖S.points i -ᵥ S.altitudeFoot i‖ at hcoord
  rw [B.affineCombination_coord_eq_self, ← dist_eq_norm_vsub] at hcoord
  rw [hcoord] at hnonneg
  exact nonneg_of_mul_nonneg_left hnonneg (S.height_pos i)

/-- The image of a diameter of the reference ball fits inside the target simplex. -/
theorem opNorm_le_diam_div (R S : Simplex ℝ V d) (e : V ≃L[ℝ] V) (b : V)
    (hmap : Set.MapsTo (fun x => e x + b) (simplexSet R) (simplexSet S)) :
    ‖e.toContinuousLinearMap‖ ≤ Metric.diam (simplexSet S) / (2 * R.inradius) := by
  have hr := R.inradius_pos
  have hb : Bornology.IsBounded (simplexSet S) :=
    ((Set.finite_range S.points).isCompact_convexHull ℝ).isBounded
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let w := R.inradius • v
  have hw : ‖w‖ = R.inradius := by simp [w, norm_smul, hv, abs_of_pos hr]
  have hp : R.incenter + w ∈ simplexSet R :=
    closedBall_incenter_subset R (by simp [Metric.mem_closedBall, hw])
  have hm : R.incenter - w ∈ simplexSet R :=
    closedBall_incenter_subset R (by simp [Metric.mem_closedBall, hw])
  have hd := Metric.dist_le_diam_of_mem hb (hmap hp) (hmap hm)
  change ‖e v‖ ≤ _
  rw [le_div_iff₀ (by positivity : 0 < 2 * R.inradius)]
  change dist (e (R.incenter + w) + b) (e (R.incenter - w) + b) ≤ _ at hd
  rw [dist_add_right, dist_eq_norm, ← map_sub, add_sub_sub_cancel, ← two_smul ℝ,
    map_smul, norm_smul] at hd
  simp only [w, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hd
  linarith

/-- Both bounds for the affine map between two filled simplices. -/
theorem affine_simplex_bounds (R S : Simplex ℝ V d) (e : V ≃L[ℝ] V) (b : V)
    (hmap : Set.BijOn (fun x => e x + b) (simplexSet R) (simplexSet S)) :
    ‖e.toContinuousLinearMap‖ ≤ Metric.diam (simplexSet S) / (2 * R.inradius) ∧
    ‖e.symm.toContinuousLinearMap‖ ≤ Metric.diam (simplexSet R) / (2 * S.inradius) := by
  refine ⟨opNorm_le_diam_div R S e b hmap.mapsTo, ?_⟩
  apply opNorm_le_diam_div S R e.symm (-e.symm b)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hmap.surjOn hy
  simpa using hx

/-- Shape regularity controls the condition number by a constant of the reference simplex. -/
theorem affine_simplex_condition (R : Simplex ℝ V d) :
    ∃ Cref : ℝ, 0 ≤ Cref ∧
      ∀ (𝒯 : Set (Set (Simplex ℝ V d))) (σ : ℝ) (_ : IsShapeRegular 𝒯 σ)
        (𝒯_h : Set (Simplex ℝ V d)) (_ : 𝒯_h ∈ 𝒯) (S : Simplex ℝ V d) (_ : S ∈ 𝒯_h)
        (e : V ≃L[ℝ] V) (b : V)
        (_ : Set.BijOn (fun x => e x + b) (simplexSet R) (simplexSet S)),
        ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ Cref * σ := by
  have hr := R.inradius_pos
  refine ⟨Metric.diam (simplexSet R) / (4 * R.inradius), by positivity, ?_⟩
  intro 𝒯 σ hreg 𝒯_h hmem S hS e b hmap
  obtain ⟨hs, hratio⟩ := hreg.2 𝒯_h hmem S hS
  obtain ⟨h, h'⟩ := affine_simplex_bounds R S e b hmap
  calc
    _ ≤ (Metric.diam (simplexSet S) / (2 * R.inradius)) *
        (Metric.diam (simplexSet R) / (2 * S.inradius)) :=
      mul_le_mul h h' (norm_nonneg _) (by positivity)
    _ = (Metric.diam (simplexSet R) / (4 * R.inradius)) *
        (Metric.diam (simplexSet S) / S.inradius) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

end MathlibExt.Analysis.ShapeRegularAffineScalingWanted
