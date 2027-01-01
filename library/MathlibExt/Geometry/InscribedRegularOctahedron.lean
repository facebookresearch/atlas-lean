/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
OWR-3385-015: Every C^∞-embedded two-sphere in R^3 contains six points
spanning a regular octahedron.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import MathlibExt.Geometry.InscribedRegularOctahedronSphere

import MathlibExt.Geometry.OctahedralWinding.SpherePoles
import MathlibExt.Geometry.OctahedralWinding.SampleZeros
import Mathlib.Tactic

/-!
# Regular octahedra on smoothly embedded spheres

The construction in `OctahedralWinding.sphere_poles` supplies the data
for `OctahedralWinding.sample_zeros`. Label the resulting diameter
endpoints in opposite pairs and compute their Euclidean distances
from the dot products of the signed frame vectors.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExt.Geometry.InscribedRegularOctahedronWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-3385-015`), CC BY 4.0. -/

/-- Opposite vertex pairs of the octahedron, labelled `0..5` with opposite
pairs `(0,1)`, `(2,3)` and `(4,5)`. -/
def Opposite : Fin 6 → Fin 6 → Prop := fun i j =>
  (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
  (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
  (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4)

/-- Six points span a regular octahedron of edge length `s`: adjacent pairs
sit at distance `s` and opposite pairs at distance `s * √2`. -/
def IsRegularOctahedron (p : Fin 6 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ i j : Fin 6, i ≠ j →
    (Opposite i j → dist (p i) (p j) = s * Real.sqrt 2) ∧
    (¬Opposite i j → dist (p i) (p j) = s)

/-- [OWR-3385-015] Every C^∞-embedded two-sphere in `R^3` contains six
points spanning a regular octahedron. The embedding hypothesis is
Mathlib's `Manifold.IsSmoothEmbedding` for the sphere manifold, which
includes the immersion condition. -/
def conjecture : Prop :=
  ∀ f : Sphere2 → EuclideanSpace ℝ (Fin 3),
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f →
      ∃ p : Fin 6 → EuclideanSpace ℝ (Fin 3),
        (∀ i, ∃ z : Sphere2, f z = p i) ∧ IsRegularOctahedron p

private def signedAxes (e : Fin 3 → Fin 3 → ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![e 0, -e 0, e 1, -e 1, e 2, -e 2]

private lemma axis_products {e : Fin 3 → Fin 3 → ℝ} (he : OctahedralWinding.IsFrame e)
    (i j : Fin 6) : signedAxes e i ⬝ᵥ signedAxes e i = 1 ∧
      (Opposite i j → signedAxes e i ⬝ᵥ signedAxes e j = -1) ∧
      (i ≠ j → ¬Opposite i j → signedAxes e i ⬝ᵥ signedAxes e j = 0) := by
  unfold OctahedralWinding.IsFrame at he
  fin_cases i <;> fin_cases j <;> norm_num [Opposite, signedAxes, neg_dotProduct,
    dotProduct_neg, he]

private lemma regular_of_frame {e : Fin 3 → Fin 3 → ℝ} (he : OctahedralWinding.IsFrame e)
    (x : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) :
    IsRegularOctahedron (fun i => OctahedralWinding.coords.symm (x + r • signedAxes e i)) := by
  refine ⟨r * Real.sqrt 2, by positivity, fun i j hij => ?_⟩
  let u := signedAxes e i
  let v := signedAxes e j
  have hd : dist (OctahedralWinding.coords.symm (x + r • u))
      (OctahedralWinding.coords.symm (x + r • v)) = r * Real.sqrt (2 - 2 * (u ⬝ᵥ v)) := by
    rw [dist_eq_norm, ← map_sub, add_sub_add_left_eq_sub, ← smul_sub, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, EuclideanSpace.norm_eq]
    change r * Real.sqrt (∑ k, ‖(u - v) k‖ ^ 2) = _
    have hsq : ∑ k, ‖(u - v) k‖ ^ 2 = (u - v) ⬝ᵥ (u - v) := by
      simp [Real.norm_eq_abs, sq, dotProduct]
    have hu : u ⬝ᵥ u = 1 := (axis_products he i i).1
    have hv : v ⬝ᵥ v = 1 := (axis_products he j j).1
    rw [hsq, sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hv, dotProduct_comm v u,
      show 1 - u ⬝ᵥ v - (u ⬝ᵥ v - 1) = 2 - 2 * (u ⬝ᵥ v) by ring]
  rw [hd]
  constructor
  · intro h
    have h' : u ⬝ᵥ v = -1 := (axis_products he i j).2.1 h
    rw [h', show (2 : ℝ) - 2 * -1 = 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  · intro h
    have h' : u ⬝ᵥ v = 0 := (axis_products he i j).2.2 hij h
    rw [h', mul_zero, sub_zero]

/--
Resolved true: Karasev (arXiv:0905.2671, 2009), Theorem 2 and Section 5, extending Makeev's
smooth convex case, proves that for odd prime powers d every smoothly embedded S^(d-1) in R^d
contains the vertices of a regular crosspolytope; d = 3 gives the regular octahedron (Matschke,
Trans. AMS 2022, Thm 5.1). Source: R. N. Karasev, Inscribing a regular crosspolytope, arXiv
preprint (2009), arXiv:0905.2671, https://arxiv.org/abs/0905.2671. Moved from
`OpenConjectures/Geometry/InscribedRegularOctahedron`.
-/
public theorem conjecture_holds : conjecture := by
  intro f hf
  obtain ⟨φ, T, R, H, hz, hR, hl, hfar⟩ := OctahedralWinding.sphere_poles hf
  obtain ⟨x, r, e, hr, he, h⟩ :=
    OctahedralWinding.sample_zeros H hR hl (fun y hy => (hfar y hy).ge)
  refine ⟨_, ?_, regular_of_frame he x hr⟩
  intro i
  have h0 : φ (x + r • signedAxes e i) = 0 := by
    fin_cases i <;> simp [signedAxes, ← sub_eq_add_neg, (h 0).1, (h 0).2, (h 1).1, (h 1).2,
      (h 2).1, (h 2).2]
  obtain ⟨s, hs⟩ := (hz _).mp h0
  exact ⟨s, (OctahedralWinding.coords.symm_apply_eq.mpr hs.symm).symm⟩

end MathlibExt.Geometry.InscribedRegularOctahedronWanted
