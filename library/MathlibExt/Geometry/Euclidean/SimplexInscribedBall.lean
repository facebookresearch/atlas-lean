/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-! # The largest ambient ball in a full-dimensional Euclidean simplex -/

@[expose] public section

open EuclideanGeometry InnerProductSpace NormedSpace Finset Set Metric
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex ℝ P n)

private theorem signed_combo (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 1) (i : Fin (n + 1)) :
    s.signedInfDist i (univ.affineCombination ℝ s.points w) = w i * s.height i := by
  rw [s.signedInfDist_affineCombination i hw, ← dist_eq_norm_vsub V]; rfl

private theorem mem_iff_facet_nonneg (span : affineSpan ℝ (Set.range s.points) = ⊤) (p : P) :
    p ∈ s.closedInterior ↔ ∀ i, 0 ≤ s.signedInfDist i p := by
  have hp : p ∈ affineSpan ℝ (Set.range s.points) := span ▸ AffineSubspace.mem_top ℝ V p
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp
  rw [affineCombination_mem_closedInterior_iff hw]
  simp only [s.signed_combo w hw, mul_nonneg_iff_of_pos_right (s.height_pos _)]
  refine ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
  exact (single_le_sum (fun j _ => h j) (mem_univ i)).trans_eq hw

-- For a half-space with inward unit normal, the farthest excursion toward the outside
-- subtracts the radius from the signed distance; this works also at radius zero.
private theorem ball_halfSpace (v : V) (hv : v ≠ 0) (o p : P) {r : ℝ} (hr : 0 ≤ r) :
    (∀ q ∈ closedBall p r, 0 ≤ signedDist v o q) ↔ r ≤ signedDist v o p := by
  constructor
  · intro h
    let w := (-r) • normalize v
    have hw : ‖w‖ = r := by simp [w, norm_smul, norm_normalize hv, abs_of_nonneg hr]
    have z := h (w +ᵥ p) (by rw [mem_closedBall, dist_vadd_left, hw])
    rw [signedDist_vadd_right] at z
    simpa [w, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_normalize hv] using z
  · intro h q hq
    have step := signedDist_le_dist v q p
    rw [← signedDist_triangle_left v o p q] at step
    have := mem_closedBall.mp hq; linarith

private theorem facet_ball (i : Fin (n + 1)) (p : P) {r : ℝ} (hr : 0 ≤ r) :
    (∀ q ∈ closedBall p r, 0 ≤ s.signedInfDist i q) ↔ r ≤ s.signedInfDist i p := by
  let L := affineSpan ℝ (s.points '' {i}ᶜ)
  let v := s.points i -ᵥ (orthogonalProjection L (s.points i) : P)
  have pos : 0 < s.signedInfDist i (s.points i) := by
    rw [s.signedInfDist_apply_self, ← dist_eq_norm_vsub V]; exact s.height_pos i
  rw [Affine.Simplex.signedInfDist, AffineSubspace.signedInfDist_apply_self] at pos
  exact ball_halfSpace v (norm_pos_iff.mp pos) _ p hr

/-- **Facet criterion for containment of an ambient ball in a simplex.**
Let a simplex of positive dimension $n$ span its real inner-product affine space. For an
arbitrary center $p$ in that space and $r\ge0$, the closed ball of radius $r$ about $p$ is
contained in the closed simplex exactly when $r$ does not exceed any of the signed distances
from $p$ to the opposite-facet hyperplanes. The sign is positive on the side containing the
opposite vertex. In particular, one need not assume in advance that $p$ lies inside.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.6, p. 113, asks for existence of a ball in a full-dimensional Euclidean simplex.
Appendix D, p. 352, uses a ball in the coordinate simplex and an invertible affine change of
coordinates. The signed-distance equivalence for every center and radius is derived here. -/
theorem closedBall_subset_iff_le_facet_dist (span : affineSpan ℝ (Set.range s.points) = ⊤)
    (p : P) {r : ℝ} (hr : 0 ≤ r) :
    closedBall p r ⊆ s.closedInterior ↔ ∀ i, r ≤ s.signedInfDist i p := by
  constructor
  · intro h i
    exact (s.facet_ball i p hr).mp (fun q hq => (s.mem_iff_facet_nonneg span q).mp (h hq) i)
  · intro h q hq
    exact (s.mem_iff_facet_nonneg span q).mpr fun i => (s.facet_ball i p hr).mpr (h i) q hq

/-- **Barycentric test for an inscribed ball.**
Suppose an $n$-simplex of positive dimension spans its real inner-product affine space. Fix
real barycentric coefficients $w_i$ of sum one and let $p$ be the affine combination of the
vertices with these coefficients. A closed ambient ball of radius $r\ge0$ centered at $p$ fits
in the closed simplex exactly when $w_i h_i\ge r$ for every $i$, where $h_i$ is the altitude
from vertex $i$ to the opposite facet hyperplane. No sign assumption is imposed on the $w_i$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.6, p. 113, asks only for existence; Appendix D, p. 352, transfers a coordinate
simplex witness. The criterion for all barycentric centers is derived here using the library's
identity for the signed distance of an affine combination. -/
theorem closedBall_affineCombination_subset_iff (span : affineSpan ℝ (Set.range s.points) = ⊤)
    (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 1) {r : ℝ} (hr : 0 ≤ r) :
    closedBall (univ.affineCombination ℝ s.points w) r ⊆ s.closedInterior ↔
      ∀ i, r ≤ w i * s.height i := by
  rw [s.closedBall_subset_iff_le_facet_dist span _ hr]; simp only [s.signed_combo w hw]

/-- **Largest inscribed ball and its unique center.**
Let a positive-dimensional simplex span its real inner-product affine space. The ball centered
at the incenter with the inradius is closed, has positive radius and is contained in the
closed simplex. Every other contained closed ball of nonnegative radius has radius at most
the inradius, and a ball of that radius must have the same center. Numerically the inradius
is $1/(\sum_i 1/h_i)$, with $h_i$ the perpendicular height of vertex $i$ above the opposite
facet. The incenter is the affine combination with weights proportional to $1/h_i$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.6, p. 113, asks only for existence. Appendix D, p. 352, starts at the point with
all coordinates $1/(2n)$ in the origin-and-basis simplex, with radius $1/(2n)$, then uses an
invertible linear image after translation. The largest-ball and uniqueness assertions are
proved here using the library's incenter and inradius formulas, not the book's witness. -/
theorem largest_closedBall (span : affineSpan ℝ (Set.range s.points) = ⊤) :
    0 < s.inradius ∧ closedBall s.incenter s.inradius ⊆ s.closedInterior ∧
    s.inradius = (∑ i, (s.height i)⁻¹)⁻¹ ∧
    s.incenter = univ.affineCombination ℝ s.points (fun i => s.inradius / s.height i) ∧
    ∀ (p : P) (r : ℝ), 0 ≤ r → closedBall p r ⊆ s.closedInterior →
      r ≤ s.inradius ∧ (r = s.inradius → p = s.incenter) := by
  have hsum := s.sum_excenterWeightsUnnorm_empty_pos
  simp only [excenterWeightsUnnorm_empty_apply] at hsum
  have radius : s.inradius = (∑ i, (s.height i)⁻¹)⁻¹ := by
    simpa only [excenterWeightsUnnorm_empty_apply, abs_of_pos (inv_pos.mpr hsum)] using
      s.inradius_eq_abs_inv_sum
  refine ⟨s.inradius_pos, (s.closedBall_subset_iff_le_facet_dist span _ s.inradius_pos.le).mpr
    (fun i => (s.signedInfDist_incenter i).symm.le), radius, ?_, ?_⟩
  · rw [s.incenter_eq_affineCombination]; congr 1; funext i
    simp [excenterWeights, excenterWeightsUnnorm_empty_apply, radius, div_eq_mul_inv]
  intro p r hr ball
  have hp : p ∈ affineSpan ℝ (Set.range s.points) := span ▸ AffineSubspace.mem_top ℝ V p
  have atP := (s.closedBall_subset_iff_le_facet_dist span p hr).mp ball
  have weights (x : P) (hx : x ∈ affineSpan ℝ (Set.range s.points)) :
      ∑ i, s.signedInfDist i x / s.height i = 1 := by
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
    simpa only [s.signed_combo w hw, mul_div_cancel_right₀ _ (s.height_pos _).ne'] using hw
  have center := weights s.incenter s.incenter_mem_affineSpan_range
  simp only [s.signedInfDist_incenter] at center
  have bound : r ≤ s.inradius := by
    by_contra! h
    have lt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ =>
      div_lt_div_of_pos_right (h.trans_le (atP i)) (s.height_pos i))
    rw [center, weights p hp] at lt; exact lt_irrefl _ lt
  refine ⟨bound, ?_⟩
  rintro rfl
  have eq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ =>
    div_le_div_of_nonneg_right (atP i) (s.height_pos i).le)).mp (center.trans (weights p hp).symm)
  apply (s.exists_forall_signedInfDist_eq_iff_eq_incenter hp).mp
  exact ⟨s.inradius, fun i => (div_left_inj₀ (s.height_pos i).ne').mp (eq i (mem_univ _)).symm⟩

/-- **A full-dimensional Euclidean simplex contains a positive-radius ball.**
For every natural dimension $d$, take $d+1$ affinely independent vertices in $\mathbb R^d$.
Their closed simplex contains an ambient closed ball of positive radius. For $d=0$ the
ambient space has only one point; no finite largest radius is asserted in that case.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.6, p. 113, asks for a contained ball; Appendix D, p. 352, gives a coordinate
simplex witness and transfers it by a change of coordinates. The closed-ball formulation
including dimension zero is proved here. -/
theorem exists_pos_closedBall_subset {d : ℕ} (t : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ p r, 0 < r ∧ closedBall p r ⊆ t.closedInterior := by
  cases d with
  | zero =>
    refine ⟨t.points 0, 1, zero_lt_one, fun q _ => ?_⟩
    rw [Subsingleton.elim q (t.points 0)]; exact t.point_mem_closedInterior 0
  | succ k =>
    have h := t.largest_closedBall (t.affineSpan_eq_top finrank_euclideanSpace_fin)
    exact ⟨t.incenter, t.inradius, h.1, h.2.1⟩

end Affine.Simplex
