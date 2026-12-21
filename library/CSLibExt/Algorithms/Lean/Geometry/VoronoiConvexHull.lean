/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.VoronoiDiagram
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic

/-!
# Unbounded Voronoi cells and the convex hull

For at least two distinct planar sites, the closed Voronoi cell of a site is unbounded exactly
when the site lies on the boundary of the convex hull of the sites.

## Main results

* `not_isBounded_voronoiDiagram_iff_mem_frontier_convexHull`: a cell is unbounded if and only if
  its site lies on the frontier of the convex hull; for collinear sites the hull is a segment
  equal to its frontier and every cell is unbounded.

## Implementation notes

* If the site `p` is not interior to the hull, a nonzero `w` with `⟪w, p' - p⟫ ≤ 0` for every
  site `p'` exists: by Mathlib's `geometric_hahn_banach_of_nonempty_interior_point` when the hull
  has nonempty interior, and as a normal of the hull's affine span otherwise. The ray
  `p + t • w`, `t ≥ 0`, then stays in the cell.
* If `p` is interior to the hull, with a ball of radius `ε` around it, every point `q` of its cell
  satisfies `‖q - p‖ ≤ ∑ j, ‖p_j - p‖ ^ 2 / ε`: the site that maximizes `⟪q - p, ·⟫` over the hull
  lies at least `ε / 2` beyond `p` in that direction.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 11, p. 69.
-/

public section

set_option autoImplicit false

open Set Bornology
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {sites : Fin n ↪ Plane} {hn : 2 ≤ n}

/-- For `n ≥ 2` distinct planar sites, a point `q` lies in the cell of `sites i` if and only if,
for every site `sites j`, `2 * ⟪q - sites i, sites j - sites i⟫ ≤ ‖sites j - sites i‖ ^ 2`. -/
private theorem mem_voronoiDiagram_iff_inner {q : Plane} {i : Fin n} :
    q ∈ voronoiDiagram sites hn i ↔
      ∀ j, 2 * ⟪q - sites i, sites j - sites i⟫ ≤ ‖sites j - sites i‖ ^ 2 := by
  rw [mem_voronoiDiagram_iff]
  refine forall_congr' fun j => ?_
  have e := sq_dist_sub_sq_dist (q - sites i) 0 (sites j - sites i)
  rw [dist_zero_right, ← dist_eq_norm, dist_sub_right, sub_zero, norm_zero,
    zero_pow two_ne_zero, sub_zero, real_inner_comm] at e
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, ← sub_nonpos, e]
  constructor <;> intro h <;> linarith

-- The ray from a site in a direction in which no site lies ahead of it stays in the site's cell.
private theorem add_smul_mem_voronoiDiagram {i : Fin n} {w : Plane}
    (hw : ∀ j, ⟪w, sites j - sites i⟫ ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    sites i + t • w ∈ voronoiDiagram sites hn i := by
  refine mem_voronoiDiagram_iff_inner.mpr fun j => ?_
  rw [add_sub_cancel_left, real_inner_smul_left]
  nlinarith [sq_nonneg ‖sites j - sites i‖, mul_nonneg ht (neg_nonneg.mpr (hw j))]

-- So such a nonzero direction makes the cell unbounded.
private theorem not_isBounded_voronoiDiagram_of_inner_nonpos {i : Fin n} {w : Plane} (hw₀ : w ≠ 0)
    (hw : ∀ j, ⟪w, sites j - sites i⟫ ≤ 0) : ¬ IsBounded (voronoiDiagram sites hn i) := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
  have ht : 0 ≤ (|R| + ‖sites i‖ + 1) / ‖w‖ := by positivity
  have h₁ := hR _ (add_smul_mem_voronoiDiagram (hn := hn) hw ht)
  have h₂ : ‖((|R| + ‖sites i‖ + 1) / ‖w‖) • w‖ = |R| + ‖sites i‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hw'.ne']
  have h₃ := norm_sub_le (sites i + ((|R| + ‖sites i‖ + 1) / ‖w‖) • w) (sites i)
  rw [add_sub_cancel_left, h₂] at h₃
  linarith [le_abs_self R]

/-- The convex hull of the sites has nonempty interior if and only if the vector span of the
sites is the whole plane. -/
private theorem interior_convexHull_nonempty_iff_vectorSpan_eq_top :
    (interior (convexHull ℝ (range sites))).Nonempty ↔ vectorSpan ℝ (range sites) = ⊤ :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.trans
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Plane Plane)

-- A site that is not interior to the convex hull has a direction in which no site lies ahead
-- of it.
private theorem exists_inner_nonpos_of_notMem_interior {i : Fin n}
    (hi : sites i ∉ interior (convexHull ℝ (range sites))) :
    ∃ w : Plane, w ≠ 0 ∧ ∀ j, ⟪w, sites j - sites i⟫ ≤ 0 := by
  have hconv : Convex ℝ (convexHull ℝ (range sites)) := convex_convexHull ℝ _
  rcases (interior (convexHull ℝ (range sites))).eq_empty_or_nonempty with hint | hint
  · -- The hull lies in a proper affine subspace; take a normal vector of it.
    have hspan : vectorSpan ℝ (range sites) ≠ ⊤ := fun htop =>
      (interior_convexHull_nonempty_iff_vectorSpan_eq_top.mpr htop).ne_empty hint
    obtain ⟨w, hw, hw₀⟩ := Submodule.ne_bot_iff _ |>.mp
      (mt Submodule.orthogonal_eq_bot_iff.mp hspan)
    refine ⟨w, hw₀, fun j => le_of_eq ?_⟩
    exact Submodule.inner_left_of_mem_orthogonal
      (vsub_mem_vectorSpan ℝ (mem_range_self j) (mem_range_self i)) hw
  · -- Separate the site from the hull, whose interior is nonempty.
    obtain ⟨f, hf₀, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hconv hi hint
    refine ⟨(InnerProductSpace.toDual ℝ Plane).symm f, fun h₀ => hf₀ ?_, fun j => ?_⟩
    · rw [← (InnerProductSpace.toDual ℝ Plane).apply_symm_apply f, h₀, map_zero]
    · rw [inner_sub_right, InnerProductSpace.toDual_symm_apply,
        InnerProductSpace.toDual_symm_apply]
      linarith [hle (sites j) (subset_convexHull ℝ _ (mem_range_self j))]

-- The cell of a site interior to the convex hull is bounded.
private theorem isBounded_voronoiDiagram_of_mem_interior {i : Fin n}
    (hi : sites i ∈ interior (convexHull ℝ (range sites))) :
    IsBounded (voronoiDiagram sites hn i) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (sites i) hi
  refine (Metric.isBounded_closedBall (x := sites i)
    (r := (∑ j, ‖sites j - sites i‖ ^ 2) / ε)).subset fun q hq => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hε]
  by_cases hq₀ : q - sites i = 0
  · rw [hq₀, norm_zero, zero_mul]
    positivity
  have hqpos : 0 < ‖q - sites i‖ := norm_pos_iff.mpr hq₀
  -- The unit vector from the site towards `q`.
  set u : Plane := ‖q - sites i‖⁻¹ • (q - sites i) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hqpos.ne']
  have hqu : q - sites i = ‖q - sites i‖ • u := by
    rw [hu_def, smul_smul, mul_inv_cancel₀ hqpos.ne', one_smul]
  have hx : sites i + (ε / 2) • u ∈ convexHull ℝ (range sites) := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  -- A site at least `ε / 2` beyond `sites i` in the direction `u`.
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
    ((innerₛₗ ℝ u).convexOn convex_univ).exists_ge_of_mem_convexHull (subset_univ _) hx
  simp only [innerₛₗ_apply_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu] at hj
  have hc : ε / 2 ≤ ⟪u, sites j - sites i⟫ := by
    rw [inner_sub_right]
    linarith
  -- Being in the cell of `sites i`, `q` is no farther from it than from `sites j`.
  have hsq := mem_voronoiDiagram_iff_inner.mp hq j
  rw [hqu, real_inner_smul_left] at hsq
  have hsum : ‖sites j - sites i‖ ^ 2 ≤ ∑ k, ‖sites k - sites i‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖sites k - sites i‖ ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (q - sites i))]

-- The convex hull of collinear sites has empty interior.
private theorem interior_convexHull_eq_empty (hcol : Collinear ℝ (range sites)) :
    interior (convexHull ℝ (range sites)) = ∅ := by
  by_contra hne
  have h := collinear_iff_finrank_le_one.mp hcol
  rw [interior_convexHull_nonempty_iff_vectorSpan_eq_top.mp (nonempty_iff_ne_empty.mpr hne),
    finrank_top, finrank_euclideanSpace_fin] at h
  omega

-- The convex hull of collinear sites is the segment between the two extreme sites.
private theorem exists_convexHull_eq_segment (hn₀ : 0 < n) (hcol : Collinear ℝ (range sites)) :
    ∃ a b : Plane, convexHull ℝ (range sites) = segment ℝ a b := by
  have : Nonempty (Fin n) := ⟨⟨0, hn₀⟩⟩
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (mem_range_self (⟨0, hn₀⟩ : Fin n))).mp hcol
  choose r hr using fun j => hv (sites j) (mem_range_self j)
  obtain ⟨jmin, hmin⟩ := Finite.exists_min r
  obtain ⟨jmax, hmax⟩ := Finite.exists_max r
  refine ⟨sites jmin, sites jmax, subset_antisymm ?_ ?_⟩
  · refine convexHull_min ?_ (convex_segment _ _)
    rintro _ ⟨j, rfl⟩
    by_cases hr₀ : r jmax = r jmin
    · have hj : r j = r jmin := le_antisymm (hr₀ ▸ hmax j) (hmin j)
      rw [hr j, hj, ← hr jmin]
      exact left_mem_segment ℝ _ _
    · have hd : 0 < r jmax - r jmin := sub_pos.mpr (lt_of_le_of_ne (hmin jmax) (Ne.symm hr₀))
      refine ⟨(r jmax - r j) / (r jmax - r jmin), (r j - r jmin) / (r jmax - r jmin),
        div_nonneg (by linarith [hmax j]) hd.le, div_nonneg (by linarith [hmin j]) hd.le, ?_, ?_⟩
      · field_simp
        ring
      · rw [hr j, hr jmin, hr jmax, vadd_eq_add, vadd_eq_add, vadd_eq_add]
        match_scalars <;> field_simp <;> ring
  · rw [← convexHull_pair]
    exact convexHull_mono (pair_subset (mem_range_self _) (mem_range_self _))

/-- **Unbounded Voronoi cells and the convex hull.** Let $P = \{p_1, \dots, p_n\}$ be a set of
$n \ge 2$ distinct sites in the Euclidean plane $\mathbb{R}^2$, and let $\operatorname{conv}(P)$ be
its convex hull, the set of convex combinations of points of $P$. The closed Voronoi cell of the
site $p_i$ is $V(p_i) = \{q \in \mathbb{R}^2 : \|q - p_i\| \le \|q - p_j\| \text{ for every } j\}$.
Then $V(p_i)$ is unbounded if and only if $p_i$ lies on the boundary of $\operatorname{conv}(P)$ in
$\mathbb{R}^2$. When the sites lie on one line, $\operatorname{conv}(P)$ is a segment equal to its
own boundary, and every cell is unbounded.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
Spring 2020, Lecture 11, "Properties of the Voronoi diagram", the item "Convex hull" (p. 69),
which is stated there for finitely many sites in the plane, with cells defined by strict
inequalities, for a site lying on the hull; it is stated here for the closed cells and the
boundary of the hull, which also contains the sites inside an edge of the hull. -/
theorem not_isBounded_voronoiDiagram_iff_mem_frontier_convexHull :
    (∀ i, ¬ IsBounded (voronoiDiagram sites hn i) ↔
      sites i ∈ frontier (convexHull ℝ (range sites))) ∧
    (Collinear ℝ (range sites) →
      (∃ a b : Plane, convexHull ℝ (range sites) = segment ℝ a b) ∧
        frontier (convexHull ℝ (range sites)) = convexHull ℝ (range sites) ∧
          ∀ i, ¬ IsBounded (voronoiDiagram sites hn i)) := by
  have key : ∀ i, ¬ IsBounded (voronoiDiagram sites hn i) ↔
      sites i ∈ frontier (convexHull ℝ (range sites)) := by
    intro i
    rw [((finite_range sites).isClosed_convexHull ℝ).frontier_eq, mem_sdiff,
      and_iff_right (subset_convexHull ℝ _ (mem_range_self i))]
    constructor
    · exact fun hnb hint => hnb (isBounded_voronoiDiagram_of_mem_interior hint)
    · intro hi
      obtain ⟨w, hw₀, hw⟩ := exists_inner_nonpos_of_notMem_interior hi
      exact not_isBounded_voronoiDiagram_of_inner_nonpos hw₀ hw
  refine ⟨key, fun hcol => ?_⟩
  have hfr : frontier (convexHull ℝ (range sites)) = convexHull ℝ (range sites) := by
    rw [((finite_range sites).isClosed_convexHull ℝ).frontier_eq, interior_convexHull_eq_empty hcol,
      sdiff_empty]
  refine ⟨exists_convexHull_eq_segment (by omega) hcol, hfr, fun i => (key i).2 ?_⟩
  rw [hfr]
  exact subset_convexHull ℝ _ (mem_range_self i)

end Cslib.Algorithms.Lean.Geometry
