/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection

/-! # Centroid-based 3D imbalance indices of rooted trees

Kersting, Kühn and Fischer measure how far a plant, modelled as a rooted tree whose vertices are
points of $\mathbb{R}^3$ and whose edges carry positive weights, departs from straight growth. At
each vertex $v \ne \rho$ the centroid $\mathcal{C}(\mathsf{T}_v)$ of the pending subtree is
compared with the incoming edge $e_v = (p(v), v)$ by four node statistics: the centroid angle
$\mathcal{A}$, the minimal centroid angle $\alpha$, the relative centroid distance $\mu$ and the
expanded relative centroid distance $\mathcal{M}$. Averaging a statistic over the points of an
edge gives the edge imbalance, and the means of the edge imbalances weighted by edge weight or by
edge length give eight 3D imbalance indices.

## Main definitions

- `RootedTree3D`: rooted trees with vertex positions in $\mathbb{R}^3$ and edge weights, and
  `RootedTree3D.HasPositiveEdges`: every edge has positive weight and positive length.
- `RootedTree3D.descendants`, `RootedTree3D.subtreeWeight`, `RootedTree3D.subtreeLength`,
  `RootedTree3D.subtreeCentroid`: pending subtrees, their weights, lengths and centroids.
- `NodeStatistic.eval` and `RootedTree3D.nodeStatistic`: the four node statistics.
- `RootedTree3D.edgePointStatistic` and `RootedTree3D.edgeImbalance`: the statistics at the
  subdivision points of an edge and their integral along it.
- `RootedTree3D.imbalanceIndex`: the eight indices.
- `RootedTree3D.map`, `RootedTree3D.subdivide`, `RootedTree3D.pendingSubtree`,
  `RootedTree3D.replace` and `RootedTree3D.elongate`: moving and resizing a tree, subdividing an
  edge, a pending subtree as a tree of its own, replacing a pending subtree, and elongating an edge.

## Main results

- `subtreeWeight_eq_sum_children` and `subtreeCentroid_eq_sum_children`: the weight and centroid
  recursions; `subdivide_subtreeWeight_subtreeCentroid_none`: the total weight and the centroid of
  what hangs below a point of an edge; `subdivide_nodeStatistic_none`: the statistic at such a
  point is the node statistic of that point in the subdivided tree.
- `nodeStatistic_mem_Icc` and `nodeStatistic_relativeCentroidDistance_eq_sin`: the ranges of the
  statistics, and $\mu = \sin \alpha = \sin \mathcal{A}$.
- `imbalanceIndex_map` and `imbalanceIndex_subdivide`: robustness to shifting, rotating, mirroring
  and resizing, and to edge subdivision.
- `imbalanceIndex_replace_weight` and `imbalanceIndex_replace_length`: proportionality to weight
  and to length.
- `imbalanceIndex_eq_zero_of_forall_not_exists_child` and `tendsto_imbalanceIndex_elongate`:
  sensitivity to linearity.
- `imbalanceIndex_pos_iff`: sensitivity to node imbalance.
- `imbalanceIndex_eq_zero_iff`, `imbalanceIndex_weight_eq_zero_iff_length`,
  `nodeStatistic_eq_zero_iff_mem_line`, `nodeStatistic_eq_zero_iff_ahead` and
  `imbalanceIndex_eq_zero_relations`: the minimal trees.

## Implementation notes

- A tree is given by parent pointers on a vertex type `V`. The edge $e_v$ is indexed by its lower
  endpoint $v \ne \rho$, and the weight stored at the root is not used. The definitions accept any
  positions and weights; the results assume `HasPositiveEdges` and need no two vertices other than
  the endpoints of an edge to lie at distinct positions.
- The statistic at the point $s_x = v + x\,(p(v) - v)$ of $e_v$ is computed from the closed form
  of the centroid below $s_x$, with $e_v$ as reference edge for every $x \in [0, 1]$, including
  $x = 1$, where $s_x = p(v)$.
- The running time of the source's Corollary 4.11, for estimating the eight indices from at most
  $k$ evaluation points per edge, is not formalized.

## References

- [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
  graph-theoretical approaches*][kersting2023measuring]
-/

public section

open Finset InnerProductGeometry

namespace Domains.Biology.Phylogenetics.ThreeDimensionalImbalance

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **Node statistics.** The centroid angle $\mathcal{A}$, the minimal centroid
angle $\alpha$, the relative centroid distance $\mu$ and the expanded relative centroid distance
$\mathcal{M}$ of a vertex of a rooted 3D tree.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 3.1–3.4)][kersting2023measuring]. -/
inductive NodeStatistic
  /-- The centroid angle $\mathcal{A}$. -/
  | centroidAngle
  /-- The minimal centroid angle $\alpha$. -/
  | minimalCentroidAngle
  /-- The relative centroid distance $\mu$. -/
  | relativeCentroidDistance
  /-- The expanded relative centroid distance $\mathcal{M}$. -/
  | expandedRelativeCentroidDistance

/-- **Values of the node statistics.** For a reference edge from $p$ to $v$ in $\mathbb{R}^3$, a
point $s$ and a point $c$ (the centroid of what hangs below $s$), each of the four statistics is $0$
when $c = s$; otherwise, with $\angle(a, b) \in [0, \pi]$ the angle between vectors $a$ and $b$
(taken to be $\pi/2$ when $a$ or $b$ is $0$) and $g_{p,v}$ the line through $p$ and $v$ (the single
point $p$ when $p = v$),

- the centroid angle is $\mathcal{A} = \angle(c - s, v - p)$;
- the minimal centroid angle is $\alpha = \min\{\mathcal{A}, \pi - \mathcal{A}\}$;
- the relative centroid distance is $\mu = d(c, g_{p,v}) / d(c, s)$, the distance from $c$ to the
  line divided by the distance from $c$ to $s$;
- the expanded relative centroid distance is $\mathcal{M} = \mu$ when $\mathcal{A} \le \pi/2$
  and $\mathcal{M} = 2 - \mu$ otherwise.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 3.1–3.4)][kersting2023measuring], where they are
defined at the vertices $v \ne \rho$ of rooted 2D and 3D trees, with $p = p(v)$, $s = v$ and
$c = \mathcal{C}(\mathsf{T}_v)$. -/
noncomputable def NodeStatistic.eval : NodeStatistic → (p v s c : E3) → ℝ
  | centroidAngle, p, v, s, c => if c = s then 0 else angle (c - s) (v - p)
  | minimalCentroidAngle, p, v, s, c =>
      if c = s then 0 else min (angle (c - s) (v - p)) (Real.pi - angle (c - s) (v - p))
  | relativeCentroidDistance, p, v, s, c =>
      if c = s then 0 else Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s
  | expandedRelativeCentroidDistance, p, v, s, c =>
      if c = s then 0
      else if angle (c - s) (v - p) ≤ Real.pi / 2 then
        Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s
      else 2 - Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s

namespace NodeStatistic

-- Unfold the four statistics.
theorem eval_centroidAngle (p v s c : E3) :
    centroidAngle.eval p v s c = if c = s then 0 else angle (c - s) (v - p) := by
  simp only [NodeStatistic.eval]

-- Unfold the four statistics.
theorem eval_minimalCentroidAngle (p v s c : E3) :
    minimalCentroidAngle.eval p v s c =
      if c = s then 0 else min (angle (c - s) (v - p)) (Real.pi - angle (c - s) (v - p)) := by
  simp only [NodeStatistic.eval]

-- Unfold the four statistics.
theorem eval_relativeCentroidDistance (p v s c : E3) :
    relativeCentroidDistance.eval p v s c =
      if c = s then 0 else Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s := by
  simp only [NodeStatistic.eval]

-- Unfold the four statistics.
theorem eval_expandedRelativeCentroidDistance (p v s c : E3) :
    expandedRelativeCentroidDistance.eval p v s c =
      if c = s then 0
      else if angle (c - s) (v - p) ≤ Real.pi / 2 then
        Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s
      else 2 - Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s := by
  simp only [NodeStatistic.eval]

-- The distance from `c` to the line through `p` and `v` is `|c - s| sin ∠(c - s, v - p)` for every
-- point `s` of the line.
private lemma infDist_line_eq {p v s : E3} (c : E3) (hpv : p ≠ v) (hs : s ∈ line[ℝ, p, v]) :
    Metric.infDist c (line[ℝ, p, v] : Set E3) = ‖c - s‖ * Real.sin (angle (c - s) (v - p)) := by
  have : Nonempty (line[ℝ, p, v]) := ⟨⟨s, hs⟩⟩
  obtain ⟨r₀, hr₀⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hs
  have hr : s + (v - p) ∈ line[ℝ, p, v] := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨r₀ + 1, ?_⟩
    rw [← hr₀, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    module
  have hsr : s ≠ s + (v - p) := by
    intro h
    apply hpv
    have h' : s + (v - p) - s = s - s := by rw [← h]
    rw [add_sub_cancel_left, sub_self, sub_eq_zero] at h'
    exact h'.symm
  have hcol := collinear_triple_of_mem_affineSpan_pair
    (EuclideanGeometry.orthogonalProjection line[ℝ, p, v] c).2 hs hr
  rw [← EuclideanGeometry.dist_orthogonalProjection_eq_infDist,
    EuclideanGeometry.dist_orthogonalProjection_eq_sin_mul_dist_of_collinear c hs hr hcol hsr,
    EuclideanGeometry.angle, dist_eq_norm, mul_comm, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left]

-- The statistic `i` of an offset `y` of the centroid from the point, against the reference
-- direction `d` (`0` for `y = 0`); `eval` reduces to it on the reference line.
private noncomputable def statVec : NodeStatistic → E3 → E3 → ℝ
  | centroidAngle, d, y => if y = 0 then 0 else angle y d
  | minimalCentroidAngle, d, y => if y = 0 then 0 else min (angle y d) (Real.pi - angle y d)
  | relativeCentroidDistance, d, y => if y = 0 then 0 else Real.sin (angle y d)
  | expandedRelativeCentroidDistance, d, y =>
      if y = 0 then 0
      else if angle y d ≤ Real.pi / 2 then Real.sin (angle y d) else 2 - Real.sin (angle y d)

private lemma eval_eq_statVec (i : NodeStatistic) {p v s : E3} (c : E3) (hpv : p ≠ v)
    (hs : s ∈ line[ℝ, p, v]) : i.eval p v s c = statVec i (v - p) (c - s) := by
  have hdist : ∀ hcs : c ≠ s, Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s =
      Real.sin (angle (c - s) (v - p)) := fun hcs => by
    rw [infDist_line_eq c hpv hs, dist_eq_norm, mul_div_cancel_left₀ _
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hcs))]
  by_cases hcs : c = s
  · cases i <;> simp [eval, statVec, hcs]
  · have hcs' : c - s ≠ 0 := sub_ne_zero.2 hcs
    cases i <;> simp only [eval, statVec, hcs, hcs', ↓reduceIte, hdist hcs]

private lemma statVec_smul_left (i : NodeStatistic) (d y : E3) {r : ℝ} (hr : 0 < r) :
    statVec i d (r • y) = statVec i d y := by
  have h0 : r • y = 0 ↔ y = 0 := smul_eq_zero_iff_right hr.ne'
  cases i <;> simp only [statVec, h0, angle_smul_left_of_pos _ _ hr]

private lemma statVec_smul_right (i : NodeStatistic) (d y : E3) {r : ℝ} (hr : 0 < r) :
    statVec i (r • d) y = statVec i d y := by
  cases i <;> simp only [statVec, angle_smul_right_of_pos _ _ hr]

private lemma statVec_map (i : NodeStatistic) (L : E3 →ₗᵢ[ℝ] E3) (d y : E3) :
    statVec i (L d) (L y) = statVec i d y := by
  have h0 : L y = 0 ↔ y = 0 :=
    ⟨fun h => L.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  cases i <;> simp only [statVec, h0, LinearIsometry.angle_map]

private lemma statVec_nonneg (i : NodeStatistic) (d y : E3) : 0 ≤ statVec i d y := by
  have h1 := angle_nonneg y d
  have h2 := angle_le_pi y d
  have h3 := sin_angle_nonneg y d
  have h4 := Real.sin_le_one (angle y d)
  cases i <;> simp only [statVec] <;> split_ifs <;>
    first
    | exact le_rfl
    | exact h1
    | exact h3
    | exact le_min h1 (by linarith)
    | linarith

-- The bound of each statistic.
private noncomputable def bound : NodeStatistic → ℝ
  | centroidAngle => Real.pi
  | minimalCentroidAngle => Real.pi / 2
  | relativeCentroidDistance => 1
  | expandedRelativeCentroidDistance => 2

private lemma statVec_le_bound (i : NodeStatistic) (d y : E3) : statVec i d y ≤ bound i := by
  have h1 := angle_nonneg y d
  have h2 := angle_le_pi y d
  have h3 := sin_angle_nonneg y d
  have h4 := Real.sin_le_one (angle y d)
  have hpi := Real.pi_pos
  cases i <;> simp only [statVec, bound] <;> split_ifs <;> try linarith
  rcases le_total (angle y d) (Real.pi / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

-- `y` is a real multiple of `d`: the centroid lies on the reference line.
private lemma statVec_eq_zero_iff_of_line {i : NodeStatistic}
    (hi : i = minimalCentroidAngle ∨ i = relativeCentroidDistance) {d : E3} (hd : d ≠ 0)
    (y : E3) : statVec i d y = 0 ↔ ∃ r : ℝ, y = r • d := by
  have key : (y = 0 ∨ angle y d = 0 ∨ angle y d = Real.pi) ↔ ∃ r : ℝ, y = r • d := by
    constructor
    · rintro (rfl | h | h)
      · exact ⟨0, by simp⟩
      · obtain ⟨-, r, hr, hdr⟩ := angle_eq_zero_iff.1 h
        exact ⟨r⁻¹, by rw [hdr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
      · obtain ⟨-, r, hr, hdr⟩ := angle_eq_pi_iff.1 h
        exact ⟨r⁻¹, by rw [hdr, smul_smul, inv_mul_cancel₀ hr.ne, one_smul]⟩
    · rintro ⟨r, rfl⟩
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · right; right
        rw [angle_comm]
        exact angle_eq_pi_iff.2 ⟨hd, r, hr, rfl⟩
      · left; simp
      · right; left
        rw [angle_comm]
        exact angle_eq_zero_iff.2 ⟨hd, r, hr, rfl⟩
  rw [← key]
  have h1 := angle_nonneg y d
  have h2 := angle_le_pi y d
  rcases hi with rfl | rfl
  · simp only [statVec]
    split_ifs with hy
    · simp [hy]
    · simp only [hy, false_or]
      constructor
      · intro h
        rcases min_eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · rw [h, sub_zero]; exact min_eq_left Real.pi_pos.le
        · rw [h, sub_self]; exact min_eq_right Real.pi_pos.le
  · simp only [statVec]
    split_ifs with hy
    · simp [hy]
    · simp only [hy, false_or, sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi]

-- `y` is a nonnegative multiple of `d`: the centroid lies on the reference line ahead of the point.
private lemma statVec_eq_zero_iff_of_ahead {i : NodeStatistic}
    (hi : i = centroidAngle ∨ i = expandedRelativeCentroidDistance) {d : E3} (hd : d ≠ 0)
    (y : E3) : statVec i d y = 0 ↔ ∃ r : ℝ, 0 ≤ r ∧ y = r • d := by
  have key : (y = 0 ∨ angle y d = 0) ↔ ∃ r : ℝ, 0 ≤ r ∧ y = r • d := by
    constructor
    · rintro (rfl | h)
      · exact ⟨0, le_rfl, by simp⟩
      · obtain ⟨-, r, hr, hdr⟩ := angle_eq_zero_iff.1 h
        exact ⟨r⁻¹, (inv_pos.2 hr).le, by rw [hdr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
    · rintro ⟨r, hr, rfl⟩
      rcases hr.eq_or_lt with rfl | hr
      · left; simp
      · right
        rw [angle_comm]
        exact angle_eq_zero_iff.2 ⟨hd, r, hr, rfl⟩
  rw [← key]
  have h1 := angle_nonneg y d
  have h2 := angle_le_pi y d
  have h4 := Real.sin_le_one (angle y d)
  rcases hi with rfl | rfl
  · simp only [statVec]
    split_ifs with hy
    · simp [hy]
    · simp [hy]
  · simp only [statVec]
    split_ifs with hy h
    · simp [hy]
    · simp only [hy, false_or, sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi]
      constructor
      · rintro (h' | h')
        · exact h'
        · have := Real.pi_pos; linarith
      · exact Or.inl
    · simp only [hy, false_or]
      constructor
      · intro h'; linarith
      · intro h'; rw [h'] at h; have := Real.pi_pos; linarith

-- On the reference line the vanishing of a statistic does not depend on how far ahead one moves.
private lemma statVec_add_smul_eq_zero (i : NodeStatistic) {d u : E3} (hd : d ≠ 0)
    (hu : statVec i d u = 0) {t : ℝ} (ht : 0 ≤ t) : statVec i d (u + t • d) = 0 := by
  cases i with
  | minimalCentroidAngle | relativeCentroidDistance =>
      obtain ⟨r, rfl⟩ := (statVec_eq_zero_iff_of_line (by simp) hd u).1 hu
      exact (statVec_eq_zero_iff_of_line (by simp) hd _).2 ⟨r + t, by rw [add_smul]⟩
  | centroidAngle | expandedRelativeCentroidDistance =>
      obtain ⟨r, hr, rfl⟩ := (statVec_eq_zero_iff_of_ahead (by simp) hd u).1 hu
      exact (statVec_eq_zero_iff_of_ahead (by simp) hd _).2 ⟨r + t, by linarith, by rw [add_smul]⟩

-- A positive statistic stays positive for a while when one moves ahead along the line.
private lemma exists_pos_statVec_add_smul (i : NodeStatistic) {d u : E3} (hd : d ≠ 0)
    (hu : 0 < statVec i d u) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 ≤ t → t < τ → 0 < statVec i d (u + t • d) := by
  have hpos : ∀ y, statVec i d y ≠ 0 → 0 < statVec i d y := fun y hy =>
    lt_of_le_of_ne (statVec_nonneg i d y) (Ne.symm hy)
  by_cases hpar : ∃ r : ℝ, u = r • d
  · obtain ⟨r, rfl⟩ := hpar
    cases i with
    | minimalCentroidAngle | relativeCentroidDistance =>
        exact absurd ((statVec_eq_zero_iff_of_line (by simp) hd _).2 ⟨r, rfl⟩) hu.ne'
    | centroidAngle | expandedRelativeCentroidDistance =>
        have hr : r < 0 := by
          by_contra hr
          exact hu.ne' ((statVec_eq_zero_iff_of_ahead (by simp) hd _).2 ⟨r, not_lt.1 hr, rfl⟩)
        refine ⟨-r, by linarith, fun t _ htr => hpos _ fun h => ?_⟩
        obtain ⟨r', hr', hrr'⟩ := (statVec_eq_zero_iff_of_ahead (by simp) hd _).1 h
        rw [← add_smul] at hrr'
        have := smul_left_injective ℝ hd hrr'
        linarith
  · refine ⟨1, one_pos, fun t _ _ => hpos _ fun h => hpar ?_⟩
    cases i with
    | minimalCentroidAngle | relativeCentroidDistance =>
        obtain ⟨r, hr⟩ := (statVec_eq_zero_iff_of_line (by simp) hd _).1 h
        exact ⟨r - t, by rw [sub_smul, ← hr, add_sub_cancel_right]⟩
    | centroidAngle | expandedRelativeCentroidDistance =>
        obtain ⟨r, -, hr⟩ := (statVec_eq_zero_iff_of_ahead (by simp) hd _).1 h
        exact ⟨r - t, by rw [sub_smul, ← hr, add_sub_cancel_right]⟩

-- Far ahead along the line every statistic tends to `0`.
private lemma tendsto_statVec_add_smul_atTop (i : NodeStatistic) {d : E3} (hd : d ≠ 0) (u : E3) :
    Filter.Tendsto (fun t : ℝ => statVec i d (u + t • d)) Filter.atTop (nhds 0) := by
  have hy : Filter.Tendsto (fun t : ℝ => t⁻¹ • u + d) Filter.atTop (nhds d) := by
    have h1 : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
    have h2 := (h1.smul_const u).add_const d
    rwa [zero_smul, zero_add] at h2
  have hang : Filter.Tendsto (fun t : ℝ => angle (t⁻¹ • u + d) d) Filter.atTop (nhds 0) := by
    have hc : ContinuousAt (fun y : E3 × E3 => angle y.1 y.2) (d, d) := continuousAt_angle hd hd
    have h3 : Filter.Tendsto (fun t : ℝ => (t⁻¹ • u + d, d)) Filter.atTop (nhds (d, d)) :=
      hy.prodMk_nhds tendsto_const_nhds
    have h4 := hc.tendsto.comp h3
    rw [angle_self hd] at h4
    exact h4
  have hne : ∀ᶠ t : ℝ in Filter.atTop, t⁻¹ • u + d ≠ 0 := hy.eventually_ne hd
  have hle : ∀ᶠ t : ℝ in Filter.atTop, angle (t⁻¹ • u + d) d ≤ Real.pi / 2 :=
    hang.eventually (ge_mem_nhds (by linarith [Real.pi_pos]))
  have heq : ∀ᶠ t : ℝ in Filter.atTop, statVec i d (u + t • d) = statVec i d (t⁻¹ • u + d) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    rw [← statVec_smul_left i d (t⁻¹ • u + d) ht, smul_add, smul_smul, mul_inv_cancel₀ ht.ne',
      one_smul, add_comm]
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
  cases i with
  | centroidAngle =>
      refine hang.congr' ?_
      filter_upwards [hne] with t ht
      simp [statVec, ht]
  | minimalCentroidAngle =>
      have : Filter.Tendsto (fun t : ℝ => min (angle (t⁻¹ • u + d) d)
          (Real.pi - angle (t⁻¹ • u + d) d)) Filter.atTop (nhds 0) := by
        have h := hang.min ((tendsto_const_nhds (x := Real.pi)).sub hang)
        rwa [sub_zero, min_eq_left Real.pi_pos.le] at h
      refine this.congr' ?_
      filter_upwards [hne] with t ht
      simp [statVec, ht]
  | relativeCentroidDistance =>
      have : Filter.Tendsto (fun t : ℝ => Real.sin (angle (t⁻¹ • u + d) d)) Filter.atTop
          (nhds 0) := by
        have h := (Real.continuous_sin.tendsto 0).comp hang
        rwa [Real.sin_zero] at h
      refine this.congr' ?_
      filter_upwards [hne] with t ht
      simp [statVec, ht]
  | expandedRelativeCentroidDistance =>
      have : Filter.Tendsto (fun t : ℝ => Real.sin (angle (t⁻¹ • u + d) d)) Filter.atTop
          (nhds 0) := by
        have h := (Real.continuous_sin.tendsto 0).comp hang
        rwa [Real.sin_zero] at h
      refine this.congr' ?_
      filter_upwards [hne, hle] with t ht ht'
      simp [statVec, ht, ht']

-- Along a continuous path of offsets every statistic is measurable.
private lemma measurable_statVec_comp (i : NodeStatistic) (d : E3) {y : ℝ → E3}
    (hy : Continuous y) : Measurable fun x => statVec i d (y x) := by
  have hang : Measurable fun x => angle (y x) d := by
    unfold angle
    exact Real.continuous_arccos.measurable.comp
      ((hy.inner continuous_const).measurable.div (hy.norm.mul continuous_const).measurable)
  have hset : MeasurableSet {x | y x = 0} := (isClosed_eq hy continuous_const).measurableSet
  have hsin : Measurable fun x => Real.sin (angle (y x) d) :=
    Real.continuous_sin.measurable.comp hang
  cases i with
  | centroidAngle => exact Measurable.ite hset measurable_const hang
  | minimalCentroidAngle =>
      exact Measurable.ite hset measurable_const (hang.min (measurable_const.sub hang))
  | relativeCentroidDistance => exact Measurable.ite hset measurable_const hsin
  | expandedRelativeCentroidDistance =>
      exact Measurable.ite hset measurable_const
        (Measurable.ite (measurableSet_le hang measurable_const) hsin (measurable_const.sub hsin))

-- Every statistic lies between `0` and its bound at points of the reference line.
private lemma eval_mem_Icc (i : NodeStatistic) {p v s : E3} (c : E3) (hs : s ∈ line[ℝ, p, v]) :
    0 ≤ i.eval p v s c ∧ i.eval p v s c ≤ bound i := by
  have hμ : ∀ hcs : c ≠ s, 0 ≤ Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s ∧
      Metric.infDist c (line[ℝ, p, v] : Set E3) / dist c s ≤ 1 := fun hcs =>
    ⟨div_nonneg Metric.infDist_nonneg dist_nonneg,
      (div_le_one (dist_pos.2 hcs)).2 (Metric.infDist_le_dist_of_mem hs)⟩
  have h1 := angle_nonneg (c - s) (v - p)
  have h2 := angle_le_pi (c - s) (v - p)
  have hpi := Real.pi_pos
  by_cases hcs : c = s
  · cases i <;> simp only [eval, bound, hcs, ↓reduceIte] <;> exact ⟨le_rfl, by positivity⟩
  · obtain ⟨hμ0, hμ1⟩ := hμ hcs
    cases i <;> simp only [eval, bound, hcs, ↓reduceIte]
    · exact ⟨h1, h2⟩
    · refine ⟨le_min h1 (by linarith), ?_⟩
      rcases le_total (angle (c - s) (v - p)) (Real.pi / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    · exact ⟨hμ0, hμ1⟩
    · split_ifs
      · exact ⟨hμ0, by linarith⟩
      · exact ⟨by linarith, by linarith⟩

-- The relative centroid distance is the sine of the centroid angle and of the minimal one.
private lemma eval_relativeCentroidDistance_eq_sin {p v s : E3} (c : E3)
    (hs : s ∈ line[ℝ, p, v]) :
    relativeCentroidDistance.eval p v s c = Real.sin (centroidAngle.eval p v s c) ∧
      Real.sin (minimalCentroidAngle.eval p v s c) = Real.sin (centroidAngle.eval p v s c) := by
  by_cases hcs : c = s
  · simp [eval, hcs]
  refine ⟨?_, ?_⟩
  · by_cases hpv : p = v
    · subst hpv
      have hline : (line[ℝ, p, p] : Set E3) = {p} := by
        rw [Set.pair_eq_singleton, AffineSubspace.affineSpan_singleton]
        rfl
      have hsp : s = p := by
        have := hs
        rw [← SetLike.mem_coe, hline] at this
        exact this
      subst hsp
      simp only [eval, hcs, ↓reduceIte, hline, Metric.infDist_singleton, sub_self,
        angle_zero_right, Real.sin_pi_div_two]
      exact div_self (dist_pos.2 hcs).ne'
    · rw [eval_eq_statVec _ _ hpv hs, eval_eq_statVec _ _ hpv hs]
      simp [statVec, sub_eq_zero, hcs]
  · simp only [eval, hcs, ↓reduceIte]
    rcases min_choice (angle (c - s) (v - p)) (Real.pi - angle (c - s) (v - p)) with h | h <;>
      rw [h]
    rw [Real.sin_pi_sub]

end NodeStatistic

/-- **Rooted 3D tree.** A rooted tree on the vertex type `V`, given by its root $\rho$ and the
parent $p(v)$ of each vertex $v \ne \rho$ (the root is its own parent, and following parents
from any vertex reaches the root), together with a position of each vertex in $\mathbb{R}^3$
and a real number $w(e_v)$, the weight of the edge $e_v = (p(v), v)$, for each vertex
$v \ne \rho$ (a number is stored at the root as well).

Source: introduced here, for the rooted 3D trees of [S. J. Kersting, A. L. Kühn and M. Fischer,
*Measuring 3D tree imbalance of plant models using graph-theoretical approaches*
(§2.2)][kersting2023measuring], which are defined there with vertices at pairwise distinct points of
$\mathbb{R}^2$ or $\mathbb{R}^3$ and positive edge weights. -/
structure RootedTree3D (V : Type*) where
  /-- The root $\rho$. -/
  root : V
  /-- The parent $p(v)$ of each vertex; the root is its own parent. -/
  parent : V → V
  parent_root : parent root = root
  exists_iterate_parent_eq_root : ∀ v, ∃ n, parent^[n] v = root
  /-- The position of each vertex in $\mathbb{R}^3$. -/
  pos : V → EuclideanSpace ℝ (Fin 3)
  /-- The weight $w(e_v)$ of the edge into each vertex $v \ne \rho$. -/
  weight : V → ℝ

namespace RootedTree3D

variable {V : Type*} (T : RootedTree3D V)

section Combinatorics

-- Following parents from the root stays at the root.
private lemma iterate_parent_root (n : ℕ) : T.parent^[n] T.root = T.root :=
  Function.iterate_fixed T.parent_root n

-- A vertex that returns to itself after following parents at least once is the root.
private lemma eq_root_of_iterate_succ {v : V} {n : ℕ} (h : T.parent^[n + 1] v = v) :
    v = T.root := by
  obtain ⟨m, hm⟩ := T.exists_iterate_parent_eq_root v
  have hk : ∀ k, T.parent^[k * (n + 1)] v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]
  have hle : m ≤ m * (n + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos n)
  calc v = T.parent^[m * (n + 1)] v := (hk m).symm
    _ = T.parent^[m * (n + 1) - m] (T.parent^[m] v) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    _ = T.root := by rw [hm, iterate_parent_root]

private lemma parent_ne_self {v : V} (hv : v ≠ T.root) : T.parent v ≠ v :=
  fun h => hv (T.eq_root_of_iterate_succ (n := 0) h)

-- One step of the ancestor relation: `a` is reached from `b` by following parents exactly when
-- `a = b` or `a` is reached from the parent of `b`.
private lemma exists_iterate_iff_step (a b : V) :
    (∃ n, T.parent^[n] b = a) ↔ a = b ∨ ∃ n, T.parent^[n] (T.parent b) = a := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn.symm
    | succ n => exact Or.inr ⟨n, by rwa [← Function.iterate_succ_apply]⟩
  · rintro (rfl | ⟨n, hn⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

-- A relation that satisfies the one-step recursion of the ancestor relation is that relation.
private lemma exists_iterate_iff_of_step (Q : V → V → Prop)
    (hroot : ∀ a, Q a T.root ↔ a = T.root)
    (hstep : ∀ a b, b ≠ T.root → (Q a b ↔ a = b ∨ Q a (T.parent b))) (a b : V) :
    Q a b ↔ ∃ n, T.parent^[n] b = a := by
  obtain ⟨n, hn⟩ := T.exists_iterate_parent_eq_root b
  induction n generalizing b with
  | zero =>
      subst hn
      rw [hroot]
      exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨m, hm⟩ => by rw [iterate_parent_root] at hm; exact hm.symm⟩
  | succ n ih =>
      by_cases hb : b = T.root
      · subst hb
        rw [hroot]
        exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨m, hm⟩ => by
          rw [iterate_parent_root] at hm; exact hm.symm⟩
      · rw [hstep a b hb, T.exists_iterate_iff_step, ih (T.parent b)
          (by rwa [← Function.iterate_succ_apply])]

end Combinatorics

/-- **Positive edges.** Every edge $e_v = (p(v), v)$, $v \ne \rho$, of a rooted 3D tree has weight
$w(e_v) > 0$, and its endpoints $p(v)$ and $v$ lie at distinct positions.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2)][kersting2023measuring], where every rooted 3D tree has
positive edge weights and vertices at pairwise distinct points. -/
def HasPositiveEdges : Prop :=
  ∀ v, v ≠ T.root → 0 < T.weight v ∧ T.pos (T.parent v) ≠ T.pos v

-- Unfolds `HasPositiveEdges`.
theorem hasPositiveEdges_iff : T.HasPositiveEdges ↔
    ∀ v, v ≠ T.root → 0 < T.weight v ∧ T.pos (T.parent v) ≠ T.pos v := by
  rw [HasPositiveEdges]

section Subtrees

variable [Fintype V]

/-- **Pending subtree.** The vertex set of the pending subtree $\mathsf{T}_v$ of a rooted 3D tree
$\mathsf{T}$ at a vertex $v$: the vertex $v$ and all its descendants, the vertices $u$ from which
following parents reaches $v$. The edges of $\mathsf{T}_v$ are the edges $e_u = (p(u), u)$ into the
vertices $u \ne v$ of $\mathsf{T}_v$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2)][kersting2023measuring]. -/
noncomputable def descendants (v : V) : Finset V := by
  classical exact univ.filter fun u => ∃ n, T.parent^[n] u = v

-- Unfolds `descendants`.
theorem mem_descendants {u v : V} : u ∈ T.descendants v ↔ ∃ n, T.parent^[n] u = v := by
  classical simp [descendants]

-- Every vertex lies in its own pending subtree.
theorem self_mem_descendants (v : V) : v ∈ T.descendants v :=
  T.mem_descendants.2 ⟨0, rfl⟩

variable [DecidableEq V]

/-- **Weight of a pending subtree.** The weight $w(\mathsf{T}_v) = \sum_{e} w(e)$ of the pending
subtree $\mathsf{T}_v$ of a rooted 3D tree, the sum of the weights of its edges; the weight of the
tree is $w(\mathsf{T}) = w(\mathsf{T}_\rho)$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2)][kersting2023measuring]. -/
noncomputable def subtreeWeight (v : V) : ℝ :=
  ∑ u ∈ (T.descendants v).erase v, T.weight u

-- Unfolds `subtreeWeight`.
theorem subtreeWeight_def (v : V) :
    T.subtreeWeight v = ∑ u ∈ (T.descendants v).erase v, T.weight u := by
  rw [subtreeWeight]

/-- **Edge length.** The length $\ell(e_v) = d(p(v), v)$ of the edge $e_v = (p(v), v)$ of a
rooted 3D tree, the Euclidean distance between the positions of $p(v)$ and $v$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2)][kersting2023measuring]. -/
noncomputable def edgeLength (v : V) : ℝ :=
  dist (T.pos (T.parent v)) (T.pos v)

omit [Fintype V] [DecidableEq V] in
-- Unfolds `edgeLength`.
theorem edgeLength_def (v : V) : T.edgeLength v = dist (T.pos (T.parent v)) (T.pos v) := by
  rw [edgeLength]

/-- **Length of a pending subtree.** The length $\ell(\mathsf{T}_v) = \sum_e \ell(e)$ of the
pending subtree $\mathsf{T}_v$ of a rooted 3D tree, the sum of the Euclidean lengths of its edges;
the length of the tree is $\ell(\mathsf{T}) = \ell(\mathsf{T}_\rho)$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2)][kersting2023measuring]. -/
noncomputable def subtreeLength (v : V) : ℝ :=
  ∑ u ∈ (T.descendants v).erase v, T.edgeLength u

-- Unfolds `subtreeLength`.
theorem subtreeLength_def (v : V) :
    T.subtreeLength v = ∑ u ∈ (T.descendants v).erase v, T.edgeLength u := by
  rw [subtreeLength]

/-- **Centroid of a pending subtree.** The centroid $\mathcal{C}(\mathsf{T}_v)$ of the pending
subtree $\mathsf{T}_v$ of a rooted 3D tree: the mean of the midpoints $\frac12 (p(u) + u)$ of its
edges $e_u$, weighted by the edge weights $w(e_u)$, that is
$\frac{1}{w(\mathsf{T}_v)} \sum_{e_u} w(e_u) \cdot \frac12 (p(u) + u)$, when the weight
$w(\mathsf{T}_v)$ of the subtree is nonzero, and the position of $v$ itself when that weight is $0$;
the centroid of the tree is $\mathcal{C}(\mathsf{T}) = \mathcal{C}(\mathsf{T}_\rho)$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2, Proposition 4.8)][kersting2023measuring]. -/
noncomputable def subtreeCentroid (v : V) : EuclideanSpace ℝ (Fin 3) :=
  if T.subtreeWeight v = 0 then T.pos v
  else ((T.descendants v).erase v).centerMass T.weight
    fun u => midpoint ℝ (T.pos (T.parent u)) (T.pos u)

-- Unfolds `subtreeCentroid` when the subtree has nonzero weight.
theorem subtreeCentroid_of_ne_zero {v : V} (h : T.subtreeWeight v ≠ 0) :
    T.subtreeCentroid v = (T.subtreeWeight v)⁻¹ •
      ∑ u ∈ (T.descendants v).erase v, T.weight u • midpoint ℝ (T.pos (T.parent u)) (T.pos u) := by
  simp only [subtreeCentroid, h, ↓reduceIte, Finset.centerMass]
  rfl

-- Unfolds `subtreeCentroid` when the subtree has weight zero.
theorem subtreeCentroid_of_eq_zero {v : V} (h : T.subtreeWeight v = 0) :
    T.subtreeCentroid v = T.pos v := by
  simp only [subtreeCentroid, h, ↓reduceIte]

-- The root is never strictly below a vertex.
theorem root_notMem_erase_descendants (v : V) : T.root ∉ (T.descendants v).erase v := by
  intro h
  obtain ⟨hne, h⟩ := Finset.mem_erase.1 h
  obtain ⟨n, hn⟩ := T.mem_descendants.1 h
  rw [iterate_parent_root] at hn
  exact hne hn

-- A vertex strictly below `v` lies below exactly one child of `v`.
private lemma existsUnique_child {u v : V} (hu : u ∈ (T.descendants v).erase v) :
    ∃! c, (c ≠ T.root ∧ T.parent c = v) ∧ u ∈ T.descendants c := by
  classical
  obtain ⟨huv, hu⟩ := Finset.mem_erase.1 hu
  have hex : ∃ n, T.parent^[n] u = v := T.mem_descendants.1 hu
  let n := Nat.find hex
  have hn : T.parent^[n] u = v := Nat.find_spec hex
  have hn0 : n ≠ 0 := fun h => huv (by rw [← hn, h]; rfl)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hcv : T.parent^[m] u ≠ v := fun h => by
    have := Nat.find_min' hex h
    omega
  have hpc : T.parent (T.parent^[m] u) = v := by
    rw [← Function.iterate_succ_apply' T.parent m u, ← hm]; exact hn
  refine ⟨T.parent^[m] u, ⟨⟨fun h => hcv ?_, hpc⟩, T.mem_descendants.2 ⟨m, rfl⟩⟩, ?_⟩
  · rw [← hpc, h, T.parent_root]
  · rintro c ⟨⟨hcr, hcp⟩, hc⟩
    obtain ⟨a, ha⟩ := T.mem_descendants.1 hc
    -- `c = parent^[a] u` and `parent c = v`, so `a + 1 ≥ n`; minimality and acyclicity give `a = m`
    have h1 : T.parent^[a + 1] u = v := by rw [Function.iterate_succ_apply', ha, hcp]
    have hle : n ≤ a + 1 := Nat.find_min' hex h1
    rcases Nat.lt_or_ge m a with hlt | hge
    · -- `v` would return to itself
      have hv : T.parent^[a - m] v = v :=
        calc T.parent^[a - m] v = T.parent^[a - m] (T.parent^[n] u) := by rw [hn]
          _ = T.parent^[a + 1] u := by
              rw [← Function.iterate_add_apply]; congr 1; omega
          _ = v := h1
      have : v = T.root := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show a - m ≠ 0 by omega)
        exact T.eq_root_of_iterate_succ (hk ▸ hv)
      subst this
      have : c = T.root :=
        calc c = T.parent^[a - m - 1] (T.parent^[n] u) := by
              rw [← ha, ← Function.iterate_add_apply]; congr 1; omega
          _ = T.root := by rw [hn, iterate_parent_root]
      exact absurd this hcr
    · rw [← ha, show a = m by omega]

private lemma mem_erase_descendants_of_child {u v c : V} (hc : c ≠ T.root ∧ T.parent c = v)
    (hu : u ∈ T.descendants c) : u ∈ (T.descendants v).erase v := by
  obtain ⟨a, ha⟩ := T.mem_descendants.1 hu
  refine Finset.mem_erase.2 ⟨fun huv => ?_, T.mem_descendants.2 ⟨a + 1, by
    rw [Function.iterate_succ_apply', ha, hc.2]⟩⟩
  subst huv
  have : T.parent^[a + 1] u = u := by rw [Function.iterate_succ_apply', ha, hc.2]
  have hroot := T.eq_root_of_iterate_succ this
  subst hroot
  exact hc.1 (by rw [← ha, iterate_parent_root])

-- The vertices strictly below `v` are the disjoint union of the pending subtrees of its children.
private lemma erase_descendants_eq_biUnion (v : V) :
    (T.descendants v).erase v =
      (univ.filter fun c => c ≠ T.root ∧ T.parent c = v).biUnion T.descendants := by
  ext u
  rw [Finset.mem_biUnion]
  constructor
  · intro hu
    obtain ⟨c, ⟨hc, hcu⟩, -⟩ := T.existsUnique_child hu
    exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, hcu⟩
  · rintro ⟨c, hc, hu⟩
    exact T.mem_erase_descendants_of_child (Finset.mem_filter.1 hc).2 hu

private lemma pairwiseDisjoint_descendants_children (v : V) :
    ((univ.filter fun c => c ≠ T.root ∧ T.parent c = v) : Set V).PairwiseDisjoint
      T.descendants := by
  intro c hc c' hc' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu hu'
  have hc1 := (Finset.mem_filter.1 hc).2
  have hc2 := (Finset.mem_filter.1 hc').2
  obtain ⟨d, -, hd⟩ := T.existsUnique_child (T.mem_erase_descendants_of_child hc1 hu)
  exact hne ((hd c ⟨hc1, hu⟩).trans (hd c' ⟨hc2, hu'⟩).symm)

-- Sums over the edges of a pending subtree split over the children.
private lemma sum_erase_descendants {M : Type*} [AddCommMonoid M] (v : V)
    (f : V → M) :
    ∑ u ∈ (T.descendants v).erase v, f u =
      ∑ c ∈ univ.filter (fun c => c ≠ T.root ∧ T.parent c = v),
        (f c + ∑ u ∈ (T.descendants c).erase c, f u) := by
  rw [T.erase_descendants_eq_biUnion,
    Finset.sum_biUnion (T.pairwiseDisjoint_descendants_children v)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.add_sum_erase _ _ (T.self_mem_descendants c)]

-- Under positive weights, the weighted sum of the midpoints of the edges of a pending subtree is
-- its weight times its centroid.
private lemma subtreeWeight_smul_subtreeCentroid (hw : ∀ u, u ≠ T.root → 0 < T.weight u) (v : V) :
    T.subtreeWeight v • T.subtreeCentroid v =
      ∑ u ∈ (T.descendants v).erase v, T.weight u • midpoint ℝ (T.pos (T.parent u)) (T.pos u) := by
  by_cases h : T.subtreeWeight v = 0
  · rw [h, zero_smul]
    have hpos : ∀ u ∈ (T.descendants v).erase v, 0 ≤ T.weight u := fun u hu =>
      (hw u fun hr => T.root_notMem_erase_descendants v (hr ▸ hu)).le
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hpos).1 h
    refine (Finset.sum_eq_zero fun u hu => ?_).symm
    rw [hzero u hu, zero_smul]
  · rw [T.subtreeCentroid_of_ne_zero h, smul_smul, mul_inv_cancel₀ h, one_smul]

-- Positive weights make the weight of a pending subtree nonnegative, and positive as soon as the
-- subtree has an edge.
private lemma subtreeWeight_nonneg (hw : ∀ u, u ≠ T.root → 0 < T.weight u) (v : V) :
    0 ≤ T.subtreeWeight v :=
  Finset.sum_nonneg fun u hu =>
    (hw u fun hr => T.root_notMem_erase_descendants v (hr ▸ hu)).le

private lemma subtreeWeight_pos (hw : ∀ u, u ≠ T.root → 0 < T.weight u) {u v : V}
    (hu : u ∈ (T.descendants v).erase v) : 0 < T.subtreeWeight v :=
  Finset.sum_pos' (fun a ha => (hw a fun hr => T.root_notMem_erase_descendants v (hr ▸ ha)).le)
    ⟨u, hu, hw u fun hr => T.root_notMem_erase_descendants v (hr ▸ hu)⟩

/-- **Weight recursion.** For every vertex $v$ of a rooted 3D tree,
$w(\mathsf{T}_v) = \sum_c \big(w(e_c) + w(\mathsf{T}_c)\big)$, the sum over the children $c$ of
$v$ (the vertices $c \ne \rho$ with $p(c) = v$); for $v = \rho$ this is
$w(\mathsf{T}) = \sum_j \big(w(e_j) + w(\mathsf{T}_j)\big)$ over the children $v_j$ of the root.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Proposition 4.8)][kersting2023measuring]. -/
theorem subtreeWeight_eq_sum_children (v : V) :
    T.subtreeWeight v = ∑ c ∈ univ.filter (fun c => c ≠ T.root ∧ T.parent c = v),
      (T.weight c + T.subtreeWeight c) := by
  rw [subtreeWeight, T.sum_erase_descendants]
  rfl

/-- **Centroid recursion.** For a rooted 3D tree whose edges all have positive weight and a vertex
$v$ with at least one child,
$\mathcal{C}(\mathsf{T}_v) = \frac{1}{w(\mathsf{T}_v)} \sum_c \big(w(e_c) \cdot \frac12 (v + c)
+ w(\mathsf{T}_c) \cdot \mathcal{C}(\mathsf{T}_c)\big)$, the sum over the children $c$ of $v$
(the vertices $c \ne \rho$ with $p(c) = v$); for $v = \rho$ this is the recursion for the
centroid $\mathcal{C}(\mathsf{T})$ over the children of the root.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Proposition 4.8)][kersting2023measuring], stated there for
trees with more than one vertex. -/
theorem subtreeCentroid_eq_sum_children (hw : ∀ u, u ≠ T.root → 0 < T.weight u) {v : V}
    (hv : ∃ c, c ≠ T.root ∧ T.parent c = v) :
    T.subtreeCentroid v = (T.subtreeWeight v)⁻¹ •
      ∑ c ∈ univ.filter (fun c => c ≠ T.root ∧ T.parent c = v),
        (T.weight c • midpoint ℝ (T.pos v) (T.pos c) +
          T.subtreeWeight c • T.subtreeCentroid c) := by
  obtain ⟨c, hc⟩ := hv
  have hpos : 0 < T.subtreeWeight v :=
    T.subtreeWeight_pos hw (T.mem_erase_descendants_of_child hc (T.self_mem_descendants c))
  rw [T.subtreeCentroid_of_ne_zero hpos.ne', T.sum_erase_descendants]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [(Finset.mem_filter.1 hd).2.2, T.subtreeWeight_smul_subtreeCentroid hw]

end Subtrees

section Indices

variable [Fintype V] [DecidableEq V]

/-- **Node statistics of a rooted 3D tree.** The value $i(v)$ of a statistic
$i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$ at a vertex $v \ne \rho$
of a rooted 3D tree $\mathsf{T}$, taken with respect to the incoming edge $e_v = (p(v), v)$: it is
$0$ when $\mathcal{C}(\mathsf{T}_v) = v$; otherwise the centroid angle is
$\mathcal{A}(v) = \angle(\mathcal{C}(\mathsf{T}_v) - v, v - p(v))$, the minimal centroid angle
$\alpha(v) = \min\{\mathcal{A}(v), \pi - \mathcal{A}(v)\}$, the relative centroid distance
$\mu(v) = d(\mathcal{C}(\mathsf{T}_v), g_{v,p(v)}) / d(\mathcal{C}(\mathsf{T}_v), v)$ with
$g_{v,p(v)}$ the line through $v$ and $p(v)$ (the single point $v$ when $p(v)$ and $v$ lie at the
same position), and the expanded relative centroid distance
$\mathcal{M}(v)$ equals $\mu(v)$ when $\mathcal{A}(v) \le \pi/2$ and $2 - \mu(v)$ otherwise. The
angle between vectors is taken to be $\pi/2$ when one of them is $0$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 3.1–3.4)][kersting2023measuring]. -/
noncomputable def nodeStatistic (i : NodeStatistic) (v : V) : ℝ :=
  i.eval (T.pos (T.parent v)) (T.pos v) (T.pos v) (T.subtreeCentroid v)

-- Unfolds `nodeStatistic`.
theorem nodeStatistic_def (i : NodeStatistic) (v : V) :
    T.nodeStatistic i v =
      i.eval (T.pos (T.parent v)) (T.pos v) (T.pos v) (T.subtreeCentroid v) := by
  rw [nodeStatistic]

/-- **Edge subdivision point.** The point $s_x = v + x\,(p(v) - v)$, for $x \in \mathbb{R}$, on the
line of the edge $e_v = (p(v), v)$ of a rooted 3D tree.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2, Definition 4.1)][kersting2023measuring]. -/
noncomputable def subdivisionPoint (v : V) (x : ℝ) : E3 :=
  AffineMap.lineMap (T.pos v) (T.pos (T.parent v)) x

omit [Fintype V] [DecidableEq V] in
-- Unfolds `subdivisionPoint`.
theorem subdivisionPoint_def (v : V) (x : ℝ) :
    T.subdivisionPoint v x = T.pos v + x • (T.pos (T.parent v) - T.pos v) := by
  rw [subdivisionPoint, AffineMap.lineMap_apply_module', add_comm]

/-- **Centroid below an edge subdivision point.** For a vertex $v \ne \rho$ of a rooted 3D tree and
$x \in \mathbb{R}$, the point $\mathcal{C}_x = \frac{w(\mathsf{T}_v)\,\mathcal{C}(\mathsf{T}_v)
+ x\,w(e_v)\,\frac12 (s_x + v)}{w(\mathsf{T}_v) + x\,w(e_v)}$ when the denominator is nonzero
and $\mathcal{C}_x = s_x$ when it is $0$, where $s_x = v + x\,(p(v) - v)$: the mean of the midpoint
$\frac12 (s_x + v)$ of the segment from $s_x$ to $v$, with weight $x\,w(e_v)$, and of
$\mathcal{C}(\mathsf{T}_v)$, with weight $w(\mathsf{T}_v)$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Corollary 4.9)][kersting2023measuring]. -/
noncomputable def subdivisionCentroid (v : V) (x : ℝ) : E3 :=
  if T.subtreeWeight v + x * T.weight v = 0 then T.subdivisionPoint v x
  else (T.subtreeWeight v + x * T.weight v)⁻¹ •
    (T.subtreeWeight v • T.subtreeCentroid v +
      (x * T.weight v) • midpoint ℝ (T.subdivisionPoint v x) (T.pos v))

-- Unfolds `subdivisionCentroid`.
theorem subdivisionCentroid_def (v : V) (x : ℝ) : T.subdivisionCentroid v x =
    if T.subtreeWeight v + x * T.weight v = 0 then T.subdivisionPoint v x
    else (T.subtreeWeight v + x * T.weight v)⁻¹ •
      (T.subtreeWeight v • T.subtreeCentroid v +
        (x * T.weight v) • midpoint ℝ (T.subdivisionPoint v x) (T.pos v)) := by
  rw [subdivisionCentroid]

/-- **Imbalance statistic at an edge subdivision point.** For a vertex $v \ne \rho$ of a rooted 3D
tree, a statistic $i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$ and $x \in \mathbb{R}$, the
value $i_{\mathsf{T},e_v}(s_x)$ of $i$ at the point $s_x = v + x\,(p(v) - v)$ with respect to the
edge $e_v = (p(v), v)$ and the centroid $\mathcal{C}_x$ below $s_x$: it is $0$ when
$\mathcal{C}_x = s_x$; otherwise $\mathcal{A} = \angle(\mathcal{C}_x - s_x, v - p(v))$,
$\alpha = \min\{\mathcal{A}, \pi - \mathcal{A}\}$,
$\mu = d(\mathcal{C}_x, g_{v,p(v)}) / d(\mathcal{C}_x, s_x)$ and $\mathcal{M}$ is $\mu$ when
$\mathcal{A} \le \pi/2$ and $2 - \mu$ otherwise, where $g_{v,p(v)}$ is the line through $v$ and
$p(v)$, $\mathcal{C}_x = \frac{w(\mathsf{T}_v)\,\mathcal{C}(\mathsf{T}_v) + x\,w(e_v)\,\frac12
(s_x + v)}{w(\mathsf{T}_v) + x\,w(e_v)}$ when the denominator is nonzero and $\mathcal{C}_x = s_x$
when it is $0$, and the angle between vectors is taken to be $\pi/2$ when one of them is $0$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 4.1)][kersting2023measuring]. -/
noncomputable def edgePointStatistic (i : NodeStatistic) (v : V) (x : ℝ) : ℝ :=
  i.eval (T.pos (T.parent v)) (T.pos v) (T.subdivisionPoint v x) (T.subdivisionCentroid v x)

-- Unfolds `edgePointStatistic`.
theorem edgePointStatistic_def (i : NodeStatistic) (v : V) (x : ℝ) :
    T.edgePointStatistic i v x =
      i.eval (T.pos (T.parent v)) (T.pos v) (T.subdivisionPoint v x)
        (T.subdivisionCentroid v x) := by
  rw [edgePointStatistic]

/-- **Edge imbalance.** For a vertex $v \ne \rho$ of a rooted 3D tree and a statistic
$i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$, the edge imbalance
$i_{\mathsf{T}}(e_v) = \int_0^1 i_{\mathsf{T},e_v}\big(v + x\,(p(v) - v)\big)\,dx$ of the edge
$e_v = (p(v), v)$: the integral over $x \in [0, 1]$ of the value of $i$ at the subdivision point
$s_x = v + x\,(p(v) - v)$ with respect to $e_v$, computed from the centroid
$\mathcal{C}_x = \frac{w(\mathsf{T}_v)\,\mathcal{C}(\mathsf{T}_v) + x\,w(e_v)\,\frac12
(s_x + v)}{w(\mathsf{T}_v) + x\,w(e_v)}$ below $s_x$ ($\mathcal{C}_x = s_x$ when the denominator is
$0$), as for the node statistics.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 4.1)][kersting2023measuring]. -/
noncomputable def edgeImbalance (i : NodeStatistic) (v : V) : ℝ :=
  ∫ x in (0 : ℝ)..1, T.edgePointStatistic i v x

-- Unfolds `edgeImbalance`.
theorem edgeImbalance_def (i : NodeStatistic) (v : V) :
    T.edgeImbalance i v = ∫ x in (0 : ℝ)..1, T.edgePointStatistic i v x := by
  rw [edgeImbalance]

end Indices

end RootedTree3D

/-- **Weightings of the 3D imbalance indices.** The weighting of the edges of a rooted 3D tree by
their weights $w(e)$ or by their lengths $\ell(e)$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 4.2–4.5)][kersting2023measuring]. -/
inductive Weighting
  /-- Weighting by the edge weights $w(e)$. -/
  | weight
  /-- Weighting by the edge lengths $\ell(e)$. -/
  | length

namespace RootedTree3D

variable {V : Type*} (T : RootedTree3D V)

/-- **Edge weighting.** The weight $\varpi(e_v)$ of the edge $e_v$ of a rooted 3D tree in the
3D imbalance indices: its weight $w(e_v)$ for the weighting by weight, and its length
$\ell(e_v)$ for the weighting by length.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 4.2–4.5)][kersting2023measuring]. -/
noncomputable def edgeWeighting : Weighting → V → ℝ
  | .weight, v => T.weight v
  | .length, v => T.edgeLength v

-- Unfolds `edgeWeighting`.
@[simp] theorem edgeWeighting_weight (v : V) : T.edgeWeighting .weight v = T.weight v := by
  simp only [edgeWeighting]

-- Unfolds `edgeWeighting`.
@[simp] theorem edgeWeighting_length (v : V) : T.edgeWeighting .length v = T.edgeLength v := by
  simp only [edgeWeighting]

variable [Fintype V] [DecidableEq V]

/-- **3D imbalance indices.** For a rooted 3D tree $\mathsf{T}$, a statistic
$i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$ and a weighting $\varpi$ (the edge weights $w$
or the edge lengths $\ell$), the index
$\widetilde{I}^{\varpi}(\mathsf{T}) = \frac{\sum_{v \ne \rho} \varpi(e_v)\,i_{\mathsf{T}}(e_v)}
{\sum_{v \ne \rho} \varpi(e_v)}$, the $\varpi$-weighted mean of the edge imbalances over the
edges $e_v = (p(v), v)$, read as $0$ when the denominator is $0$ (in particular for a tree with a
single vertex). The two weightings and four statistics give the eight indices
$\widetilde{\mathcal{A}}^{w}, \widetilde{\mathcal{A}}^{\ell}, \widetilde{\alpha}^{w},
\widetilde{\alpha}^{\ell}, \widetilde{\mu}^{w}, \widetilde{\mu}^{\ell},
\widetilde{\mathcal{M}}^{w}, \widetilde{\mathcal{M}}^{\ell}$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 4.2–4.5)][kersting2023measuring]. -/
noncomputable def imbalanceIndex (ϖ : Weighting) (i : NodeStatistic) : ℝ :=
  (∑ v ∈ univ.erase T.root, T.edgeWeighting ϖ v * T.edgeImbalance i v) /
    ∑ v ∈ univ.erase T.root, T.edgeWeighting ϖ v

-- Unfolds `imbalanceIndex`.
theorem imbalanceIndex_def (ϖ : Weighting) (i : NodeStatistic) : T.imbalanceIndex ϖ i =
    (∑ v ∈ univ.erase T.root, T.edgeWeighting ϖ v * T.edgeImbalance i v) /
      ∑ v ∈ univ.erase T.root, T.edgeWeighting ϖ v := by
  rw [imbalanceIndex]

section EdgeAnalysis

open NodeStatistic

omit [Fintype V] [DecidableEq V] in
private lemma subdivisionPoint_mem_line (v : V) (x : ℝ) :
    T.subdivisionPoint v x ∈ line[ℝ, T.pos (T.parent v), T.pos v] := by
  rw [subdivisionPoint]
  exact mem_affineSpan_pair_iff_exists_lineMap_rev_eq.2 ⟨x, rfl⟩

-- The offset of the centroid below `s_x` from `s_x`, times `w(T_v) + x w(e_v)`.
private lemma smul_subdivisionCentroid_sub (v : V) {x : ℝ}
    (hx : T.subtreeWeight v + x * T.weight v ≠ 0) :
    (T.subtreeWeight v + x * T.weight v) • (T.subdivisionCentroid v x - T.subdivisionPoint v x) =
      T.subtreeWeight v • (T.subtreeCentroid v - T.pos v) +
        (T.subtreeWeight v * x + T.weight v * x ^ 2 / 2) • (T.pos v - T.pos (T.parent v)) := by
  simp only [subdivisionCentroid, hx, ↓reduceIte]
  rw [smul_sub, smul_inv_smul₀ hx, subdivisionPoint, AffineMap.lineMap_apply_module',
    midpoint_eq_smul_add, invOf_eq_inv]
  module

-- For `x > 0` and positive edges, the statistic at `s_x` is that of a polynomial offset.
private lemma edgePointStatistic_eq_statVec (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (i : NodeStatistic) {x : ℝ} (hx : 0 < x) :
    T.edgePointStatistic i v x = statVec i (T.pos v - T.pos (T.parent v))
      (T.subtreeWeight v • (T.subtreeCentroid v - T.pos v) +
        (T.subtreeWeight v * x + T.weight v * x ^ 2 / 2) • (T.pos v - T.pos (T.parent v))) := by
  obtain ⟨hw, hpv⟩ := hT v hv
  have hA : 0 < T.subtreeWeight v + x * T.weight v :=
    add_pos_of_nonneg_of_pos (T.subtreeWeight_nonneg (fun u hu => (hT u hu).1) v)
      (mul_pos hx hw)
  rw [edgePointStatistic, eval_eq_statVec i _ hpv (T.subdivisionPoint_mem_line v x),
    ← T.smul_subdivisionCentroid_sub v hA.ne', statVec_smul_left _ _ _ hA]

private lemma edgePointStatistic_zero (i : NodeStatistic) (v : V) :
    T.edgePointStatistic i v 0 = T.nodeStatistic i v := by
  have hs : T.subdivisionPoint v 0 = T.pos v := by
    rw [subdivisionPoint, AffineMap.lineMap_apply_zero]
  have hc : T.subdivisionCentroid v 0 = T.subtreeCentroid v := by
    by_cases h : T.subtreeWeight v = 0
    · simp only [subdivisionCentroid, h, zero_mul, add_zero, ↓reduceIte, hs,
        T.subtreeCentroid_of_eq_zero h]
    · simp only [subdivisionCentroid, h, zero_mul, add_zero, ↓reduceIte, zero_smul,
        inv_smul_smul₀ h]
  rw [edgePointStatistic, nodeStatistic, hs, hc]

-- The polynomial offset of the edge `e_v`, as a function of `x`, is continuous.
private lemma continuous_offset (v : V) :
    Continuous fun x : ℝ => T.subtreeWeight v • (T.subtreeCentroid v - T.pos v) +
      (T.subtreeWeight v * x + T.weight v * x ^ 2 / 2) • (T.pos v - T.pos (T.parent v)) := by
  fun_prop

private lemma intervalIntegrable_edgePointStatistic (hT : T.HasPositiveEdges) {v : V}
    (hv : v ≠ T.root) (i : NodeStatistic) :
    IntervalIntegrable (T.edgePointStatistic i v) MeasureTheory.volume 0 1 := by
  set F : ℝ → ℝ := fun x => statVec i (T.pos v - T.pos (T.parent v))
      (T.subtreeWeight v • (T.subtreeCentroid v - T.pos v) +
        (T.subtreeWeight v * x + T.weight v * x ^ 2 / 2) • (T.pos v - T.pos (T.parent v)))
    with hF
  have hFm : Measurable F := measurable_statVec_comp i _ (T.continuous_offset v)
  have hFi : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine MeasureTheory.IntegrableOn.of_bound (by simp) hFm.aestronglyMeasurable (bound i)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (statVec_nonneg _ _ _)]
    exact statVec_le_bound _ _ _
  refine (intervalIntegrable_congr fun x hx => ?_).1 hFi
  rw [Set.uIoc_of_le zero_le_one] at hx
  rw [hF, T.edgePointStatistic_eq_statVec hT hv i hx.1]

private lemma edgePointStatistic_nonneg (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (i : NodeStatistic) (x : ℝ) : 0 ≤ T.edgePointStatistic i v x := by
  rw [edgePointStatistic, eval_eq_statVec i _ (hT v hv).2 (T.subdivisionPoint_mem_line v x)]
  exact statVec_nonneg _ _ _

private lemma edgeImbalance_nonneg (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (i : NodeStatistic) : 0 ≤ T.edgeImbalance i v :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ => T.edgePointStatistic_nonneg hT hv i x

-- An edge's imbalance vanishes exactly when the statistic vanishes at its lower endpoint.
private lemma edgeImbalance_eq_zero_iff (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (i : NodeStatistic) : T.edgeImbalance i v = 0 ↔ T.nodeStatistic i v = 0 := by
  obtain ⟨hw, hpv⟩ := hT v hv
  have hd0 : T.pos v - T.pos (T.parent v) ≠ 0 := sub_ne_zero.2 hpv.symm
  have hW0 : 0 ≤ T.subtreeWeight v := T.subtreeWeight_nonneg (fun u hu => (hT u hu).1) v
  have hint := T.intervalIntegrable_edgePointStatistic hT hv i
  -- if the statistic vanishes on `(0, 1]`, the integral vanishes
  have hzero : (∀ x : ℝ, 0 < x → T.edgePointStatistic i v x = 0) → T.edgeImbalance i v = 0 := by
    intro h
    rw [edgeImbalance, intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall fun x hx => h x (by
        rw [Set.uIoc_of_le zero_le_one] at hx; exact hx.1)), intervalIntegral.integral_zero]
  rcases hW0.eq_or_lt with hW0 | hWpos
  · -- a leaf edge: everything vanishes
    have hnode : T.nodeStatistic i v = 0 := by
      rw [nodeStatistic, T.subtreeCentroid_of_eq_zero hW0.symm]
      cases i <;> simp [eval]
    refine ⟨fun _ => hnode, fun _ => hzero fun x hx => ?_⟩
    rw [T.edgePointStatistic_eq_statVec hT hv i hx, ← hW0, zero_smul, zero_add, zero_mul,
      zero_add, ← zero_add ((T.weight v * x ^ 2 / 2) • (T.pos v - T.pos (T.parent v)))]
    exact statVec_add_smul_eq_zero i hd0 (by cases i <;> simp [statVec])
      (by have := sq_nonneg x; positivity)
  · -- below `s_x` the offset is a positive multiple of `u + a(x) d` with `a(x) ≥ 0`
    have hform : ∀ x : ℝ, 0 < x → T.edgePointStatistic i v x =
        statVec i (T.pos v - T.pos (T.parent v)) ((T.subtreeCentroid v - T.pos v) +
          (x + T.weight v * x ^ 2 / (2 * T.subtreeWeight v)) •
            (T.pos v - T.pos (T.parent v))) := by
      intro x hx
      rw [T.edgePointStatistic_eq_statVec hT hv i hx]
      rw [show T.subtreeWeight v • (T.subtreeCentroid v - T.pos v) +
          (T.subtreeWeight v * x + T.weight v * x ^ 2 / 2) • (T.pos v - T.pos (T.parent v)) =
          T.subtreeWeight v • ((T.subtreeCentroid v - T.pos v) +
            (x + T.weight v * x ^ 2 / (2 * T.subtreeWeight v)) •
              (T.pos v - T.pos (T.parent v))) by
        rw [smul_add, smul_smul]
        congr 2
        field_simp]
      exact statVec_smul_left i _ _ hWpos
    have hnode : T.nodeStatistic i v =
        statVec i (T.pos v - T.pos (T.parent v)) (T.subtreeCentroid v - T.pos v) := by
      rw [nodeStatistic, eval_eq_statVec i _ hpv (right_mem_affineSpan_pair _ _ _)]
    rw [hnode]
    constructor
    · intro h
      by_contra hne
      have hpos : 0 < statVec i (T.pos v - T.pos (T.parent v)) (T.subtreeCentroid v - T.pos v) :=
        lt_of_le_of_ne (statVec_nonneg _ _ _) (Ne.symm hne)
      obtain ⟨τ, hτ, hτpos⟩ := exists_pos_statVec_add_smul i hd0 hpos
      -- choose `δ ∈ (0, 1]` with `a(x) < τ` on `(0, δ)`
      have hK1 : 1 ≤ 1 + T.weight v / (2 * T.subtreeWeight v) := by
        have : 0 ≤ T.weight v / (2 * T.subtreeWeight v) := by positivity
        linarith
      have hδpos : 0 < min 1 (τ / (1 + T.weight v / (2 * T.subtreeWeight v))) :=
        lt_min one_pos (div_pos hτ (by linarith))
      have hδ1 : min 1 (τ / (1 + T.weight v / (2 * T.subtreeWeight v))) ≤ 1 := min_le_left _ _
      have hfpos : ∀ x ∈ Set.Ioo (0 : ℝ) (min 1 (τ / (1 + T.weight v / (2 * T.subtreeWeight v)))),
          0 < T.edgePointStatistic i v x := by
        intro x hx
        rw [hform x hx.1]
        have ha0 : 0 ≤ x + T.weight v * x ^ 2 / (2 * T.subtreeWeight v) := by
          have := hx.1.le; positivity
        refine hτpos _ ha0 ?_
        have hxK : x * (1 + T.weight v / (2 * T.subtreeWeight v)) < τ := by
          have : x < τ / (1 + T.weight v / (2 * T.subtreeWeight v)) :=
            hx.2.trans_le (min_le_right _ _)
          rwa [lt_div_iff₀ (by linarith)] at this
        have hx1 : x ≤ 1 := hx.2.le.trans hδ1
        have : T.weight v * x ^ 2 / (2 * T.subtreeWeight v) ≤
            x * (T.weight v / (2 * T.subtreeWeight v)) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hx1 (mul_nonneg hw.le hx.1.le)]
        nlinarith
      have hsub1 : Set.uIcc (0 : ℝ) (min 1 (τ / (1 + T.weight v / (2 * T.subtreeWeight v)))) ⊆
          Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le hδpos.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl hδ1
      have hsub2 : Set.uIcc (min 1 (τ / (1 + T.weight v / (2 * T.subtreeWeight v)))) 1 ⊆
          Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le hδ1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hδpos.le le_rfl
      have h1 := intervalIntegral.intervalIntegral_pos_of_pos_on (hint.mono_set hsub1) hfpos hδpos
      have h2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hδ1 fun x _ =>
        T.edgePointStatistic_nonneg hT hv i x
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub1)
        (hint.mono_set hsub2)
      rw [edgeImbalance] at h
      linarith
    · intro h
      refine hzero fun x hx => ?_
      rw [hform x hx]
      exact statVec_add_smul_eq_zero i hd0 h (by positivity)

-- If the statistic vanishes at the lower endpoint of an edge, it vanishes along the edge.
private lemma edgePointStatistic_eq_zero_of_nodeStatistic (hT : T.HasPositiveEdges) {v : V}
    (hv : v ≠ T.root) {i : NodeStatistic} (h : T.nodeStatistic i v = 0) {x : ℝ} (hx : 0 < x) :
    T.edgePointStatistic i v x = 0 := by
  have h' : T.edgeImbalance i v = 0 := (T.edgeImbalance_eq_zero_iff hT hv i).2 h
  obtain ⟨hw, hpv⟩ := hT v hv
  have hd0 : T.pos v - T.pos (T.parent v) ≠ 0 := sub_ne_zero.2 hpv.symm
  have hW0 : 0 ≤ T.subtreeWeight v := T.subtreeWeight_nonneg (fun u hu => (hT u hu).1) v
  rw [T.edgePointStatistic_eq_statVec hT hv i hx]
  rcases hW0.eq_or_lt with hW0 | hWpos
  · rw [← hW0, zero_smul, zero_add, zero_mul, zero_add,
      ← zero_add ((T.weight v * x ^ 2 / 2) • (T.pos v - T.pos (T.parent v)))]
    exact statVec_add_smul_eq_zero i hd0 (by cases i <;> simp [statVec])
      (by have := sq_nonneg x; positivity)
  · have hnode : statVec i (T.pos v - T.pos (T.parent v)) (T.subtreeCentroid v - T.pos v) = 0 := by
      rwa [nodeStatistic, eval_eq_statVec i _ hpv (right_mem_affineSpan_pair _ _ _)] at h
    rw [show T.subtreeWeight v • (T.subtreeCentroid v - T.pos v) +
        (T.subtreeWeight v * x + T.weight v * x ^ 2 / 2) • (T.pos v - T.pos (T.parent v)) =
        T.subtreeWeight v • ((T.subtreeCentroid v - T.pos v) +
          (x + T.weight v * x ^ 2 / (2 * T.subtreeWeight v)) •
            (T.pos v - T.pos (T.parent v))) by
      rw [smul_add, smul_smul]
      congr 2
      field_simp, statVec_smul_left i _ _ hWpos]
    exact statVec_add_smul_eq_zero i hd0 hnode (by positivity)

private lemma nodeStatistic_nonneg (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (i : NodeStatistic) : 0 ≤ T.nodeStatistic i v := by
  rw [← T.edgePointStatistic_zero]
  exact T.edgePointStatistic_nonneg hT hv i 0

-- A vertex without children has statistic `0`.
private lemma nodeStatistic_eq_zero_of_leaf {v : V}
    (hv : ¬∃ c, c ≠ T.root ∧ T.parent c = v) (i : NodeStatistic) : T.nodeStatistic i v = 0 := by
  have hW : T.subtreeWeight v = 0 := by
    rw [T.subtreeWeight_eq_sum_children]
    refine Finset.sum_eq_zero fun c hc => absurd ⟨c, (Finset.mem_filter.1 hc).2⟩ hv
  rw [nodeStatistic, T.subtreeCentroid_of_eq_zero hW]
  cases i <;> simp [eval]

omit [Fintype V] [DecidableEq V] in
private lemma edgeWeighting_pos (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (ϖ : Weighting) : 0 < T.edgeWeighting ϖ v := by
  cases ϖ with
  | weight => exact (hT v hv).1
  | length => exact dist_pos.2 (hT v hv).2

private lemma imbalanceIndex_nonneg (hT : T.HasPositiveEdges) (ϖ : Weighting)
    (i : NodeStatistic) : 0 ≤ T.imbalanceIndex ϖ i := by
  refine div_nonneg (Finset.sum_nonneg fun v hv => ?_) (Finset.sum_nonneg fun v hv => ?_)
  · have hv' := (Finset.mem_erase.1 hv).1
    exact mul_nonneg (T.edgeWeighting_pos hT hv' ϖ).le (T.edgeImbalance_nonneg hT hv' i)
  · exact (T.edgeWeighting_pos hT (Finset.mem_erase.1 hv).1 ϖ).le

-- An index vanishes exactly when every edge imbalance vanishes.
private lemma imbalanceIndex_eq_zero_iff_edgeImbalance (hT : T.HasPositiveEdges) (ϖ : Weighting)
    (i : NodeStatistic) :
    T.imbalanceIndex ϖ i = 0 ↔ ∀ v, v ≠ T.root → T.edgeImbalance i v = 0 := by
  have hterm : ∀ v ∈ univ.erase T.root, 0 ≤ T.edgeWeighting ϖ v * T.edgeImbalance i v :=
    fun v hv => mul_nonneg (T.edgeWeighting_pos hT (Finset.mem_erase.1 hv).1 ϖ).le
      (T.edgeImbalance_nonneg hT (Finset.mem_erase.1 hv).1 i)
  rcases (univ.erase T.root).eq_empty_or_nonempty with hemp | hne
  · have hall : ∀ v, v = T.root := fun v => by
      by_contra h
      exact Finset.notMem_empty v (hemp ▸ Finset.mem_erase.2 ⟨h, Finset.mem_univ v⟩)
    simp only [imbalanceIndex, hemp, Finset.sum_empty, div_zero, true_iff]
    exact fun v hv => absurd (hall v) hv
  · have hD : 0 < ∑ v ∈ univ.erase T.root, T.edgeWeighting ϖ v :=
      Finset.sum_pos (fun v hv => T.edgeWeighting_pos hT (Finset.mem_erase.1 hv).1 ϖ) hne
    rw [imbalanceIndex, div_eq_zero_iff, or_iff_left hD.ne', Finset.sum_eq_zero_iff_of_nonneg hterm]
    constructor
    · intro h v hv
      have := h v (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)
      exact (mul_eq_zero.1 this).resolve_left (T.edgeWeighting_pos hT hv ϖ).ne'
    · intro h v hv
      rw [h v (Finset.mem_erase.1 hv).1, mul_zero]

/-- **Ranges of the node imbalance statistics.** At every vertex $v \ne \rho$ of a rooted 3D tree,
the centroid angle satisfies $\mathcal{A}(v) \in [0, \pi]$, the minimal centroid angle
$\alpha(v) \in [0, \pi/2]$, the relative centroid distance $\mu(v) \in [0, 1]$ and the expanded
relative centroid distance $\mathcal{M}(v) \in [0, 2]$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 3.1–3.4)][kersting2023measuring]. -/
theorem nodeStatistic_mem_Icc (v : V) :
    T.nodeStatistic .centroidAngle v ∈ Set.Icc 0 Real.pi ∧
      T.nodeStatistic .minimalCentroidAngle v ∈ Set.Icc 0 (Real.pi / 2) ∧
      T.nodeStatistic .relativeCentroidDistance v ∈ Set.Icc 0 1 ∧
      T.nodeStatistic .expandedRelativeCentroidDistance v ∈ Set.Icc 0 2 := by
  have h := fun i => eval_mem_Icc i (T.subtreeCentroid v)
    (right_mem_affineSpan_pair ℝ (T.pos (T.parent v)) (T.pos v))
  exact ⟨h .centroidAngle, h .minimalCentroidAngle, h .relativeCentroidDistance,
    h .expandedRelativeCentroidDistance⟩

/-- **Relative centroid distance and centroid angle.** At every vertex $v \ne \rho$ of a rooted 3D
tree, $\mu(v) = \sin \alpha(v) = \sin \mathcal{A}(v)$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Remark 3.6, Proposition B.1)][kersting2023measuring]. -/
theorem nodeStatistic_relativeCentroidDistance_eq_sin (v : V) :
    T.nodeStatistic .relativeCentroidDistance v =
        Real.sin (T.nodeStatistic .minimalCentroidAngle v) ∧
      T.nodeStatistic .relativeCentroidDistance v =
        Real.sin (T.nodeStatistic .centroidAngle v) := by
  obtain ⟨h1, h2⟩ := eval_relativeCentroidDistance_eq_sin (T.subtreeCentroid v)
    (right_mem_affineSpan_pair ℝ (T.pos (T.parent v)) (T.pos v))
  exact ⟨h1.trans h2.symm, h1⟩

/-- **Balanced vertices for the sideways statistics.** For a vertex $v \ne \rho$ of a rooted 3D
tree at a position distinct from that of its parent, and $i$ the minimal centroid angle $\alpha$ or
the relative centroid distance $\mu$, $i(v) = 0$ if and only if the centroid
$\mathcal{C}(\mathsf{T}_v)$ lies on the line through $p(v)$ and $v$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 3.2, 3.3, proof of Theorem
4.12)][kersting2023measuring]. -/
theorem nodeStatistic_eq_zero_iff_mem_line {v : V} (hv : T.pos (T.parent v) ≠ T.pos v)
    {i : NodeStatistic} (hi : i = .minimalCentroidAngle ∨ i = .relativeCentroidDistance) :
    T.nodeStatistic i v = 0 ↔ T.subtreeCentroid v ∈ line[ℝ, T.pos (T.parent v), T.pos v] := by
  rw [nodeStatistic, eval_eq_statVec i _ hv (right_mem_affineSpan_pair _ _ _),
    statVec_eq_zero_iff_of_line hi (sub_ne_zero.2 hv.symm)]
  constructor
  · rintro ⟨r, hr⟩
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨1 + r, ?_⟩
    rw [AffineMap.lineMap_apply_module', add_smul, one_smul, ← hr]
    abel
  · intro h
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
    refine ⟨r - 1, ?_⟩
    rw [← hr, AffineMap.lineMap_apply_module', sub_smul, one_smul]
    abel

/-- **Balanced vertices for the full-swing statistics.** For a vertex $v \ne \rho$ of a rooted 3D
tree at a position distinct from that of its parent, and $i$ the centroid angle $\mathcal{A}$ or the
expanded relative centroid distance $\mathcal{M}$, $i(v) = 0$ if and only if
$\mathcal{C}(\mathsf{T}_v) = v$ or $\mathcal{C}(\mathsf{T}_v) = v + x\,(v - p(v))$ for some
$x > 0$, that is, the centroid lies on the line through $p(v)$ and $v$ ahead of $v$ in the
direction of growth.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definitions 3.1, 3.4, Remark 3.5, proof of Theorem
4.12)][kersting2023measuring]. -/
theorem nodeStatistic_eq_zero_iff_ahead {v : V} (hv : T.pos (T.parent v) ≠ T.pos v)
    {i : NodeStatistic} (hi : i = .centroidAngle ∨ i = .expandedRelativeCentroidDistance) :
    T.nodeStatistic i v = 0 ↔ T.subtreeCentroid v = T.pos v ∨
      ∃ x : ℝ, 0 < x ∧ T.subtreeCentroid v = T.pos v + x • (T.pos v - T.pos (T.parent v)) := by
  rw [nodeStatistic, eval_eq_statVec i _ hv (right_mem_affineSpan_pair _ _ _),
    statVec_eq_zero_iff_of_ahead hi (sub_ne_zero.2 hv.symm)]
  constructor
  · rintro ⟨r, hr, hu⟩
    rcases hr.eq_or_lt with rfl | hr
    · left
      rw [zero_smul, sub_eq_zero] at hu
      exact hu
    · right
      exact ⟨r, hr, by rw [← hu]; abel⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact ⟨0, le_rfl, by rw [h, sub_self, zero_smul]⟩
    · exact ⟨x, hx.le, by rw [h]; abel⟩

/-- **Minimal trees.** For a rooted 3D tree whose edges have positive weights and positive lengths,
a weighting $\varpi \in \{w, \ell\}$ and a statistic $i \in \{\mathcal{A}, \alpha, \mu,
\mathcal{M}\}$, the index $\widetilde{I}^{\varpi}(\mathsf{T})$ is $0$ if and only if
$i(v) = 0$ for every interior vertex $v \ne \rho$, that is, every vertex $v \ne \rho$ with at
least one child.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Theorem 4.12)][kersting2023measuring]. -/
theorem imbalanceIndex_eq_zero_iff (hT : T.HasPositiveEdges) (ϖ : Weighting)
    (i : NodeStatistic) :
    T.imbalanceIndex ϖ i = 0 ↔
      ∀ v, v ≠ T.root → (∃ c, c ≠ T.root ∧ T.parent c = v) → T.nodeStatistic i v = 0 := by
  rw [T.imbalanceIndex_eq_zero_iff_edgeImbalance hT]
  constructor
  · intro h v hv _
    exact (T.edgeImbalance_eq_zero_iff hT hv i).1 (h v hv)
  · intro h v hv
    refine (T.edgeImbalance_eq_zero_iff hT hv i).2 ?_
    by_cases hc : ∃ c, c ≠ T.root ∧ T.parent c = v
    · exact h v hv hc
    · exact T.nodeStatistic_eq_zero_of_leaf hc i

/-- **Weight- and length-minimal trees coincide.** For a rooted 3D tree whose edges have positive
weights and positive lengths and a statistic $i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$,
the weight-weighted index $\widetilde{I}^{w}(\mathsf{T})$ is $0$ if and only if the
length-weighted index $\widetilde{I}^{\ell}(\mathsf{T})$ is $0$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Theorem 4.12)][kersting2023measuring]. -/
theorem imbalanceIndex_weight_eq_zero_iff_length (hT : T.HasPositiveEdges) (i : NodeStatistic) :
    T.imbalanceIndex .weight i = 0 ↔ T.imbalanceIndex .length i = 0 := by
  rw [T.imbalanceIndex_eq_zero_iff hT, T.imbalanceIndex_eq_zero_iff hT]

/-- **Minimal trees for the four statistics.** For a rooted 3D tree whose edges have positive
weights and positive lengths and a weighting $\varpi \in \{w, \ell\}$,
$\widetilde{\mathcal{A}}^{\varpi}(\mathsf{T}) = 0$ if and only if
$\widetilde{\mathcal{M}}^{\varpi}(\mathsf{T}) = 0$,
$\widetilde{\alpha}^{\varpi}(\mathsf{T}) = 0$ if and only if
$\widetilde{\mu}^{\varpi}(\mathsf{T}) = 0$, and $\widetilde{\mathcal{A}}^{\varpi}(\mathsf{T}) = 0$
implies $\widetilde{\alpha}^{\varpi}(\mathsf{T}) = 0$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Corollary 4.13)][kersting2023measuring]. -/
theorem imbalanceIndex_eq_zero_relations (hT : T.HasPositiveEdges) (ϖ : Weighting) :
    (T.imbalanceIndex ϖ .centroidAngle = 0 ↔
        T.imbalanceIndex ϖ .expandedRelativeCentroidDistance = 0) ∧
      (T.imbalanceIndex ϖ .minimalCentroidAngle = 0 ↔
        T.imbalanceIndex ϖ .relativeCentroidDistance = 0) ∧
      (T.imbalanceIndex ϖ .centroidAngle = 0 → T.imbalanceIndex ϖ .minimalCentroidAngle = 0) := by
  simp only [T.imbalanceIndex_eq_zero_iff hT]
  have hA : ∀ v, v ≠ T.root → (T.nodeStatistic .centroidAngle v = 0 ↔
      T.nodeStatistic .expandedRelativeCentroidDistance v = 0) := fun v hv => by
    rw [T.nodeStatistic_eq_zero_iff_ahead (hT v hv).2 (Or.inl rfl),
      T.nodeStatistic_eq_zero_iff_ahead (hT v hv).2 (Or.inr rfl)]
  have hα : ∀ v, v ≠ T.root → (T.nodeStatistic .minimalCentroidAngle v = 0 ↔
      T.nodeStatistic .relativeCentroidDistance v = 0) := fun v hv => by
    rw [T.nodeStatistic_eq_zero_iff_mem_line (hT v hv).2 (Or.inl rfl),
      T.nodeStatistic_eq_zero_iff_mem_line (hT v hv).2 (Or.inr rfl)]
  have hAα : ∀ v, v ≠ T.root → T.nodeStatistic .centroidAngle v = 0 →
      T.nodeStatistic .minimalCentroidAngle v = 0 := fun v hv h => by
    rw [T.nodeStatistic_eq_zero_iff_mem_line (hT v hv).2 (Or.inl rfl)]
    rcases (T.nodeStatistic_eq_zero_iff_ahead (hT v hv).2 (Or.inl rfl)).1 h with h | ⟨x, -, h⟩
    · rw [h]; exact right_mem_affineSpan_pair _ _ _
    · refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨1 + x, ?_⟩
      rw [AffineMap.lineMap_apply_module', add_smul, one_smul, h]
      abel
  refine ⟨⟨fun h v hv hc => (hA v hv).1 (h v hv hc), fun h v hv hc => (hA v hv).2 (h v hv hc)⟩,
    ⟨fun h v hv hc => (hα v hv).1 (h v hv hc), fun h v hv hc => (hα v hv).2 (h v hv hc)⟩,
    fun h v hv hc => hAα v hv (h v hv hc)⟩

/-- **Sensitivity to node imbalance.** For a rooted 3D tree whose edges have positive weights and
positive lengths, a weighting $\varpi \in \{w, \ell\}$ and a statistic
$i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$, the index $\widetilde{I}^{\varpi}(\mathsf{T})$ is
positive if and only if some vertex $v \ne \rho$ has $i(v) > 0$ or some subdivision point
$s_x = v + x\,(p(v) - v)$, $0 < x < 1$, of an edge $e_v$ has $i_{\mathsf{T},e_v}(s_x) > 0$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.12, Theorem 4.6)][kersting2023measuring]. -/
theorem imbalanceIndex_pos_iff (hT : T.HasPositiveEdges) (ϖ : Weighting) (i : NodeStatistic) :
    0 < T.imbalanceIndex ϖ i ↔ ∃ v, v ≠ T.root ∧
      (0 < T.nodeStatistic i v ∨ ∃ x ∈ Set.Ioo (0 : ℝ) 1, 0 < T.edgePointStatistic i v x) := by
  rw [(T.imbalanceIndex_nonneg hT ϖ i).lt_iff_ne', ne_eq,
    T.imbalanceIndex_eq_zero_iff_edgeImbalance hT]
  constructor
  · intro h
    simp only [not_forall] at h
    obtain ⟨v, hv, hne⟩ := h
    refine ⟨v, hv, Or.inl ?_⟩
    have : T.nodeStatistic i v ≠ 0 := fun h0 => hne ((T.edgeImbalance_eq_zero_iff hT hv i).2 h0)
    exact lt_of_le_of_ne (T.nodeStatistic_nonneg hT hv i) (Ne.symm this)
  · rintro ⟨v, hv, hpos⟩ hall
    have h0 := (T.edgeImbalance_eq_zero_iff hT hv i).1 (hall v hv)
    rcases hpos with hpos | ⟨x, hx, hpos⟩
    · exact hpos.ne' h0
    · exact hpos.ne' (T.edgePointStatistic_eq_zero_of_nodeStatistic hT hv h0 hx.1)

/-- **Trees without interior vertices are balanced.** For a rooted 3D tree whose edges have positive
weights and positive lengths and in which no vertex other than the root has a child (for example a
tree with a single edge), each of the eight 3D imbalance indices is $0$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.11, Theorem 4.6)][kersting2023measuring], stated
there for a tree consisting of a single edge. -/
theorem imbalanceIndex_eq_zero_of_forall_not_exists_child (hT : T.HasPositiveEdges)
    (h : ∀ v, v ≠ T.root → ¬∃ c, c ≠ T.root ∧ T.parent c = v) (ϖ : Weighting)
    (i : NodeStatistic) : T.imbalanceIndex ϖ i = 0 :=
  (T.imbalanceIndex_eq_zero_iff hT ϖ i).2 fun v hv hc => absurd hc (h v hv)

-- The statistics along an edge depend only on the edge's endpoints and weight and on the weight
-- and centroid of the subtree below it.
private lemma edgePointStatistic_congr {U : Type*} [Fintype U] [DecidableEq U]
    (S : RootedTree3D U) {u : U} {v : V} (h1 : S.pos (S.parent u) = T.pos (T.parent v))
    (h2 : S.pos u = T.pos v) (h3 : S.weight u = T.weight v)
    (h4 : S.subtreeWeight u = T.subtreeWeight v) (h5 : S.subtreeCentroid u = T.subtreeCentroid v)
    (i : NodeStatistic) (x : ℝ) : S.edgePointStatistic i u x = T.edgePointStatistic i v x := by
  simp only [edgePointStatistic, subdivisionCentroid, subdivisionPoint, h1, h2, h3, h4, h5]

private lemma edgeImbalance_congr {U : Type*} [Fintype U] [DecidableEq U]
    (S : RootedTree3D U) {u : U} {v : V} (h1 : S.pos (S.parent u) = T.pos (T.parent v))
    (h2 : S.pos u = T.pos v) (h3 : S.weight u = T.weight v)
    (h4 : S.subtreeWeight u = T.subtreeWeight v) (h5 : S.subtreeCentroid u = T.subtreeCentroid v)
    (i : NodeStatistic) : S.edgeImbalance i u = T.edgeImbalance i v := by
  simp only [edgeImbalance, T.edgePointStatistic_congr S h1 h2 h3 h4 h5 i]

end EdgeAnalysis

end RootedTree3D

namespace RootedTree3D

variable {V : Type*} (T : RootedTree3D V)

/-- **Moved and resized tree.** For an affine isometry $f$ of $\mathbb{R}^3$ (a translation
composed with an orthogonal linear map, such as a rotation or a mirroring) and reals $r$ and
$\kappa$, the
rooted 3D tree with the same vertices, root and parents in which each vertex $u$ lies at
$r\,f(u)$ and each edge weight $w(e_u)$ is replaced by $\kappa\,w(e_u)$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.7)][kersting2023measuring]. -/
noncomputable def map (f : E3 →ᵃⁱ[ℝ] E3) (r κ : ℝ) : RootedTree3D V where
  root := T.root
  parent := T.parent
  parent_root := T.parent_root
  exists_iterate_parent_eq_root := T.exists_iterate_parent_eq_root
  pos u := r • f (T.pos u)
  weight u := κ * T.weight u

-- Unfold `map`.
@[simp] theorem map_root (f : E3 →ᵃⁱ[ℝ] E3) (r κ : ℝ) : (T.map f r κ).root = T.root := by
  simp only [map]

-- Unfold `map`.
@[simp] theorem map_parent (f : E3 →ᵃⁱ[ℝ] E3) (r κ : ℝ) : (T.map f r κ).parent = T.parent := by
  simp only [map]

-- Unfold `map`.
@[simp] theorem map_pos (f : E3 →ᵃⁱ[ℝ] E3) (r κ : ℝ) (u : V) :
    (T.map f r κ).pos u = r • f (T.pos u) := by
  simp only [map]

-- Unfold `map`.
@[simp] theorem map_weight (f : E3 →ᵃⁱ[ℝ] E3) (r κ : ℝ) (u : V) :
    (T.map f r κ).weight u = κ * T.weight u := by
  simp only [map]

section MapProofs

open NodeStatistic

variable [Fintype V] [DecidableEq V] (f : E3 →ᵃⁱ[ℝ] E3) {r κ : ℝ}

omit [DecidableEq V] in
private lemma map_descendants (v : V) : (T.map f r κ).descendants v = T.descendants v := by
  ext u
  rw [mem_descendants, mem_descendants, map_parent]

private lemma map_subtreeWeight (v : V) :
    (T.map f r κ).subtreeWeight v = κ * T.subtreeWeight v := by
  rw [subtreeWeight, subtreeWeight, map_descendants, Finset.mul_sum]
  rfl

-- The similarity `x ↦ r f(x)` as an affine map.
private lemma similarity_apply (x : E3) : (r • f.toAffineMap) x = r • f x := by
  rw [FunLike.coe_smul, Pi.smul_apply, AffineIsometry.coe_toAffineMap]

-- An affine map is its linear part plus a translation.
private lemma affine_apply (g : E3 →ᵃ[ℝ] E3) (x : E3) : g x = g.linear x + g 0 := by
  simpa using congrFun (AffineMap.decomp g) x

-- Affine maps commute with weighted means.
private lemma affine_inv_smul (g : E3 →ᵃ[ℝ] E3) {A a b : ℝ} (hA : a + b = A) (hA0 : A ≠ 0)
    (P Q : E3) : g (A⁻¹ • (a • P + b • Q)) = A⁻¹ • (a • g P + b • g Q) := by
  rw [affine_apply g, affine_apply g P, affine_apply g Q, map_smul, map_add, map_smul, map_smul,
    show a • (g.linear P + g 0) + b • (g.linear Q + g 0) =
      (a • g.linear P + b • g.linear Q) + A • g 0 by rw [← hA]; module,
    smul_add A⁻¹ (a • g.linear P + b • g.linear Q) (A • g 0), inv_smul_smul₀ hA0]

omit [Fintype V] [DecidableEq V] in
private lemma affine_sum_smul (g : E3 →ᵃ[ℝ] E3) (s : Finset V) (w : V → ℝ) (z : V → E3) :
    ∑ u ∈ s, w u • g (z u) = g.linear (∑ u ∈ s, w u • z u) + (∑ u ∈ s, w u) • g 0 := by
  simp only [affine_apply g (z _), smul_add, Finset.sum_add_distrib, map_sum, map_smul,
    Finset.sum_smul]

private lemma similarity_midpoint (a b : E3) :
    midpoint ℝ (r • f a) (r • f b) = r • f (midpoint ℝ a b) := by
  have h := AffineMap.map_midpoint (r • f.toAffineMap) a b
  rw [similarity_apply, similarity_apply, similarity_apply] at h
  exact h.symm

private lemma map_subtreeCentroid (hκ : 0 < κ) (hw : ∀ u, u ≠ T.root → 0 < T.weight u) (v : V) :
    (T.map f r κ).subtreeCentroid v = r • f (T.subtreeCentroid v) := by
  by_cases h : T.subtreeWeight v = 0
  · rw [subtreeCentroid_of_eq_zero _ (by rw [map_subtreeWeight, h, mul_zero]),
      T.subtreeCentroid_of_eq_zero h, map_pos]
  · have h' : (T.map f r κ).subtreeWeight v ≠ 0 := by
      rw [map_subtreeWeight]; exact mul_ne_zero hκ.ne' h
    rw [subtreeCentroid_of_ne_zero _ h', map_subtreeWeight, map_descendants]
    simp only [map_pos, map_weight, map_parent, similarity_midpoint, mul_smul]
    rw [← Finset.smul_sum]
    have key : ∑ u ∈ (T.descendants v).erase v,
        T.weight u • (r • f (midpoint ℝ (T.pos (T.parent u)) (T.pos u))) =
          T.subtreeWeight v • (r • f (T.subtreeCentroid v)) := by
      have h1 := affine_sum_smul (r • f.toAffineMap) ((T.descendants v).erase v) T.weight
        fun u => midpoint ℝ (T.pos (T.parent u)) (T.pos u)
      simp only [similarity_apply] at h1
      rw [h1, ← T.subtreeWeight_smul_subtreeCentroid hw v, ← subtreeWeight, map_smul,
        ← smul_add, ← similarity_apply f (T.subtreeCentroid v),
        affine_apply (r • f.toAffineMap) (T.subtreeCentroid v), similarity_apply]
    rw [key, smul_smul, smul_smul, mul_assoc,
      show (κ * T.subtreeWeight v)⁻¹ * (κ * T.subtreeWeight v) = 1 from
      inv_mul_cancel₀ (mul_ne_zero hκ.ne' h), one_smul]

omit [Fintype V] [DecidableEq V] in
private lemma map_subdivisionPoint (v : V) (x : ℝ) :
    (T.map f r κ).subdivisionPoint v x = r • f (T.subdivisionPoint v x) := by
  rw [subdivisionPoint, subdivisionPoint, map_pos, map_pos, map_parent, ← similarity_apply f,
    ← similarity_apply f, ← similarity_apply f, AffineMap.apply_lineMap]

private lemma map_subdivisionCentroid (hκ : 0 < κ) (hw : ∀ u, u ≠ T.root → 0 < T.weight u)
    (v : V) (x : ℝ) :
    (T.map f r κ).subdivisionCentroid v x = r • f (T.subdivisionCentroid v x) := by
  have hA : (T.map f r κ).subtreeWeight v + x * (T.map f r κ).weight v =
      κ * (T.subtreeWeight v + x * T.weight v) := by
    rw [map_subtreeWeight, map_weight]; ring
  by_cases h : T.subtreeWeight v + x * T.weight v = 0
  · have h1 : (T.map f r κ).subtreeWeight v + x * (T.map f r κ).weight v = 0 := by
      rw [hA, h, mul_zero]
    simp only [subdivisionCentroid, h, h1, ↓reduceIte, map_subdivisionPoint]
  · have h1 : (T.map f r κ).subtreeWeight v + x * (T.map f r κ).weight v ≠ 0 := by
      rw [hA]; exact mul_ne_zero hκ.ne' h
    simp only [subdivisionCentroid, h, h1, ↓reduceIte]
    rw [hA, map_subtreeWeight, map_weight, map_subdivisionPoint,
      T.map_subtreeCentroid f hκ hw, map_pos, similarity_midpoint]
    conv_rhs => rw [← similarity_apply f, affine_inv_smul _ rfl h, similarity_apply,
      similarity_apply]
    rw [mul_inv_rev, mul_smul, mul_left_comm x κ, mul_smul κ, mul_smul κ, ← smul_add,
      inv_smul_smul₀ hκ.ne']

private lemma map_eval (i : NodeStatistic) (hr : 0 < r) {p v s : E3} (c : E3) (hpv : p ≠ v)
    (hs : s ∈ line[ℝ, p, v]) :
    i.eval (r • f p) (r • f v) (r • f s) (r • f c) = i.eval p v s c := by
  have hinj : Function.Injective fun x : E3 => r • f x := fun a b hab =>
    f.injective (smul_right_injective E3 hr.ne' hab)
  have hpv' : r • f p ≠ r • f v := fun h => hpv (hinj h)
  have hs' : r • f s ∈ line[ℝ, r • f p, r • f v] := by
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hs
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨t, ?_⟩
    rw [← similarity_apply f, ← similarity_apply f, ← similarity_apply f, AffineMap.apply_lineMap]
  have hsub : ∀ a b : E3, r • f a - r • f b = r • f.linearIsometry (a - b) := fun a b => by
    rw [← smul_sub, ← vsub_eq_sub, ← f.map_vsub, vsub_eq_sub]
  rw [eval_eq_statVec i _ hpv' hs', eval_eq_statVec i _ hpv hs, hsub, hsub,
    statVec_smul_left _ _ _ hr, statVec_smul_right _ _ _ hr, statVec_map]

/-- **Robustness to shifting, rotating, mirroring and resizing.** For a rooted 3D tree whose edges
have positive weights and positive lengths, an affine isometry $f$ of $\mathbb{R}^3$ (a translation
composed with an orthogonal linear map, such as a rotation or a mirroring) and reals $r > 0$ and
$\kappa > 0$, moving every vertex
$u$ to $r\,f(u)$ and multiplying every edge weight by $\kappa$ leaves each of the eight 3D
imbalance indices unchanged.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Theorem 4.6, Remark 4.7)][kersting2023measuring]. -/
theorem imbalanceIndex_map (hT : T.HasPositiveEdges) (hr : 0 < r) (hκ : 0 < κ) (ϖ : Weighting)
    (i : NodeStatistic) : (T.map f r κ).imbalanceIndex ϖ i = T.imbalanceIndex ϖ i := by
  have hw : ∀ u, u ≠ T.root → 0 < T.weight u := fun u hu => (hT u hu).1
  have hedge : ∀ v, v ≠ T.root → (T.map f r κ).edgeImbalance i v = T.edgeImbalance i v := by
    intro v hv
    simp only [edgeImbalance, edgePointStatistic]
    congr 1
    ext x
    rw [map_parent, map_pos, map_pos, map_subdivisionPoint, T.map_subdivisionCentroid f hκ hw,
      map_eval f i hr _ (hT v hv).2 (T.subdivisionPoint_mem_line v x)]
  have hfac : ∃ c : ℝ, c ≠ 0 ∧ ∀ v, (T.map f r κ).edgeWeighting ϖ v = c * T.edgeWeighting ϖ v := by
    cases ϖ with
    | weight => exact ⟨κ, hκ.ne', fun v => by simp only [edgeWeighting, map_weight]⟩
    | length =>
        refine ⟨r, hr.ne', fun v => ?_⟩
        simp only [edgeWeighting, edgeLength, map_pos, map_parent]
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr, f.dist_map]
  obtain ⟨c, hc, hfac⟩ := hfac
  rw [imbalanceIndex, imbalanceIndex, map_root]
  rw [Finset.sum_congr rfl fun v hv => by rw [hfac v, hedge v (Finset.mem_erase.1 hv).1, mul_assoc],
    Finset.sum_congr rfl fun v _ => hfac v, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_div_mul_left _ _ hc]

end MapProofs

section Elongate

open NodeStatistic

variable [Fintype V] [DecidableEq V]

/-- **Elongated edge.** For a vertex $v$ of a rooted 3D tree and $t \in \mathbb{R}$, the rooted 3D
tree with the same vertices, root and parents in which every vertex $u$ of the pending subtree
$\mathsf{T}_v$ is moved to $u + t\,(v - p(v))$ and the weight of the edge $e_v = (p(v), v)$ is
multiplied by $1 + t$, all other positions and weights being unchanged.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.11)][kersting2023measuring]. -/
noncomputable def elongate (v : V) (t : ℝ) : RootedTree3D V where
  root := T.root
  parent := T.parent
  parent_root := T.parent_root
  exists_iterate_parent_eq_root := T.exists_iterate_parent_eq_root
  pos u := if u ∈ T.descendants v then T.pos u + t • (T.pos v - T.pos (T.parent v)) else T.pos u
  weight u := if u = v then (1 + t) * T.weight v else T.weight u

-- Unfold `elongate`.
@[simp] theorem elongate_root (v : V) (t : ℝ) : (T.elongate v t).root = T.root := by
  simp only [elongate]

-- Unfold `elongate`.
@[simp] theorem elongate_parent (v : V) (t : ℝ) : (T.elongate v t).parent = T.parent := by
  simp only [elongate]

-- Unfold `elongate`.
theorem elongate_pos (v : V) (t : ℝ) (u : V) : (T.elongate v t).pos u =
    if u ∈ T.descendants v then T.pos u + t • (T.pos v - T.pos (T.parent v)) else T.pos u := by
  simp only [elongate]

-- Unfold `elongate`.
theorem elongate_weight (v : V) (t : ℝ) (u : V) :
    (T.elongate v t).weight u = if u = v then (1 + t) * T.weight v else T.weight u := by
  simp only [elongate]

omit [DecidableEq V] in
-- The parent of a vertex of a pending subtree other than its root lies in the subtree.
theorem parent_mem_descendants {u v : V} (hu : u ∈ T.descendants v) (huv : u ≠ v) :
    T.parent u ∈ T.descendants v := by
  obtain ⟨n, hn⟩ := T.mem_descendants.1 hu
  cases n with
  | zero => exact absurd hn huv
  | succ n => exact T.mem_descendants.2 ⟨n, by rwa [← Function.iterate_succ_apply]⟩

omit [DecidableEq V] in
private lemma mem_descendants_of_parent_mem {u v : V} (hu : T.parent u ∈ T.descendants v) :
    u ∈ T.descendants v := by
  obtain ⟨n, hn⟩ := T.mem_descendants.1 hu
  exact T.mem_descendants.2 ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

omit [DecidableEq V] in
private lemma parent_notMem_descendants {v : V} (hv : v ≠ T.root) :
    T.parent v ∉ T.descendants v := by
  intro h
  obtain ⟨n, hn⟩ := T.mem_descendants.1 h
  exact hv (T.eq_root_of_iterate_succ (by rwa [Function.iterate_succ_apply]))

private lemma elongate_descendants (v : V) (t : ℝ) (u : V) :
    (T.elongate v t).descendants u = T.descendants u := by
  ext a
  rw [mem_descendants, mem_descendants, elongate_parent]

private lemma elongate_subtreeWeight_self (v : V) (t : ℝ) :
    (T.elongate v t).subtreeWeight v = T.subtreeWeight v := by
  rw [subtreeWeight, subtreeWeight, elongate_descendants]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [elongate_weight, ite_eq_right (Finset.mem_erase.1 hu).1]

private lemma elongate_subtreeCentroid_self (hw : ∀ u, u ≠ T.root → 0 < T.weight u) (v : V)
    (t : ℝ) : (T.elongate v t).subtreeCentroid v =
      T.subtreeCentroid v + t • (T.pos v - T.pos (T.parent v)) := by
  by_cases h : T.subtreeWeight v = 0
  · rw [subtreeCentroid_of_eq_zero _ (by rw [elongate_subtreeWeight_self, h]),
      T.subtreeCentroid_of_eq_zero h, elongate_pos, ite_eq_left (T.self_mem_descendants v)]
  · rw [subtreeCentroid_of_ne_zero _ (by rwa [elongate_subtreeWeight_self]),
      elongate_subtreeWeight_self, elongate_descendants]
    have hsum : ∑ u ∈ (T.descendants v).erase v, (T.elongate v t).weight u •
        midpoint ℝ ((T.elongate v t).pos ((T.elongate v t).parent u)) ((T.elongate v t).pos u) =
        ∑ u ∈ (T.descendants v).erase v, T.weight u •
          midpoint ℝ (T.pos (T.parent u)) (T.pos u) +
            T.subtreeWeight v • (t • (T.pos v - T.pos (T.parent v))) := by
      rw [subtreeWeight, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨huv, hu'⟩ := Finset.mem_erase.1 hu
      rw [elongate_weight, ite_eq_right huv, elongate_parent, elongate_pos, elongate_pos,
        ite_eq_left (T.parent_mem_descendants hu' huv), ite_eq_left hu', ← smul_add]
      congr 1
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [hsum, smul_add, ← T.subtreeWeight_smul_subtreeCentroid hw v, inv_smul_smul₀ h,
      inv_smul_smul₀ h]

private lemma elongate_hasPositiveEdges (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    {t : ℝ} (ht : 0 ≤ t) : (T.elongate v t).HasPositiveEdges := by
  intro u hu
  rw [elongate_root] at hu
  rw [elongate_weight, elongate_parent, elongate_pos, elongate_pos]
  obtain ⟨hw, hpu⟩ := hT u hu
  refine ⟨?_, ?_⟩
  · split_ifs
    · subst u; exact mul_pos (by linarith) hw
    · exact hw
  · by_cases huv : u = v
    · subst huv
      rw [ite_eq_right (T.parent_notMem_descendants hv), ite_eq_left (T.self_mem_descendants u)]
      intro h
      apply hpu
      have h2 : (1 + t) • (T.pos (T.parent u) - T.pos u) = 0 := by
        have h3 := sub_eq_zero.2 h
        rw [← h3]
        module
      exact sub_eq_zero.1 ((smul_eq_zero_iff_right (by linarith)).1 h2)
    · by_cases hmem : u ∈ T.descendants v
      · rw [ite_eq_left (T.parent_mem_descendants hmem huv), ite_eq_left hmem]
        intro h; exact hpu (add_right_cancel h)
      · rw [ite_eq_right (fun h => hmem (T.mem_descendants_of_parent_mem h)), ite_eq_right hmem]
        exact hpu

private lemma elongate_edgeWeighting_self {v : V} (hv : v ≠ T.root) {t : ℝ} (ht : 0 ≤ t)
    (ϖ : Weighting) : (T.elongate v t).edgeWeighting ϖ v = (1 + t) * T.edgeWeighting ϖ v := by
  cases ϖ with
  | weight => simp only [edgeWeighting, elongate_weight, ↓reduceIte]
  | length =>
      simp only [edgeWeighting, edgeLength, elongate_parent, elongate_pos,
        ite_eq_right (T.parent_notMem_descendants hv), ite_eq_left (T.self_mem_descendants v)]
      rw [dist_eq_norm, dist_eq_norm, show T.pos (T.parent v) - (T.pos v + t • (T.pos v -
        T.pos (T.parent v))) = (1 + t) • (T.pos (T.parent v) - T.pos v) by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]

private lemma elongate_edgeWeighting_of_ne {u v : V} (huv : u ≠ v) (t : ℝ) (ϖ : Weighting) :
    (T.elongate v t).edgeWeighting ϖ u = T.edgeWeighting ϖ u := by
  cases ϖ with
  | weight => simp only [edgeWeighting, elongate_weight, huv, ↓reduceIte]
  | length =>
      simp only [edgeWeighting, edgeLength, elongate_parent, elongate_pos]
      by_cases hmem : u ∈ T.descendants v
      · rw [ite_eq_left (T.parent_mem_descendants hmem huv), ite_eq_left hmem, dist_add_right]
      · rw [ite_eq_right (fun h => hmem (T.mem_descendants_of_parent_mem h)), ite_eq_right hmem]

private lemma edgeImbalance_le_bound (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (i : NodeStatistic) : T.edgeImbalance i v ≤ bound i := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (T.intervalIntegrable_edgePointStatistic hT hv i) (intervalIntegrable_const (c := bound i))
    fun x _ => (eval_mem_Icc i _ (T.subdivisionPoint_mem_line v x)).2
  rwa [intervalIntegral.integral_const, sub_zero, one_smul] at h

-- Elongating an edge drives its own imbalance to `0`.
private lemma tendsto_edgeImbalance_elongate (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (i : NodeStatistic) :
    Filter.Tendsto (fun t => (T.elongate v t).edgeImbalance i v) Filter.atTop (nhds 0) := by
  obtain ⟨hw, hpv⟩ := hT v hv
  have hw' : ∀ u, u ≠ T.root → 0 < T.weight u := fun u hu => (hT u hu).1
  set d := T.pos v - T.pos (T.parent v) with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hpv.symm
  have hW0 : 0 ≤ T.subtreeWeight v := T.subtreeWeight_nonneg hw' v
  -- the integrand of the elongated tree on `(0, 1]`
  have hF : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, 0 < y → (T.elongate v t).edgePointStatistic i v y =
      statVec i d (T.subtreeWeight v • (T.subtreeCentroid v - T.pos v) +
        ((1 + t) * (T.subtreeWeight v * y + (1 + t) * T.weight v * y ^ 2 / 2)) • d) := by
    intro t ht y hy
    rw [(T.elongate v t).edgePointStatistic_eq_statVec (T.elongate_hasPositiveEdges hT hv ht)
      (by rwa [elongate_root]) i hy, elongate_subtreeWeight_self,
      T.elongate_subtreeCentroid_self hw',
      elongate_weight, elongate_parent, elongate_pos, elongate_pos,
      ite_eq_left (T.self_mem_descendants v), ite_eq_right (T.parent_notMem_descendants hv),
      ite_eq_left rfl]
    rw [show T.pos v + t • (T.pos v - T.pos (T.parent v)) - T.pos (T.parent v) = (1 + t) • d by
      rw [hd]; module, statVec_smul_right _ _ _ (by linarith : (0 : ℝ) < 1 + t), smul_smul]
    congr 2
    · rw [add_sub_add_right_eq_sub]
    · rw [mul_comm]
  rcases hW0.eq_or_lt with hW0 | hWpos
  · -- a leaf edge: the integrand vanishes
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    rw [edgeImbalance, intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall fun y hy => ?_), intervalIntegral.integral_zero]
    rw [Set.uIoc_of_le zero_le_one] at hy
    rw [hF t ht y hy.1, ← hW0, zero_smul, zero_add, ← zero_add (_ • d)]
    have h1t : 0 ≤ 1 + t := by linarith
    have hnn : 0 ≤ (1 + t) * (0 * y + (1 + t) * T.weight v * y ^ 2 / 2) := by
      rw [zero_mul, zero_add]
      exact mul_nonneg h1t (div_nonneg (mul_nonneg (mul_nonneg h1t hw.le) (sq_nonneg y))
        two_pos.le)
    exact statVec_add_smul_eq_zero i hd0 (by cases i <;> simp [statVec]) hnn
  · have hint : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable ((T.elongate v t).edgePointStatistic i v)
        MeasureTheory.volume 0 1 := fun t ht =>
      (T.elongate v t).intervalIntegrable_edgePointStatistic
        (T.elongate_hasPositiveEdges hT hv ht) (by rwa [elongate_root]) i
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := 0) (b := 1) (l := Filter.atTop) (f := fun _ => (0 : ℝ))
      (F := fun t y => (T.elongate v t).edgePointStatistic i v y) (fun _ => bound i)
      (by
        filter_upwards [Filter.eventually_ge_atTop 0] with t ht
        rw [Set.uIoc_of_le zero_le_one]
        exact (hint t ht).1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun y _ => by
        have := eval_mem_Icc i ((T.elongate v t).subdivisionCentroid v y)
          ((T.elongate v t).subdivisionPoint_mem_line v y)
        rw [← edgePointStatistic] at this
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]
        exact this.2)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun y hy => by
        rw [Set.uIoc_of_le zero_le_one] at hy
        have hτ : Filter.Tendsto (fun t : ℝ => (1 + t) * (T.subtreeWeight v * y +
            (1 + t) * T.weight v * y ^ 2 / 2) / T.subtreeWeight v) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop_mono' Filter.atTop ?_
            ((Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id).atTop_mul_const
              hy.1)
          filter_upwards [Filter.eventually_ge_atTop 0] with t ht
          rw [le_div_iff₀ hWpos]
          have : 0 ≤ (1 + t) * ((1 + t) * T.weight v * y ^ 2 / 2) := by
            have := sq_nonneg y; positivity
          simp only [id]
          nlinarith
        refine ((tendsto_statVec_add_smul_atTop i hd0 (T.subtreeCentroid v - T.pos v)).comp
          hτ).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 0] with t ht
        rw [Function.comp_apply, hF t ht y hy.1, ← statVec_smul_left i d _ hWpos, smul_add,
          smul_smul, mul_div_cancel₀ _ hWpos.ne'])
    simpa [edgeImbalance] using h

/-- **Sensitivity to linearity.** For a rooted 3D tree whose edges have positive weights and
positive lengths, a vertex $v \ne \rho$, a weighting $\varpi \in \{w, \ell\}$ and a statistic
$i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$, the index
$\widetilde{I}^{\varpi}(\mathsf{T}_t)$ tends to $0$ as $t \to \infty$, where $\mathsf{T}_t$ is the
tree in which every vertex $u$ of $\mathsf{T}_v$ is moved to $u + t\,(v - p(v))$ and the weight of
$e_v$ is multiplied by $1 + t$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.11, Theorem 4.6)][kersting2023measuring]. -/
theorem tendsto_imbalanceIndex_elongate (hT : T.HasPositiveEdges) {v : V} (hv : v ≠ T.root)
    (ϖ : Weighting) (i : NodeStatistic) :
    Filter.Tendsto (fun t => (T.elongate v t).imbalanceIndex ϖ i) Filter.atTop (nhds 0) := by
  have hmem : v ∈ univ.erase T.root := Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩
  set R := ∑ u ∈ (univ.erase T.root).erase v, T.edgeWeighting ϖ u with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun u hu =>
    (T.edgeWeighting_pos hT (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1 ϖ).le
  have hϖ := T.edgeWeighting_pos hT hv ϖ
  have hB : 0 ≤ bound i := by
    cases i <;> simp only [bound] <;> linarith [Real.pi_pos]
  -- the upper bound
  have hupper : ∀ t : ℝ, 0 ≤ t → (T.elongate v t).imbalanceIndex ϖ i ≤
      (T.elongate v t).edgeImbalance i v + R * bound i / ((1 + t) * T.edgeWeighting ϖ v + R) := by
    intro t ht
    have hT' := T.elongate_hasPositiveEdges hT hv ht
    have hD : (∑ u ∈ univ.erase T.root, (T.elongate v t).edgeWeighting ϖ u) =
        (1 + t) * T.edgeWeighting ϖ v + R := by
      rw [← Finset.add_sum_erase _ _ hmem, T.elongate_edgeWeighting_self hv ht, hR]
      congr 1
      exact Finset.sum_congr rfl fun u hu =>
        T.elongate_edgeWeighting_of_ne (Finset.mem_erase.1 hu).1 t ϖ
    have hDpos : 0 < (1 + t) * T.edgeWeighting ϖ v + R := by
      have : 0 < (1 + t) * T.edgeWeighting ϖ v := mul_pos (by linarith) hϖ
      linarith
    have hrest : ∑ u ∈ (univ.erase T.root).erase v, (T.elongate v t).edgeWeighting ϖ u *
        (T.elongate v t).edgeImbalance i u ≤ R * bound i := by
      rw [hR, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => ?_
      obtain ⟨huv, hu'⟩ := Finset.mem_erase.1 hu
      have hur := (Finset.mem_erase.1 hu').1
      rw [T.elongate_edgeWeighting_of_ne huv t ϖ]
      exact mul_le_mul_of_nonneg_left
        ((T.elongate v t).edgeImbalance_le_bound hT' (by rwa [elongate_root]) i)
        (T.edgeWeighting_pos hT hur ϖ).le
    have hN : (∑ u ∈ univ.erase T.root, (T.elongate v t).edgeWeighting ϖ u *
        (T.elongate v t).edgeImbalance i u) ≤
        (1 + t) * T.edgeWeighting ϖ v * (T.elongate v t).edgeImbalance i v + R * bound i := by
      rw [← Finset.add_sum_erase _ _ hmem, T.elongate_edgeWeighting_self hv ht]
      linarith
    have hIv : 0 ≤ (T.elongate v t).edgeImbalance i v :=
      (T.elongate v t).edgeImbalance_nonneg hT' (by rwa [elongate_root]) i
    rw [imbalanceIndex, elongate_root, hD, div_le_iff₀ hDpos, add_mul, div_mul_cancel₀ _ hDpos.ne']
    have : (1 + t) * T.edgeWeighting ϖ v * (T.elongate v t).edgeImbalance i v ≤
        (T.elongate v t).edgeImbalance i v * ((1 + t) * T.edgeWeighting ϖ v + R) := by
      nlinarith
    linarith
  have hden : Filter.Tendsto (fun t : ℝ => (1 + t) * T.edgeWeighting ϖ v + R) Filter.atTop
      Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ R
      ((Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id).atTop_mul_const hϖ)
  have hlim := (T.tendsto_edgeImbalance_elongate hT hv i).add
    ((tendsto_const_nhds (x := R * bound i)).div_atTop hden)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    exact (T.elongate v t).imbalanceIndex_nonneg (T.elongate_hasPositiveEdges hT hv ht) ϖ i
  · filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    exact hupper t ht

end Elongate

section Subdivide

variable [DecidableEq V]

-- Following parents of the subdivided tree from `some u` reaches the root.
private lemma subdivide_reach {v : V} (u : V) :
    ∃ n, (fun o : Option V => match o with
      | none => some (T.parent v)
      | some u => if u = v then none else some (T.parent u))^[n] (some u) = some T.root := by
  obtain ⟨n, hn⟩ := T.exists_iterate_parent_eq_root u
  induction n using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : u = T.root
    · exact ⟨0, by rw [hu]; rfl⟩
    cases n with
    | zero => exact absurd hn hu
    | succ n =>
      rw [Function.iterate_succ_apply] at hn
      obtain ⟨m, hm⟩ := ih n (Nat.lt_succ_self n) (T.parent u) hn
      by_cases huv : u = v
      · refine ⟨m + 2, ?_⟩
        rw [Function.iterate_add_apply, show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
          Function.iterate_one]
        simp only [huv, ↓reduceIte]
        rw [huv] at hm
        exact hm
      · refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simp only [huv, ↓reduceIte]
        exact hm

/-- **Edge subdivision.** For a vertex $v \ne \rho$ of a rooted 3D tree and $x \in \mathbb{R}$, the
rooted 3D tree on the vertices of $\mathsf{T}$ and one new vertex $s$ (`none`) at the point
$s_x = v + x\,(p(v) - v)$, in which the edge $e_v = (p(v), v)$ is replaced by the edge $(p(v), s)$
of weight $(1 - x)\,w(e_v)$ and the edge $(s, v)$ of weight $x\,w(e_v)$; all other parents,
positions and weights are those of $\mathsf{T}$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2, Definition 3.8)][kersting2023measuring]. -/
noncomputable def subdivide {v : V} (hv : v ≠ T.root) (x : ℝ) : RootedTree3D (Option V) where
  root := some T.root
  parent o := match o with
    | none => some (T.parent v)
    | some u => if u = v then none else some (T.parent u)
  parent_root := by simp [T.parent_root, Ne.symm hv]
  exists_iterate_parent_eq_root o := by
    cases o with
    | none =>
        obtain ⟨m, hm⟩ := T.subdivide_reach (v := v) (T.parent v)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
    | some u => exact T.subdivide_reach u
  pos o := match o with
    | none => T.subdivisionPoint v x
    | some u => T.pos u
  weight o := match o with
    | none => (1 - x) * T.weight v
    | some u => if u = v then x * T.weight v else T.weight u

variable {v : V} (hv : v ≠ T.root) (x : ℝ)

-- Unfold `subdivide`.
@[simp] theorem subdivide_root : (T.subdivide hv x).root = some T.root := by
  simp only [subdivide]

-- Unfold `subdivide`.
@[simp] theorem subdivide_parent_none : (T.subdivide hv x).parent none = some (T.parent v) := by
  simp only [subdivide]

-- Unfold `subdivide`.
theorem subdivide_parent_some (u : V) : (T.subdivide hv x).parent (some u) =
    if u = v then none else some (T.parent u) := by
  simp only [subdivide]

-- Unfold `subdivide`.
@[simp] theorem subdivide_pos_none : (T.subdivide hv x).pos none = T.subdivisionPoint v x := by
  simp only [subdivide]

-- Unfold `subdivide`.
@[simp] theorem subdivide_pos_some (u : V) : (T.subdivide hv x).pos (some u) = T.pos u := by
  simp only [subdivide]

-- Unfold `subdivide`.
@[simp] theorem subdivide_weight_none : (T.subdivide hv x).weight none = (1 - x) * T.weight v := by
  simp only [subdivide]

-- Unfold `subdivide`.
theorem subdivide_weight_some (u : V) : (T.subdivide hv x).weight (some u) =
    if u = v then x * T.weight v else T.weight u := by
  simp only [subdivide]

-- The ancestor relation of the subdivided tree.
private def subdivideAnc (v : V) : Option V → Option V → Prop
  | some a, some b => ∃ n, T.parent^[n] b = a
  | none, some b => ∃ n, T.parent^[n] b = v
  | some a, none => ∃ n, T.parent^[n] (T.parent v) = a
  | none, none => True

private lemma subdivide_exists_iterate_iff (a b : Option V) :
    (∃ n, (T.subdivide hv x).parent^[n] b = a) ↔ T.subdivideAnc v a b := by
  refine ((T.subdivide hv x).exists_iterate_iff_of_step (T.subdivideAnc v) ?_ ?_ a b).symm
  · intro a
    rw [subdivide_root]
    cases a with
    | none =>
        simp only [subdivideAnc, reduceCtorEq, iff_false]
        rintro ⟨n, hn⟩
        rw [iterate_parent_root] at hn
        exact hv hn.symm
    | some a =>
        simp only [subdivideAnc, Option.some.injEq]
        exact ⟨fun ⟨n, hn⟩ => by rw [iterate_parent_root] at hn; exact hn.symm,
          fun h => ⟨0, h.symm⟩⟩
  · intro a b hb
    rw [subdivide_root] at hb
    cases b with
    | none =>
        rw [subdivide_parent_none]
        cases a with
        | none => simp [subdivideAnc]
        | some a => simp [subdivideAnc]
    | some b =>
        have hb' : b ≠ T.root := fun h => hb (by rw [h])
        rw [subdivide_parent_some]
        by_cases hbv : b = v
        · subst hbv
          cases a with
          | none =>
              simp only [subdivideAnc, ↓reduceIte, reduceCtorEq, false_or, iff_true]
              exact ⟨0, rfl⟩
          | some a =>
              simp only [subdivideAnc, ↓reduceIte, Option.some.injEq]
              rw [T.exists_iterate_iff_step a b]
        · cases a with
          | none =>
              simp only [subdivideAnc, hbv, ↓reduceIte, reduceCtorEq, false_or]
              rw [T.exists_iterate_iff_step v b, or_iff_right (Ne.symm hbv)]
          | some a =>
              simp only [subdivideAnc, hbv, ↓reduceIte, Option.some.injEq]
              rw [T.exists_iterate_iff_step a b]

variable [Fintype V]

include hv in
private lemma parent_mem_descendants_iff {a : V} :
    T.parent v ∈ T.descendants a ↔ v ∈ (T.descendants a).erase a := by
  refine ⟨fun h => Finset.mem_erase.2 ⟨fun hva => ?_, T.mem_descendants_of_parent_mem h⟩,
    fun h => T.parent_mem_descendants (Finset.mem_erase.1 h).2 (Finset.mem_erase.1 h).1⟩
  subst hva
  exact T.parent_notMem_descendants hv h

private lemma subdivide_mem_descendants_some {o : Option V} {a : V} :
    o ∈ (T.subdivide hv x).descendants (some a) ↔ T.subdivideAnc v (some a) o := by
  rw [mem_descendants, subdivide_exists_iterate_iff]

private lemma subdivide_mem_descendants_none {o : Option V} :
    o ∈ (T.subdivide hv x).descendants none ↔ T.subdivideAnc v none o := by
  rw [mem_descendants, subdivide_exists_iterate_iff]

private lemma subdivide_erase_descendants_some (a : V) :
    ((T.subdivide hv x).descendants (some a)).erase (some a) =
      if T.parent v ∈ T.descendants a then Finset.insertNone ((T.descendants a).erase a)
      else ((T.descendants a).erase a).map Function.Embedding.some := by
  ext o
  rw [Finset.mem_erase, T.subdivide_mem_descendants_some hv x]
  cases o with
  | none =>
      simp only [subdivideAnc, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      rw [← T.mem_descendants]
      split_ifs with h
      · simp [h]
      · simp [h]
  | some b =>
      simp only [subdivideAnc, ne_eq, Option.some.injEq]
      rw [← T.mem_descendants]
      split_ifs
      · simp [Finset.mem_erase]
      · simp [Finset.mem_erase]

private lemma subdivide_erase_descendants_none :
    ((T.subdivide hv x).descendants none).erase none =
      (T.descendants v).map Function.Embedding.some := by
  ext o
  rw [Finset.mem_erase, T.subdivide_mem_descendants_none hv x]
  cases o with
  | none => simp
  | some b =>
      simp only [subdivideAnc, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      rw [← T.mem_descendants]
      simp

private lemma subdivide_univ_erase_root :
    (univ : Finset (Option V)).erase (some T.root) = Finset.insertNone (univ.erase T.root) := by
  ext o
  cases o with
  | none => simp
  | some b => simp

omit [DecidableEq V] [Fintype V] in
-- The two halves of a subdivided edge carry the edge's weight and weighted midpoint.
private lemma subdivide_midpoints :
    ((1 - x) * T.weight v) • midpoint ℝ (T.pos (T.parent v)) (T.subdivisionPoint v x) +
        (x * T.weight v) • midpoint ℝ (T.subdivisionPoint v x) (T.pos v) =
      T.weight v • midpoint ℝ (T.pos (T.parent v)) (T.pos v) := by
  rw [subdivisionPoint, AffineMap.lineMap_apply_module', midpoint_eq_smul_add, midpoint_eq_smul_add,
    midpoint_eq_smul_add, invOf_eq_inv]
  module

-- Sums over the edges below `some a` in the subdivided tree.
private lemma subdivide_sum_some {M : Type*} [AddCommMonoid M] (a : V) (F : Option V → M) :
    ∑ o ∈ ((T.subdivide hv x).descendants (some a)).erase (some a), F o =
      (if T.parent v ∈ T.descendants a then F none else 0) +
        ∑ b ∈ (T.descendants a).erase a, F (some b) := by
  rw [T.subdivide_erase_descendants_some hv x]
  split_ifs
  · rw [Finset.sum_insertNone]
  · rw [Finset.sum_map, zero_add]
    rfl

private lemma subdivide_subtreeWeight_some (a : V) :
    (T.subdivide hv x).subtreeWeight (some a) = T.subtreeWeight a := by
  rw [subtreeWeight, T.subdivide_sum_some hv x, subtreeWeight]
  simp only [subdivide_weight_none, subdivide_weight_some]
  split_ifs with h
  · have hv' := (T.parent_mem_descendants_iff hv).1 h
    rw [← Finset.add_sum_erase _ _ hv', ← Finset.add_sum_erase _ _ hv', ite_eq_left rfl,
      Finset.sum_congr rfl fun b hb => ite_eq_right (Finset.mem_erase.1 hb).1]
    ring
  · rw [zero_add]
    refine Finset.sum_congr rfl fun b hb => ite_eq_right fun hbv => h ?_
    rw [hbv] at hb
    exact (T.parent_mem_descendants_iff hv).2 hb

private lemma subdivide_moment_some (a : V) :
    ∑ o ∈ ((T.subdivide hv x).descendants (some a)).erase (some a),
        (T.subdivide hv x).weight o •
          midpoint ℝ ((T.subdivide hv x).pos ((T.subdivide hv x).parent o))
            ((T.subdivide hv x).pos o) =
      ∑ b ∈ (T.descendants a).erase a, T.weight b • midpoint ℝ (T.pos (T.parent b)) (T.pos b) := by
  rw [T.subdivide_sum_some hv x]
  simp only [subdivide_weight_none, subdivide_weight_some, subdivide_parent_none,
    subdivide_parent_some, subdivide_pos_none, subdivide_pos_some]
  have hrest : ∀ b ∈ (T.descendants a).erase a, b ≠ v →
      (if b = v then x * T.weight v else T.weight b) •
          midpoint ℝ ((T.subdivide hv x).pos (if b = v then none else some (T.parent b)))
            (T.pos b) =
        T.weight b • midpoint ℝ (T.pos (T.parent b)) (T.pos b) := fun b _ hbv => by
    rw [ite_eq_right hbv, ite_eq_right hbv, subdivide_pos_some]
  split_ifs with h
  · have hv' := (T.parent_mem_descendants_iff hv).1 h
    rw [← Finset.add_sum_erase _ _ hv', ← Finset.add_sum_erase _ _ hv', ite_eq_left rfl,
      ite_eq_left rfl, subdivide_pos_none, ← add_assoc, subdivide_midpoints,
      Finset.sum_congr rfl fun b hb => hrest b (Finset.mem_erase.1 hb).2 (Finset.mem_erase.1 hb).1]
  · rw [zero_add]
    refine Finset.sum_congr rfl fun b hb => hrest b hb fun hbv => h ?_
    rw [hbv] at hb
    exact (T.parent_mem_descendants_iff hv).2 hb

private lemma subdivide_subtreeCentroid_some (a : V) :
    (T.subdivide hv x).subtreeCentroid (some a) = T.subtreeCentroid a := by
  by_cases h : T.subtreeWeight a = 0
  · rw [subtreeCentroid_of_eq_zero _ (by rw [subdivide_subtreeWeight_some, h]),
      T.subtreeCentroid_of_eq_zero h, subdivide_pos_some]
  · rw [subtreeCentroid_of_ne_zero _ (by rwa [subdivide_subtreeWeight_some]),
      T.subtreeCentroid_of_ne_zero h, subdivide_subtreeWeight_some, subdivide_moment_some]

/-- **Pending subtree at an edge subdivision point.** For a rooted 3D tree whose edges have positive
weights, a vertex $v \ne \rho$ and $x \in \mathbb{R}$, in the tree obtained by subdividing $e_v$
with the new vertex $s$ at $s_x = v + x\,(p(v) - v)$, the pending subtree $\mathsf{T}_s$ has weight
$w(\mathsf{T}_s) = w(\mathsf{T}_v) + x\,w(e_v)$ and centroid
$\mathcal{C}(\mathsf{T}_s) = \frac{w(\mathsf{T}_v)\,\mathcal{C}(\mathsf{T}_v) + x\,w(e_v)\,\frac12
(s_x + v)}{w(\mathsf{T}_v) + x\,w(e_v)}$ when this weight is nonzero ($s_x$ itself when it is
$0$).

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Corollary 4.9)][kersting2023measuring]. -/
theorem subdivide_subtreeWeight_subtreeCentroid_none (hw : ∀ u, u ≠ T.root → 0 < T.weight u) :
    (T.subdivide hv x).subtreeWeight none = T.subtreeWeight v + x * T.weight v ∧
      (T.subdivide hv x).subtreeCentroid none = T.subdivisionCentroid v x := by
  have hW : (T.subdivide hv x).subtreeWeight none = T.subtreeWeight v + x * T.weight v := by
    rw [subtreeWeight, T.subdivide_erase_descendants_none hv x, Finset.sum_map,
      ← Finset.add_sum_erase _ _ (T.self_mem_descendants v), subtreeWeight]
    simp only [Function.Embedding.some_apply, subdivide_weight_some, ↓reduceIte]
    rw [add_comm, Finset.sum_congr rfl fun b hb => ite_eq_right (Finset.mem_erase.1 hb).1]
  refine ⟨hW, ?_⟩
  by_cases h : T.subtreeWeight v + x * T.weight v = 0
  · rw [subtreeCentroid_of_eq_zero _ (by rw [hW, h]), subdivisionCentroid, ite_eq_left h,
      subdivide_pos_none]
  · rw [subtreeCentroid_of_ne_zero _ (by rwa [hW]), subdivisionCentroid, ite_eq_right h, hW,
      T.subdivide_erase_descendants_none hv x, Finset.sum_map,
      ← Finset.add_sum_erase _ _ (T.self_mem_descendants v),
      T.subtreeWeight_smul_subtreeCentroid hw]
    simp only [Function.Embedding.some_apply, subdivide_weight_some, subdivide_parent_some,
      ↓reduceIte, subdivide_pos_none, subdivide_pos_some]
    rw [Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_right (Finset.mem_erase.1 hb).1, ite_eq_right (Finset.mem_erase.1 hb).1,
        subdivide_pos_some]]
    congr 1
    exact add_comm _ _

omit [Fintype V] in
-- Changing the reference edge to another one along the same line, in the same direction, changes
-- no statistic.
private lemma eval_eq_of_ref {i : NodeStatistic} {p v p' v' pt : E3} (c : E3) (hpv : p ≠ v)
    (hpv' : p' ≠ v') (hpt : pt ∈ line[ℝ, p, v]) (hpt' : pt ∈ line[ℝ, p', v']) {r : ℝ}
    (hr : 0 < r) (hdir : v' - p' = r • (v - p)) : i.eval p' v' pt c = i.eval p v pt c := by
  rw [NodeStatistic.eval_eq_statVec i c hpv' hpt', NodeStatistic.eval_eq_statVec i c hpv hpt, hdir,
    NodeStatistic.statVec_smul_right _ _ _ hr]

omit [DecidableEq V] [Fintype V] in
private lemma subdivisionPoint_sub_parent :
    T.subdivisionPoint v x - T.pos (T.parent v) = (1 - x) • (T.pos v - T.pos (T.parent v)) := by
  rw [subdivisionPoint, AffineMap.lineMap_apply_module']
  module

omit [DecidableEq V] [Fintype V] in
private lemma sub_subdivisionPoint :
    T.pos v - T.subdivisionPoint v x = x • (T.pos v - T.pos (T.parent v)) := by
  rw [subdivisionPoint, AffineMap.lineMap_apply_module']
  module

omit [DecidableEq V] [Fintype V] in
include hv in
private lemma subdivisionPoint_ne_pos (hT : T.HasPositiveEdges) (hx : x ≠ 0) :
    T.subdivisionPoint v x ≠ T.pos v := by
  intro h
  have := T.sub_subdivisionPoint (v := v) x
  rw [h, sub_self] at this
  exact (hT v hv).2 (sub_eq_zero.1 ((smul_eq_zero_iff_right hx).1 this.symm)).symm

omit [DecidableEq V] [Fintype V] in
include hv in
private lemma parent_ne_subdivisionPoint (hT : T.HasPositiveEdges) (hx : x ≠ 1) :
    T.pos (T.parent v) ≠ T.subdivisionPoint v x := by
  intro h
  have := T.subdivisionPoint_sub_parent (v := v) x
  rw [← h, sub_self] at this
  exact (hT v hv).2 (sub_eq_zero.1 ((smul_eq_zero_iff_right (sub_ne_zero.2 (Ne.symm hx))).1
    this.symm)).symm

omit [Fintype V] in
private lemma subdivide_hasPositiveEdges (hT : T.HasPositiveEdges) (hx : x ∈ Set.Ioo 0 1) :
    (T.subdivide hv x).HasPositiveEdges := by
  intro o ho
  rw [subdivide_root] at ho
  cases o with
  | none =>
      rw [subdivide_weight_none, subdivide_parent_none, subdivide_pos_some, subdivide_pos_none]
      exact ⟨mul_pos (by linarith [hx.2]) (hT v hv).1, T.parent_ne_subdivisionPoint hv x hT hx.2.ne⟩
  | some u =>
      have hu : u ≠ T.root := fun h => ho (by rw [h])
      rw [subdivide_weight_some, subdivide_parent_some, subdivide_pos_some]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, subdivide_pos_none]
        exact ⟨mul_pos hx.1 (hT u hu).1, T.subdivisionPoint_ne_pos hv x hT hx.1.ne'⟩
      · simp only [huv, ↓reduceIte, subdivide_pos_some]
        exact hT u hu

/-- **Statistic at a subdivision point.** For a rooted 3D tree whose edges have positive weights
and positive lengths, a vertex $v \ne \rho$ and $0 < x < 1$, the value
$i_{\mathsf{T},e_v}(s_x)$ of each statistic $i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$ at
the subdivision point $s_x = v + x\,(p(v) - v)$ of the edge $e_v$ equals the node statistic $i(s)$
of the new vertex $s$ at $s_x$ in the tree obtained by subdividing $e_v$ at $s_x$, taken with
respect to its incoming edge $(p(v), s)$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 4.1, Corollary 4.9)][kersting2023measuring]. -/
theorem subdivide_nodeStatistic_none (hT : T.HasPositiveEdges) (hx : x ∈ Set.Ioo 0 1)
    (i : NodeStatistic) :
    (T.subdivide hv x).nodeStatistic i none = T.edgePointStatistic i v x := by
  rw [nodeStatistic, edgePointStatistic, subdivide_parent_none, subdivide_pos_some,
    subdivide_pos_none, (T.subdivide_subtreeWeight_subtreeCentroid_none hv x
      fun u hu => (hT u hu).1).2]
  exact eval_eq_of_ref _ (hT v hv).2 (T.parent_ne_subdivisionPoint hv x hT hx.2.ne)
    (T.subdivisionPoint_mem_line v x) (right_mem_affineSpan_pair _ _ _) (by linarith [hx.2])
    (T.subdivisionPoint_sub_parent (v := v) x)

-- Along the lower half `(s, v)` of the subdivided edge the statistic is that of `e_v` at `x y`.
private lemma subdivide_edgePointStatistic_some (hT : T.HasPositiveEdges) (hx : x ∈ Set.Ioo 0 1)
    (i : NodeStatistic) (y : ℝ) :
    (T.subdivide hv x).edgePointStatistic i (some v) y = T.edgePointStatistic i v (x * y) := by
  have hpt : (T.subdivide hv x).subdivisionPoint (some v) y = T.subdivisionPoint v (x * y) := by
    simp only [subdivisionPoint, subdivide_parent_some, ↓reduceIte, subdivide_pos_none,
      subdivide_pos_some, AffineMap.lineMap_apply_module']
    module
  have hc : (T.subdivide hv x).subdivisionCentroid (some v) y =
      T.subdivisionCentroid v (x * y) := by
    simp only [subdivisionCentroid, T.subdivide_subtreeWeight_some hv x,
      T.subdivide_subtreeCentroid_some hv x, subdivide_weight_some, ↓reduceIte, hpt,
      subdivide_pos_some, show y * (x * T.weight v) = x * y * T.weight v by ring]
  rw [edgePointStatistic, edgePointStatistic, subdivide_parent_some, ite_eq_left rfl,
    subdivide_pos_none, subdivide_pos_some, hpt, hc]
  refine eval_eq_of_ref _ (hT v hv).2 (T.subdivisionPoint_ne_pos hv x hT hx.1.ne')
    (T.subdivisionPoint_mem_line v _) ?_ hx.1 (T.sub_subdivisionPoint (v := v) x)
  rw [← hpt]
  have := (T.subdivide hv x).subdivisionPoint_mem_line (some v) y
  rwa [subdivide_parent_some, ite_eq_left rfl, subdivide_pos_none, subdivide_pos_some] at this

-- Along the upper half `(p(v), s)` it is that of `e_v` at `x + (1 - x) y`.
private lemma subdivide_edgePointStatistic_none (hT : T.HasPositiveEdges) (hx : x ∈ Set.Ioo 0 1)
    (i : NodeStatistic) {y : ℝ} (hy : 0 ≤ y) :
    (T.subdivide hv x).edgePointStatistic i none y =
      T.edgePointStatistic i v (x + (1 - x) * y) := by
  have hw := (hT v hv).1
  have hW0 : 0 ≤ T.subtreeWeight v := T.subtreeWeight_nonneg (fun u hu => (hT u hu).1) v
  obtain ⟨hWn, hCn⟩ := T.subdivide_subtreeWeight_subtreeCentroid_none hv x fun u hu => (hT u hu).1
  have hpt :
      (T.subdivide hv x).subdivisionPoint none y = T.subdivisionPoint v (x + (1 - x) * y) := by
    simp only [subdivisionPoint, subdivide_parent_none, subdivide_pos_none, subdivide_pos_some,
      AffineMap.lineMap_apply_module']
    module
  have hA : 0 < T.subtreeWeight v + x * T.weight v := by nlinarith [hx.1]
  have hA' : 0 < T.subtreeWeight v + (x + (1 - x) * y) * T.weight v := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx.2.le) hy]
  have hc : (T.subdivide hv x).subdivisionCentroid none y =
      T.subdivisionCentroid v (x + (1 - x) * y) := by
    have hden : (T.subdivide hv x).subtreeWeight none + y * (T.subdivide hv x).weight none =
        T.subtreeWeight v + (x + (1 - x) * y) * T.weight v := by
      rw [hWn, subdivide_weight_none]; ring
    rw [subdivisionCentroid, subdivisionCentroid, ite_eq_right (by rw [hden]; exact hA'.ne'),
      ite_eq_right hA'.ne', hden, hpt, hCn, subdivisionCentroid, ite_eq_right hA.ne',
      hWn, smul_inv_smul₀ hA.ne', subdivide_pos_none, subdivide_weight_none]
    congr 1
    rw [add_assoc]
    congr 1
    simp only [subdivisionPoint, AffineMap.lineMap_apply_module', midpoint_eq_smul_add,
      invOf_eq_inv]
    module
  rw [edgePointStatistic, edgePointStatistic, subdivide_parent_none, subdivide_pos_some,
    subdivide_pos_none, hpt, hc]
  refine eval_eq_of_ref _ (hT v hv).2 (T.parent_ne_subdivisionPoint hv x hT hx.2.ne)
    (T.subdivisionPoint_mem_line v _) ?_ (by linarith [hx.2])
    (T.subdivisionPoint_sub_parent (v := v) x)
  rw [← hpt]
  have := (T.subdivide hv x).subdivisionPoint_mem_line none y
  rwa [subdivide_parent_none, subdivide_pos_none, subdivide_pos_some] at this

/-- **Robustness to edge subdivision.** For a rooted 3D tree whose edges have positive weights and
positive lengths, a vertex $v \ne \rho$ and $0 < x < 1$, subdividing the edge $e_v$ at
$s_x = v + x\,(p(v) - v)$, into the edges $(p(v), s)$ of weight $(1 - x)\,w(e_v)$ and $(s, v)$ of
weight $x\,w(e_v)$, leaves each of the eight 3D imbalance indices unchanged.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.8, Theorem 4.6)][kersting2023measuring]. -/
theorem imbalanceIndex_subdivide (hT : T.HasPositiveEdges) (hx : x ∈ Set.Ioo 0 1)
    (ϖ : Weighting) (i : NodeStatistic) :
    (T.subdivide hv x).imbalanceIndex ϖ i = T.imbalanceIndex ϖ i := by
  have hmem : v ∈ univ.erase T.root := Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.2 hx.2.ne'
  -- the factors of the two halves
  have hfac_some : (T.subdivide hv x).edgeWeighting ϖ (some v) = x * T.edgeWeighting ϖ v := by
    cases ϖ with
    | weight => simp only [edgeWeighting, subdivide_weight_some, ↓reduceIte]
    | length =>
        simp only [edgeWeighting, edgeLength, subdivide_parent_some, ↓reduceIte, subdivide_pos_none,
          subdivide_pos_some, subdivisionPoint, dist_lineMap_left, Real.norm_eq_abs,
          abs_of_pos hx.1, dist_comm (T.pos v)]
  have hfac_none : (T.subdivide hv x).edgeWeighting ϖ none = (1 - x) * T.edgeWeighting ϖ v := by
    cases ϖ with
    | weight => simp only [edgeWeighting, subdivide_weight_none]
    | length =>
        simp only [edgeWeighting, edgeLength, subdivide_parent_none, subdivide_pos_none,
          subdivide_pos_some, subdivisionPoint, dist_right_lineMap, Real.norm_eq_abs,
          abs_of_pos (sub_pos.2 hx.2), dist_comm (T.pos v)]
  have hfac : ∀ u, u ≠ v → (T.subdivide hv x).edgeWeighting ϖ (some u) = T.edgeWeighting ϖ u := by
    intro u huv
    cases ϖ with
    | weight => simp only [edgeWeighting, subdivide_weight_some, huv, ↓reduceIte]
    | length =>
        simp only [edgeWeighting, edgeLength, subdivide_parent_some, huv, ↓reduceIte,
          subdivide_pos_some]
  have hedge : ∀ u, u ≠ v → (T.subdivide hv x).edgeImbalance i (some u) = T.edgeImbalance i u := by
    intro u huv
    refine T.edgeImbalance_congr (T.subdivide hv x) ?_ (subdivide_pos_some _ _ _ _)
      (by rw [subdivide_weight_some, ite_eq_right huv]) (T.subdivide_subtreeWeight_some hv x u)
      (T.subdivide_subtreeCentroid_some hv x u) i
    rw [subdivide_parent_some, ite_eq_right huv, subdivide_pos_some]
  -- the two halves together give the original edge
  have hint := T.intervalIntegrable_edgePointStatistic hT hv i
  have hhalves : (T.subdivide hv x).edgeWeighting ϖ (some v) *
        (T.subdivide hv x).edgeImbalance i (some v) +
      (T.subdivide hv x).edgeWeighting ϖ none * (T.subdivide hv x).edgeImbalance i none =
      T.edgeWeighting ϖ v * T.edgeImbalance i v := by
    have h1 : (T.subdivide hv x).edgeImbalance i (some v) =
        x⁻¹ * ∫ y in (0 : ℝ)..x, T.edgePointStatistic i v y := by
      rw [edgeImbalance, intervalIntegral.integral_congr fun y _ =>
        T.subdivide_edgePointStatistic_some hv x hT hx i y]
      rw [intervalIntegral.integral_comp_mul_left (fun y => T.edgePointStatistic i v y) hx0,
        mul_zero, mul_one]
      rfl
    have h2 : (T.subdivide hv x).edgeImbalance i none =
        (1 - x)⁻¹ * ∫ y in x..1, T.edgePointStatistic i v y := by
      have hcongr : Set.EqOn ((T.subdivide hv x).edgePointStatistic i none)
          (fun y => T.edgePointStatistic i v (x + (1 - x) * y)) (Set.uIcc 0 1) := by
        intro y hy
        rw [Set.uIcc_of_le zero_le_one] at hy
        exact T.subdivide_edgePointStatistic_none hv x hT hx i hy.1
      rw [edgeImbalance, intervalIntegral.integral_congr hcongr]
      have := intervalIntegral.integral_comp_mul_add (fun y => T.edgePointStatistic i v y) hx1 x
        (a := 0) (b := 1)
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun y _ => by rw [add_comm]
    have hs1 : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl hx.2.le
    have hs2 : Set.uIcc x 1 ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hx.2.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc hx.1.le le_rfl
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hs1)
      (hint.mono_set hs2)
    rw [hfac_some, hfac_none, h1, h2, edgeImbalance, ← hsplit]
    field_simp
  have hweights : (T.subdivide hv x).edgeWeighting ϖ (some v) +
      (T.subdivide hv x).edgeWeighting ϖ none = T.edgeWeighting ϖ v := by
    rw [hfac_some, hfac_none]; ring
  rw [imbalanceIndex, imbalanceIndex, subdivide_root, T.subdivide_univ_erase_root,
    Finset.sum_insertNone, Finset.sum_insertNone, ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase (univ.erase T.root) _ hmem,
    ← Finset.add_sum_erase (univ.erase T.root) _ hmem]
  rw [Finset.sum_congr rfl fun u hu => by rw [hfac u (Finset.mem_erase.1 hu).1,
      hedge u (Finset.mem_erase.1 hu).1],
    Finset.sum_congr rfl fun u hu => hfac u (Finset.mem_erase.1 hu).1]
  rw [← add_assoc, add_comm ((T.subdivide hv x).edgeWeighting ϖ none * _), hhalves, ← add_assoc,
    add_comm ((T.subdivide hv x).edgeWeighting ϖ none), hweights]

end Subdivide

section Replace

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
-- Two ancestors of one vertex are comparable.
private lemma mem_descendants_or_mem_descendants {a b c : V} (ha : c ∈ T.descendants a)
    (hb : c ∈ T.descendants b) : a ∈ T.descendants b ∨ b ∈ T.descendants a := by
  obtain ⟨m, hm⟩ := T.mem_descendants.1 ha
  obtain ⟨n, hn⟩ := T.mem_descendants.1 hb
  rcases le_total m n with h | h
  · left
    refine T.mem_descendants.2 ⟨n - m, ?_⟩
    calc T.parent^[n - m] a = T.parent^[n - m] (T.parent^[m] c) := by rw [hm]
      _ = T.parent^[n - m + m] c := (Function.iterate_add_apply _ _ _ _).symm
      _ = b := by rw [Nat.sub_add_cancel h, hn]
  · right
    refine T.mem_descendants.2 ⟨m - n, ?_⟩
    calc T.parent^[m - n] b = T.parent^[m - n] (T.parent^[n] c) := by rw [hn]
      _ = T.parent^[m - n + n] c := (Function.iterate_add_apply _ _ _ _).symm
      _ = a := by rw [Nat.sub_add_cancel h, hm]

omit [DecidableEq V] in
private lemma mem_descendants_trans {a b c : V} (hab : b ∈ T.descendants a)
    (hbc : c ∈ T.descendants b) : c ∈ T.descendants a := by
  obtain ⟨m, hm⟩ := T.mem_descendants.1 hab
  obtain ⟨n, hn⟩ := T.mem_descendants.1 hbc
  exact T.mem_descendants.2 ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩

omit [DecidableEq V] in
private lemma eq_of_mem_descendants_of_mem_descendants {a b : V} (hab : b ∈ T.descendants a)
    (hba : a ∈ T.descendants b) : a = b := by
  obtain ⟨m, hm⟩ := T.mem_descendants.1 hab
  obtain ⟨n, hn⟩ := T.mem_descendants.1 hba
  have hloop : T.parent^[m + n] a = a := by rw [Function.iterate_add_apply, hn, hm]
  cases h : m + n with
  | zero =>
      obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      simpa using hn
  | succ k =>
      rw [h] at hloop
      have ha : a = T.root := T.eq_root_of_iterate_succ hloop
      rw [← hn, ha, iterate_parent_root]

-- Following parents inside a pending subtree.
private lemma pendingSubtree_reach (v : V) (u : {u // u ∈ T.descendants v}) :
    ∃ n, (fun a : {u // u ∈ T.descendants v} =>
      if h : a.1 = v then (⟨v, T.self_mem_descendants v⟩ : {u // u ∈ T.descendants v})
      else ⟨T.parent a.1, T.parent_mem_descendants a.2 h⟩)^[n] u =
        ⟨v, T.self_mem_descendants v⟩ := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨n, hn⟩ := T.mem_descendants.1 hu
  induction n generalizing u with
  | zero => exact ⟨0, Subtype.ext hn⟩
  | succ n ih =>
      by_cases huv : u = v
      · subst huv; exact ⟨0, rfl⟩
      · obtain ⟨m, hm⟩ := ih (T.parent u) (T.parent_mem_descendants hu huv)
          (by rwa [← Function.iterate_succ_apply])
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simp only [huv, ↓reduceDIte]
        exact hm

/-- **Pending subtree as a rooted 3D tree.** The pending subtree $\mathsf{T}_v$ of a rooted 3D tree
at a vertex $v$, as a rooted 3D tree on the vertices of $\mathsf{T}_v$: its root is $v$, and every
other vertex keeps its parent, position and incoming edge weight.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (§2.2)][kersting2023measuring]. -/
noncomputable def pendingSubtree (v : V) : RootedTree3D {u // u ∈ T.descendants v} where
  root := ⟨v, T.self_mem_descendants v⟩
  parent a := if h : a.1 = v then ⟨v, T.self_mem_descendants v⟩
    else ⟨T.parent a.1, T.parent_mem_descendants a.2 h⟩
  parent_root := by simp
  exists_iterate_parent_eq_root := T.pendingSubtree_reach v
  pos a := T.pos a.1
  weight a := T.weight a.1

variable (v : V)

-- Unfold `pendingSubtree`.
@[simp] theorem pendingSubtree_root :
    (T.pendingSubtree v).root = ⟨v, T.self_mem_descendants v⟩ := by
  simp only [pendingSubtree]

-- Unfold `pendingSubtree`.
theorem pendingSubtree_parent (a : {u // u ∈ T.descendants v}) :
    (T.pendingSubtree v).parent a = if h : a.1 = v then ⟨v, T.self_mem_descendants v⟩
      else ⟨T.parent a.1, T.parent_mem_descendants a.2 h⟩ := by
  simp only [pendingSubtree]

-- Unfold `pendingSubtree`.
@[simp] theorem pendingSubtree_pos (a : {u // u ∈ T.descendants v}) :
    (T.pendingSubtree v).pos a = T.pos a.1 := by
  simp only [pendingSubtree]

-- Unfold `pendingSubtree`.
@[simp] theorem pendingSubtree_weight (a : {u // u ∈ T.descendants v}) :
    (T.pendingSubtree v).weight a = T.weight a.1 := by
  simp only [pendingSubtree]

private lemma pendingSubtree_exists_iterate_iff (a b : {u // u ∈ T.descendants v}) :
    (∃ n, (T.pendingSubtree v).parent^[n] b = a) ↔ ∃ n, T.parent^[n] b.1 = a.1 := by
  refine ((T.pendingSubtree v).exists_iterate_iff_of_step
    (fun a b => ∃ n, T.parent^[n] b.1 = a.1) ?_ ?_ a b).symm
  · intro a
    rw [pendingSubtree_root]
    constructor
    · intro h
      exact Subtype.ext
        (T.eq_of_mem_descendants_of_mem_descendants a.2 (T.mem_descendants.2 h)).symm
    · rintro rfl; exact ⟨0, rfl⟩
  · intro a b hb
    rw [pendingSubtree_root] at hb
    have hb' : b.1 ≠ v := fun h => hb (Subtype.ext h)
    rw [pendingSubtree_parent]
    simp only [hb', ↓reduceDIte]
    rw [T.exists_iterate_iff_step, Subtype.ext_iff]

private lemma pendingSubtree_erase_descendants_map (a : {u // u ∈ T.descendants v}) :
    (((T.pendingSubtree v).descendants a).erase a).map (Function.Embedding.subtype _) =
      (T.descendants a.1).erase a.1 := by
  ext b
  simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coe_subtype, mem_descendants,
    pendingSubtree_exists_iterate_iff]
  constructor
  · rintro ⟨b', ⟨hne, h⟩, rfl⟩
    exact ⟨fun h' => hne (Subtype.ext h'), h⟩
  · rintro ⟨hne, h⟩
    refine ⟨⟨b, T.mem_descendants_trans a.2 (T.mem_descendants.2 h)⟩, ⟨fun h' => hne ?_, h⟩, rfl⟩
    rw [← h']

private lemma pendingSubtree_sum {M : Type*} [AddCommMonoid M] (a : {u // u ∈ T.descendants v})
    (F : V → M) :
    ∑ b ∈ ((T.pendingSubtree v).descendants a).erase a, F b.1 =
      ∑ b ∈ (T.descendants a.1).erase a.1, F b := by
  rw [← T.pendingSubtree_erase_descendants_map v a, Finset.sum_map]
  rfl

private lemma pendingSubtree_subtreeWeight (a : {u // u ∈ T.descendants v}) :
    (T.pendingSubtree v).subtreeWeight a = T.subtreeWeight a.1 := by
  rw [subtreeWeight, subtreeWeight, ← T.pendingSubtree_sum v a]
  rfl

private lemma pendingSubtree_subtreeCentroid (a : {u // u ∈ T.descendants v}) :
    (T.pendingSubtree v).subtreeCentroid a = T.subtreeCentroid a.1 := by
  have hpar : ∀ b : {u // u ∈ T.descendants v}, b ∈ ((T.pendingSubtree v).descendants a).erase a →
      (T.pendingSubtree v).pos ((T.pendingSubtree v).parent b) = T.pos (T.parent b.1) := by
    intro b hb
    obtain ⟨hba, hb'⟩ := Finset.mem_erase.1 hb
    have hanc : b.1 ∈ T.descendants a.1 :=
      T.mem_descendants.2 ((T.pendingSubtree_exists_iterate_iff v a b).1
        ((T.pendingSubtree v).mem_descendants.1 hb'))
    have hbv : b.1 ≠ v := by
      intro h
      rw [h] at hanc
      exact hba (Subtype.ext (h.trans (T.eq_of_mem_descendants_of_mem_descendants hanc a.2).symm))
    rw [pendingSubtree_parent]
    simp only [hbv, ↓reduceDIte, pendingSubtree_pos]
  by_cases h : T.subtreeWeight a.1 = 0
  · rw [subtreeCentroid_of_eq_zero _ (by rw [pendingSubtree_subtreeWeight, h]),
      T.subtreeCentroid_of_eq_zero h, pendingSubtree_pos]
  · rw [subtreeCentroid_of_ne_zero _ (by rwa [pendingSubtree_subtreeWeight]),
      T.subtreeCentroid_of_ne_zero h, pendingSubtree_subtreeWeight,
      Finset.sum_congr rfl fun b hb => by rw [hpar b hb, pendingSubtree_pos, pendingSubtree_weight],
      T.pendingSubtree_sum v a (fun b => T.weight b • midpoint ℝ (T.pos (T.parent b)) (T.pos b))]

variable {v}

private lemma pendingSubtree_ne_root {a : {u // u ∈ T.descendants v}} (ha : a.1 ≠ v) :
    a ≠ (T.pendingSubtree v).root := by
  rw [pendingSubtree_root]
  exact fun h => ha (congrArg Subtype.val h)

private lemma pendingSubtree_edgeImbalance {a : {u // u ∈ T.descendants v}} (ha : a.1 ≠ v)
    (i : NodeStatistic) : (T.pendingSubtree v).edgeImbalance i a = T.edgeImbalance i a.1 :=
  T.edgeImbalance_congr (T.pendingSubtree v)
    (by rw [pendingSubtree_parent]; simp only [ha, ↓reduceDIte, pendingSubtree_pos])
    (pendingSubtree_pos _ _ _) (pendingSubtree_weight _ _ _) (T.pendingSubtree_subtreeWeight v a)
    (T.pendingSubtree_subtreeCentroid v a) i

private lemma pendingSubtree_edgeWeighting {a : {u // u ∈ T.descendants v}} (ha : a.1 ≠ v)
    (ϖ : Weighting) : (T.pendingSubtree v).edgeWeighting ϖ a = T.edgeWeighting ϖ a.1 := by
  cases ϖ with
  | weight => simp only [edgeWeighting, pendingSubtree_weight]
  | length =>
      simp only [edgeWeighting, edgeLength, pendingSubtree_parent, ha, ↓reduceDIte,
        pendingSubtree_pos]

-- Sums over the edges of the pending subtree as a tree of its own.
private lemma pendingSubtree_sum_edges {M : Type*} [AddCommMonoid M]
    (F : {u // u ∈ T.descendants v} → M) (G : V → M)
    (hFG : ∀ a : {u // u ∈ T.descendants v}, a.1 ≠ v → F a = G a.1) :
    ∑ a ∈ univ.erase (T.pendingSubtree v).root, F a = ∑ u ∈ (T.descendants v).erase v, G u := by
  have hmap : (univ.erase (T.pendingSubtree v).root).map (Function.Embedding.subtype _) =
      (T.descendants v).erase v := by
    ext u
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Function.Embedding.coe_subtype, pendingSubtree_root]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun h => ha (Subtype.ext h), a.2⟩
    · rintro ⟨hu, hmem⟩
      exact ⟨⟨u, hmem⟩, fun h => hu (congrArg Subtype.val h), rfl⟩
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun a ha => hFG a fun h => ?_
  exact (Finset.mem_erase.1 ha).1 (by rw [pendingSubtree_root]; exact Subtype.ext h)

-- The parent of a vertex outside the vertices strictly below `v` is again outside them.
theorem parent_notMem_erase_descendants {u : V} (hu : u ∉ (T.descendants v).erase v) :
    T.parent u ∉ (T.descendants v).erase v := by
  intro h
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
  have hu' : u ∈ T.descendants v := T.mem_descendants_of_parent_mem hmem
  by_cases huv : u = v
  · subst huv
    obtain ⟨n, hn⟩ := T.mem_descendants.1 hmem
    have hroot : u = T.root := T.eq_root_of_iterate_succ (by rwa [Function.iterate_succ_apply])
    rw [hroot, T.parent_root] at hne
    exact hne rfl
  · exact hu (Finset.mem_erase.2 ⟨huv, hu'⟩)

variable {U : Type*} [DecidableEq U]

-- Following parents in a tree whose pending subtree at `v` was replaced.
private lemma replace_reach (S : RootedTree3D U)
    (f : {u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root} →
      {u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root})
    (hl : ∀ a, f (.inl a) = .inl ⟨T.parent a.1, T.parent_notMem_erase_descendants a.2⟩)
    (hr : ∀ c, f (.inr c) = if h : S.parent c.1 = S.root then .inl ⟨v, Finset.notMem_erase v _⟩
      else .inr ⟨S.parent c.1, h⟩) (o) :
    ∃ n, f^[n] o = .inl ⟨T.root, T.root_notMem_erase_descendants v⟩ := by
  have hinl : ∀ a, ∃ n, f^[n] (.inl a) = .inl ⟨T.root, T.root_notMem_erase_descendants v⟩ := by
    intro a
    obtain ⟨a, ha⟩ := a
    obtain ⟨n, hn⟩ := T.exists_iterate_parent_eq_root a
    induction n generalizing a with
    | zero => exact ⟨0, by simp only [Function.iterate_zero, id] at hn ⊢; subst hn; rfl⟩
    | succ n ih =>
        obtain ⟨m, hm⟩ := ih (T.parent a) (T.parent_notMem_erase_descendants ha)
          (by rwa [← Function.iterate_succ_apply])
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hl]; exact hm⟩
  cases o with
  | inl a => exact hinl a
  | inr c =>
      obtain ⟨c, hc⟩ := c
      obtain ⟨n, hn⟩ := S.exists_iterate_parent_eq_root c
      induction n generalizing c with
      | zero => exact absurd hn hc
      | succ n ih =>
          by_cases h : S.parent c = S.root
          · obtain ⟨m, hm⟩ := hinl ⟨v, Finset.notMem_erase v _⟩
            exact ⟨m + 1, by
              rw [Function.iterate_succ_apply, hr]; simp only [h, ↓reduceDIte]; exact hm⟩
          · obtain ⟨m, hm⟩ := ih (S.parent c) h (by rwa [← Function.iterate_succ_apply])
            exact ⟨m + 1, by
              rw [Function.iterate_succ_apply, hr]; simp only [h, ↓reduceDIte]; exact hm⟩

/-- **Replacing a pending subtree.** For a vertex $v$ of a rooted 3D tree $\mathsf{T}$ and a rooted
3D tree $\mathsf{S}$, the rooted 3D tree made from $\mathsf{T}$ by deleting the vertices
strictly below $v$ and attaching the vertices of $\mathsf{S}$ other than its root, the root of
$\mathsf{S}$ being identified with $v$: the vertices of $\mathsf{T}$ that remain keep their parents,
positions and weights, the vertices of $\mathsf{S}$ keep theirs, and the children of the root of
$\mathsf{S}$ become children of $v$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.10)][kersting2023measuring]. -/
noncomputable def replace (v : V) (S : RootedTree3D U) :
    RootedTree3D ({u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root}) where
  root := .inl ⟨T.root, T.root_notMem_erase_descendants v⟩
  parent o := match o with
    | .inl a => .inl ⟨T.parent a.1, T.parent_notMem_erase_descendants a.2⟩
    | .inr c => if h : S.parent c.1 = S.root then .inl ⟨v, Finset.notMem_erase v _⟩
        else .inr ⟨S.parent c.1, h⟩
  parent_root := by simp [T.parent_root]
  exists_iterate_parent_eq_root := T.replace_reach S _ (fun _ => rfl) (fun _ => rfl)
  pos o := match o with
    | .inl a => T.pos a.1
    | .inr c => S.pos c.1
  weight o := match o with
    | .inl a => T.weight a.1
    | .inr c => S.weight c.1

variable (v) (S : RootedTree3D U)

-- Unfold `replace`.
@[simp] theorem replace_root :
    (T.replace v S).root = .inl ⟨T.root, T.root_notMem_erase_descendants v⟩ := by
  simp only [replace]

-- Unfold `replace`.
@[simp] theorem replace_parent_inl (a : {u // u ∉ (T.descendants v).erase v}) :
    (T.replace v S).parent (.inl a) =
      .inl ⟨T.parent a.1, T.parent_notMem_erase_descendants a.2⟩ := by
  simp only [replace]

-- Unfold `replace`.
theorem replace_parent_inr (c : {u : U // u ≠ S.root}) :
    (T.replace v S).parent (.inr c) = if h : S.parent c.1 = S.root then
      .inl ⟨v, Finset.notMem_erase v _⟩ else .inr ⟨S.parent c.1, h⟩ := by
  simp only [replace]

-- Unfold `replace`.
@[simp] theorem replace_pos_inl (a : {u // u ∉ (T.descendants v).erase v}) :
    (T.replace v S).pos (.inl a) = T.pos a.1 := by
  simp only [replace]

-- Unfold `replace`.
@[simp] theorem replace_pos_inr (c : {u : U // u ≠ S.root}) :
    (T.replace v S).pos (.inr c) = S.pos c.1 := by
  simp only [replace]

-- Unfold `replace`.
@[simp] theorem replace_weight_inl (a : {u // u ∉ (T.descendants v).erase v}) :
    (T.replace v S).weight (.inl a) = T.weight a.1 := by
  simp only [replace]

-- Unfold `replace`.
@[simp] theorem replace_weight_inr (c : {u : U // u ≠ S.root}) :
    (T.replace v S).weight (.inr c) = S.weight c.1 := by
  simp only [replace]

-- The ancestor relation of the tree with a replaced pending subtree.
private def replaceAnc :
    {u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root} →
      {u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root} → Prop
  | .inl a, .inl b => ∃ n, T.parent^[n] b.1 = a.1
  | .inl a, .inr _ => ∃ n, T.parent^[n] v = a.1
  | .inr a, .inr b => ∃ n, S.parent^[n] b.1 = a.1
  | .inr _, .inl _ => False

private lemma replace_exists_iterate_iff (o o' : {u // u ∉ (T.descendants v).erase v} ⊕
    {u : U // u ≠ S.root}) :
    (∃ n, (T.replace v S).parent^[n] o' = o) ↔ T.replaceAnc v S o o' := by
  refine ((T.replace v S).exists_iterate_iff_of_step (T.replaceAnc v S) ?_ ?_ o o').symm
  · intro o
    rw [replace_root]
    cases o with
    | inl a =>
        simp only [replaceAnc, Sum.inl.injEq, Subtype.ext_iff]
        exact ⟨fun ⟨n, hn⟩ => by rw [iterate_parent_root] at hn; exact hn.symm,
          fun h => ⟨0, h.symm⟩⟩
    | inr c => simp [replaceAnc]
  · intro o o' ho'
    rw [replace_root] at ho'
    cases o' with
    | inl b =>
        have hb : b.1 ≠ T.root := fun h => ho' (by rw [Sum.inl.injEq]; exact Subtype.ext h)
        rw [replace_parent_inl]
        cases o with
        | inl a =>
            simp only [replaceAnc, Sum.inl.injEq, Subtype.ext_iff]
            rw [T.exists_iterate_iff_step]
        | inr c => simp [replaceAnc]
    | inr d =>
        rw [replace_parent_inr]
        by_cases h : S.parent d.1 = S.root
        · simp only [h, ↓reduceDIte]
          cases o with
          | inl a => simp [replaceAnc]
          | inr c =>
              simp only [replaceAnc, Sum.inr.injEq, Subtype.ext_iff, or_false]
              rw [S.exists_iterate_iff_step, h]
              constructor
              · rintro (h' | ⟨n, hn⟩)
                · exact h'
                · rw [iterate_parent_root] at hn; exact absurd hn.symm c.2
              · exact Or.inl
        · simp only [h, ↓reduceDIte]
          cases o with
          | inl a => simp [replaceAnc]
          | inr c =>
              simp only [replaceAnc, Sum.inr.injEq, Subtype.ext_iff]
              rw [S.exists_iterate_iff_step]

variable [Fintype U]

private lemma replace_erase_descendants_inl (a : {u // u ∉ (T.descendants v).erase v}) :
    ((T.replace v S).descendants (.inl a)).erase (.inl a) =
      (((T.descendants a.1).erase a.1).subtype (· ∉ (T.descendants v).erase v)).disjSum
        (if v ∈ T.descendants a.1 then univ else ∅) := by
  ext o
  rw [Finset.mem_erase, mem_descendants, replace_exists_iterate_iff]
  cases o with
  | inl b =>
      simp only [replaceAnc, ne_eq, Sum.inl.injEq, Finset.inl_mem_disjSum, Finset.mem_subtype,
        Finset.mem_erase, mem_descendants, Subtype.ext_iff]
  | inr c =>
      simp only [replaceAnc, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        Finset.inr_mem_disjSum]
      rw [← T.mem_descendants]
      split_ifs with h <;> simp [h]

private lemma replace_erase_descendants_inr (c : {u : U // u ≠ S.root}) :
    ((T.replace v S).descendants (.inr c)).erase (.inr c) =
      (∅ : Finset {u // u ∉ (T.descendants v).erase v}).disjSum
        (((S.descendants c.1).erase c.1).subtype (· ≠ S.root)) := by
  ext o
  rw [Finset.mem_erase, mem_descendants, replace_exists_iterate_iff]
  cases o with
  | inl b => simp [replaceAnc]
  | inr d =>
      simp only [replaceAnc, ne_eq, Sum.inr.injEq, Finset.inr_mem_disjSum, Finset.mem_subtype,
        Finset.mem_erase, mem_descendants, Subtype.ext_iff]

private lemma replace_univ_erase_root :
    (univ : Finset ({u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root})).erase
        (T.replace v S).root =
      ((univ.erase T.root).subtype (· ∉ (T.descendants v).erase v)).disjSum univ := by
  ext o
  rw [replace_root]
  cases o with
  | inl b => simp [Subtype.ext_iff]
  | inr c => simp

omit [Fintype U] in
-- Sums over the sets above, for summands that only see the underlying vertices.
private lemma sum_disjSum_subtype {M : Type*} [AddCommMonoid M] (X : Finset V) (Y : Finset U)
    (G : V → M) (H : U → M)
    (F : {u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root} → M)
    (hG : ∀ b, F (.inl b) = G b.1) (hH : ∀ c, F (.inr c) = H c.1) :
    ∑ o ∈ (X.subtype (· ∉ (T.descendants v).erase v)).disjSum (Y.subtype (· ≠ S.root)), F o =
      ∑ u ∈ X.filter (· ∉ (T.descendants v).erase v), G u + ∑ u ∈ Y.filter (· ≠ S.root), H u := by
  rw [Finset.sum_disjSum]
  simp only [hG, hH, Finset.sum_subtype_eq_sum_filter]

omit [Fintype U] [DecidableEq U] in
private lemma descendants_root_eq_univ (S : RootedTree3D U) [Fintype U] :
    S.descendants S.root = univ := by
  ext u
  simp only [Finset.mem_univ, iff_true]
  exact S.mem_descendants.2 (S.exists_iterate_parent_eq_root u)

-- The edges of a tree, outside and inside a pending subtree.
private lemma filter_erase_descendants_mem {a : V} (ha : a ∉ (T.descendants v).erase v) :
    ((T.descendants a).erase a).filter (· ∈ (T.descendants v).erase v) =
      if v ∈ T.descendants a then (T.descendants v).erase v else ∅ := by
  ext b
  rw [Finset.mem_filter]
  split_ifs with hva
  · refine ⟨fun h => h.2, fun h => ⟨Finset.mem_erase.2 ⟨fun hba => ha (hba ▸ h),
      T.mem_descendants_trans hva (Finset.mem_erase.1 h).2⟩, h⟩⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro hb hbv
    obtain ⟨-, hb'⟩ := Finset.mem_erase.1 hb
    obtain ⟨-, hbv2⟩ := Finset.mem_erase.1 hbv
    rcases T.mem_descendants_or_mem_descendants hb' hbv2 with h | h
    · by_cases hav : a = v
      · exact hva (hav ▸ T.self_mem_descendants a)
      · exact ha (Finset.mem_erase.2 ⟨hav, h⟩)
    · exact hva h

private lemma sum_erase_descendants_split {M : Type*} [AddCommMonoid M] {a : V}
    (ha : a ∉ (T.descendants v).erase v) (G : V → M) :
    ∑ u ∈ (T.descendants a).erase a, G u =
      ∑ u ∈ ((T.descendants a).erase a).filter (· ∉ (T.descendants v).erase v), G u +
        if v ∈ T.descendants a then ∑ u ∈ (T.descendants v).erase v, G u else 0 := by
  rw [← Finset.sum_filter_not_add_sum_filter _ (· ∈ (T.descendants v).erase v),
    T.filter_erase_descendants_mem v ha]
  split_ifs <;> simp

private lemma replace_sum_inl {M : Type*} [AddCommMonoid M]
    (a : {u // u ∉ (T.descendants v).erase v}) (G : V → M) (H : U → M)
    (F : {u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root} → M)
    (hG : ∀ b, F (.inl b) = G b.1) (hH : ∀ c, F (.inr c) = H c.1) :
    ∑ o ∈ ((T.replace v S).descendants (.inl a)).erase (.inl a), F o =
      ∑ u ∈ ((T.descendants a.1).erase a.1).filter (· ∉ (T.descendants v).erase v), G u +
        if v ∈ T.descendants a.1 then ∑ u ∈ univ.erase S.root, H u else 0 := by
  rw [T.replace_erase_descendants_inl v S, Finset.sum_disjSum]
  simp only [hG, hH, Finset.sum_subtype_eq_sum_filter]
  split_ifs
  · rw [Finset.sum_subtype (univ.erase S.root) (p := (· ≠ S.root)) (by simp)]
  · rw [Finset.sum_empty]

private lemma replace_sum_inr {M : Type*} [AddCommMonoid M] (c : {u : U // u ≠ S.root})
    (H : U → M) (F : {u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root} → M)
    (hH : ∀ c, F (.inr c) = H c.1) :
    ∑ o ∈ ((T.replace v S).descendants (.inr c)).erase (.inr c), F o =
      ∑ u ∈ (S.descendants c.1).erase c.1, H u := by
  rw [T.replace_erase_descendants_inr v S, Finset.sum_disjSum, Finset.sum_empty, zero_add]
  simp only [hH, Finset.sum_subtype_eq_sum_filter]
  refine Finset.sum_congr (Finset.filter_true_of_mem fun u hu hur => ?_) fun _ _ => rfl
  exact S.root_notMem_erase_descendants c.1 (hur ▸ hu)

private lemma replace_sum_univ {M : Type*} [AddCommMonoid M] (G : V → M) (H : U → M)
    (F : {u // u ∉ (T.descendants v).erase v} ⊕ {u : U // u ≠ S.root} → M)
    (hG : ∀ b : {u // u ∉ (T.descendants v).erase v}, b.1 ≠ T.root → F (.inl b) = G b.1)
    (hH : ∀ c, F (.inr c) = H c.1) :
    ∑ o ∈ univ.erase (T.replace v S).root, F o =
      ∑ u ∈ (univ.erase T.root).filter (· ∉ (T.descendants v).erase v), G u +
        ∑ u ∈ univ.erase S.root, H u := by
  rw [T.replace_univ_erase_root v S, Finset.sum_disjSum]
  rw [Finset.sum_congr rfl fun b hb => hG b (Finset.mem_erase.1 (Finset.mem_subtype.1 hb)).1]
  simp only [hH, Finset.sum_subtype_eq_sum_filter]
  rw [Finset.sum_subtype (univ.erase S.root) (p := (· ≠ S.root)) (by simp)]

private lemma sum_univ_erase_root_split {M : Type*} [AddCommMonoid M] (G : V → M) :
    ∑ u ∈ univ.erase T.root, G u =
      ∑ u ∈ (univ.erase T.root).filter (· ∉ (T.descendants v).erase v), G u +
        ∑ u ∈ (T.descendants v).erase v, G u := by
  have := T.sum_erase_descendants_split v (a := T.root) (T.root_notMem_erase_descendants v) G
  rwa [T.descendants_root_eq_univ, ite_eq_left (Finset.mem_univ v)] at this

variable {S}

private lemma replace_subtreeWeight_inl (hW : S.subtreeWeight S.root = T.subtreeWeight v)
    (a : {u // u ∉ (T.descendants v).erase v}) :
    (T.replace v S).subtreeWeight (.inl a) = T.subtreeWeight a.1 := by
  have hS' : ∑ u ∈ univ.erase S.root, S.weight u = ∑ u ∈ (T.descendants v).erase v, T.weight u := by
    rw [← S.descendants_root_eq_univ]
    exact hW
  rw [subtreeWeight, T.replace_sum_inl v S a T.weight S.weight _ (fun _ => rfl) (fun _ => rfl),
    subtreeWeight, T.sum_erase_descendants_split v a.2, hS']

private lemma replace_moment_inl (hT : T.HasPositiveEdges) (hS : S.HasPositiveEdges)
    (hpos : S.pos S.root = T.pos v) (hW : S.subtreeWeight S.root = T.subtreeWeight v)
    (hC : S.subtreeCentroid S.root = T.subtreeCentroid v)
    (a : {u // u ∉ (T.descendants v).erase v}) :
    ∑ o ∈ ((T.replace v S).descendants (.inl a)).erase (.inl a),
        (T.replace v S).weight o • midpoint ℝ ((T.replace v S).pos ((T.replace v S).parent o))
          ((T.replace v S).pos o) =
      ∑ u ∈ (T.descendants a.1).erase a.1,
        T.weight u • midpoint ℝ (T.pos (T.parent u)) (T.pos u) := by
  rw [T.replace_sum_inl v S a (fun u => T.weight u • midpoint ℝ (T.pos (T.parent u)) (T.pos u))
    (fun u => S.weight u • midpoint ℝ (S.pos (S.parent u)) (S.pos u)) _ (fun b => by
      rw [replace_parent_inl, replace_pos_inl, replace_pos_inl, replace_weight_inl]) (fun c => by
      rw [replace_weight_inr, replace_pos_inr, replace_parent_inr]
      split_ifs with h
      · rw [replace_pos_inl, h, ← hpos]
      · rw [replace_pos_inr]),
    T.sum_erase_descendants_split v a.2]
  congr 1
  split_ifs
  · rw [← S.descendants_root_eq_univ,
      ← S.subtreeWeight_smul_subtreeCentroid (fun u hu => (hS u hu).1),
      ← T.subtreeWeight_smul_subtreeCentroid (fun u hu => (hT u hu).1), hW, hC]
  · rfl

private lemma replace_subtreeCentroid_inl (hT : T.HasPositiveEdges) (hS : S.HasPositiveEdges)
    (hpos : S.pos S.root = T.pos v) (hW : S.subtreeWeight S.root = T.subtreeWeight v)
    (hC : S.subtreeCentroid S.root = T.subtreeCentroid v)
    (a : {u // u ∉ (T.descendants v).erase v}) :
    (T.replace v S).subtreeCentroid (.inl a) = T.subtreeCentroid a.1 := by
  by_cases h : T.subtreeWeight a.1 = 0
  · rw [subtreeCentroid_of_eq_zero _ (by rw [T.replace_subtreeWeight_inl v hW, h]),
      T.subtreeCentroid_of_eq_zero h, replace_pos_inl]
  · rw [subtreeCentroid_of_ne_zero _ (by rwa [T.replace_subtreeWeight_inl v hW]),
      T.subtreeCentroid_of_ne_zero h, T.replace_subtreeWeight_inl v hW,
      T.replace_moment_inl v hT hS hpos hW hC]

private lemma replace_subtreeWeight_inr (c : {u : U // u ≠ S.root}) :
    (T.replace v S).subtreeWeight (.inr c) = S.subtreeWeight c.1 := by
  rw [subtreeWeight, T.replace_sum_inr v S c S.weight _ fun _ => rfl, subtreeWeight]

omit [Fintype U] in
private lemma replace_pos_parent_inr (hpos : S.pos S.root = T.pos v) (c : {u : U // u ≠ S.root}) :
    (T.replace v S).pos ((T.replace v S).parent (.inr c)) = S.pos (S.parent c.1) := by
  rw [replace_parent_inr]
  split_ifs with h
  · rw [replace_pos_inl, h, hpos]
  · rw [replace_pos_inr]

private lemma replace_subtreeCentroid_inr (hpos : S.pos S.root = T.pos v)
    (c : {u : U // u ≠ S.root}) :
    (T.replace v S).subtreeCentroid (.inr c) = S.subtreeCentroid c.1 := by
  by_cases h : S.subtreeWeight c.1 = 0
  · rw [subtreeCentroid_of_eq_zero _ (by rw [T.replace_subtreeWeight_inr v, h]),
      S.subtreeCentroid_of_eq_zero h, replace_pos_inr]
  · rw [subtreeCentroid_of_ne_zero _ (by rwa [T.replace_subtreeWeight_inr v]),
      S.subtreeCentroid_of_ne_zero h, T.replace_subtreeWeight_inr v,
      T.replace_sum_inr v S c (fun u => S.weight u • midpoint ℝ (S.pos (S.parent u)) (S.pos u)) _
        fun c => by rw [replace_weight_inr, replace_pos_inr, T.replace_pos_parent_inr v hpos]]

-- A sum of positive weights vanishes only over the empty set.
private lemma sum_eq_zero_of_sum_weighting {X : Type*} (R : RootedTree3D X)
    (hR : R.HasPositiveEdges) (ϖ : Weighting) {s : Finset X}
    (hs : ∀ u ∈ s, u ≠ R.root) (h : ∑ u ∈ s, R.edgeWeighting ϖ u = 0) (F : X → ℝ) :
    ∑ u ∈ s, F u = 0 := by
  have hnn : ∀ u ∈ s, 0 ≤ R.edgeWeighting ϖ u := fun u hu =>
    (R.edgeWeighting_pos hR (hs u hu) ϖ).le
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h
  refine Finset.sum_eq_zero fun u hu => absurd (h0 u hu) (R.edgeWeighting_pos hR (hs u hu) ϖ).ne'

private lemma imbalanceIndex_replace_aux (hT : T.HasPositiveEdges) (hS : S.HasPositiveEdges)
    (hpos : S.pos S.root = T.pos v) (hW : S.subtreeWeight S.root = T.subtreeWeight v)
    (hC : S.subtreeCentroid S.root = T.subtreeCentroid v) (ϖ : Weighting)
    (hδ : ∑ u ∈ univ.erase S.root, S.edgeWeighting ϖ u =
      ∑ u ∈ (T.descendants v).erase v, T.edgeWeighting ϖ u) (i : NodeStatistic) :
    T.imbalanceIndex ϖ i - (T.replace v S).imbalanceIndex ϖ i =
      (∑ u ∈ (T.descendants v).erase v, T.edgeWeighting ϖ u) /
          (∑ u ∈ univ.erase T.root, T.edgeWeighting ϖ u) *
        ((T.pendingSubtree v).imbalanceIndex ϖ i - S.imbalanceIndex ϖ i) := by
  -- the edges of the new tree carry the data of the old ones
  have hinlI : ∀ b : {u // u ∉ (T.descendants v).erase v}, b.1 ≠ T.root →
      (T.replace v S).edgeImbalance i (.inl b) = T.edgeImbalance i b.1 := fun b hb =>
    T.edgeImbalance_congr (T.replace v S) (by rw [replace_parent_inl, replace_pos_inl])
      (replace_pos_inl _ _ _ _) (replace_weight_inl _ _ _ _) (T.replace_subtreeWeight_inl v hW b)
      (T.replace_subtreeCentroid_inl v hT hS hpos hW hC b) i
  have hinrI : ∀ c : {u : U // u ≠ S.root},
      (T.replace v S).edgeImbalance i (.inr c) = S.edgeImbalance i c.1 := fun c =>
    S.edgeImbalance_congr (T.replace v S) (T.replace_pos_parent_inr v hpos c)
      (replace_pos_inr _ _ _ _) (replace_weight_inr _ _ _ _) (T.replace_subtreeWeight_inr v c)
      (T.replace_subtreeCentroid_inr v hpos c) i
  have hinlW : ∀ b : {u // u ∉ (T.descendants v).erase v},
      (T.replace v S).edgeWeighting ϖ (.inl b) = T.edgeWeighting ϖ b.1 := fun b => by
    cases ϖ <;> simp [edgeWeighting, edgeLength]
  have hinrW : ∀ c : {u : U // u ≠ S.root},
      (T.replace v S).edgeWeighting ϖ (.inr c) = S.edgeWeighting ϖ c.1 := fun c => by
    cases ϖ with
    | weight => simp [edgeWeighting]
    | length =>
        simp only [edgeWeighting, edgeLength, T.replace_pos_parent_inr v hpos, replace_pos_inr]
  -- the sums of the new tree
  have hN' : ∑ o ∈ univ.erase (T.replace v S).root,
      (T.replace v S).edgeWeighting ϖ o * (T.replace v S).edgeImbalance i o =
        ∑ u ∈ (univ.erase T.root).filter (· ∉ (T.descendants v).erase v),
          T.edgeWeighting ϖ u * T.edgeImbalance i u +
        ∑ u ∈ univ.erase S.root, S.edgeWeighting ϖ u * S.edgeImbalance i u := by
    exact T.replace_sum_univ v S (fun u => T.edgeWeighting ϖ u * T.edgeImbalance i u)
      (fun u => S.edgeWeighting ϖ u * S.edgeImbalance i u) _
      (fun b hb => by rw [hinlW, hinlI b hb]) (fun c => by rw [hinrW, hinrI])
  have hD' : ∑ o ∈ univ.erase (T.replace v S).root, (T.replace v S).edgeWeighting ϖ o =
        ∑ u ∈ (univ.erase T.root).filter (· ∉ (T.descendants v).erase v), T.edgeWeighting ϖ u +
        ∑ u ∈ univ.erase S.root, S.edgeWeighting ϖ u :=
    T.replace_sum_univ v S (fun u => T.edgeWeighting ϖ u) (fun u => S.edgeWeighting ϖ u) _
      (fun b _ => hinlW b) hinrW
  -- the pending subtree as a tree of its own
  have hNv : ∑ a ∈ univ.erase (T.pendingSubtree v).root,
      (T.pendingSubtree v).edgeWeighting ϖ a * (T.pendingSubtree v).edgeImbalance i a =
        ∑ u ∈ (T.descendants v).erase v, T.edgeWeighting ϖ u * T.edgeImbalance i u :=
    T.pendingSubtree_sum_edges _ (fun u => T.edgeWeighting ϖ u * T.edgeImbalance i u)
      fun a ha => by rw [T.pendingSubtree_edgeWeighting ha, T.pendingSubtree_edgeImbalance ha]
  have hDv : ∑ a ∈ univ.erase (T.pendingSubtree v).root, (T.pendingSubtree v).edgeWeighting ϖ a =
      ∑ u ∈ (T.descendants v).erase v, T.edgeWeighting ϖ u :=
    T.pendingSubtree_sum_edges _ (fun u => T.edgeWeighting ϖ u)
      fun a ha => T.pendingSubtree_edgeWeighting ha ϖ
  rw [imbalanceIndex, imbalanceIndex, imbalanceIndex, imbalanceIndex, hN', hD', hNv, hDv, hδ,
    T.sum_univ_erase_root_split v (fun u => T.edgeWeighting ϖ u * T.edgeImbalance i u),
    T.sum_univ_erase_root_split v (fun u => T.edgeWeighting ϖ u)]
  set no := ∑ u ∈ (univ.erase T.root).filter (· ∉ (T.descendants v).erase v),
    T.edgeWeighting ϖ u * T.edgeImbalance i u
  set dO := ∑ u ∈ (univ.erase T.root).filter (· ∉ (T.descendants v).erase v), T.edgeWeighting ϖ u
  set nv := ∑ u ∈ (T.descendants v).erase v, T.edgeWeighting ϖ u * T.edgeImbalance i u
  set δ := ∑ u ∈ (T.descendants v).erase v, T.edgeWeighting ϖ u with hδdef
  set nS := ∑ u ∈ univ.erase S.root, S.edgeWeighting ϖ u * S.edgeImbalance i u
  by_cases h0 : δ = 0
  · have hnv : nv = 0 := T.sum_eq_zero_of_sum_weighting hT ϖ
      (fun u hu => fun hr => T.root_notMem_erase_descendants v (hr ▸ hu)) h0 _
    have hnS : nS = 0 := S.sum_eq_zero_of_sum_weighting hS ϖ
      (fun u hu => (Finset.mem_erase.1 hu).1) (hδ.trans h0) _
    rw [hnv, hnS, h0]
    simp
  · rw [div_sub_div_same, div_sub_div_same, mul_div_assoc', mul_div_assoc, div_mul_div_comm,
      mul_comm δ (nv - nS), mul_div_mul_right _ _ h0]
    congr 1
    ring

/-- **Proportionality to weight.** For rooted 3D trees $\mathsf{T}$ and $\mathsf{S}$ whose edges
have positive weights and positive lengths, a vertex $v$ of $\mathsf{T}$ such that the root of
$\mathsf{S}$ lies at the position of $v$ and $\mathsf{S}$ has the same weight and the same centroid
as the pending subtree $\mathsf{T}_v$, and a statistic $i \in \{\mathcal{A}, \alpha, \mu,
\mathcal{M}\}$, replacing $\mathsf{T}_v$ by $\mathsf{S}$ changes the weight-weighted index by the
weight fraction of $\mathsf{T}_v$ times the change of the subtree's index:
$\widetilde{I}^{w}(\mathsf{T}) - \widetilde{I}^{w}(\mathsf{T}') =
\frac{w(\mathsf{T}_v)}{w(\mathsf{T})}\big(\widetilde{I}^{w}(\mathsf{T}_v) -
\widetilde{I}^{w}(\mathsf{S})\big)$, where $\mathsf{T}'$ is $\mathsf{T}$ with $\mathsf{T}_v$
replaced by $\mathsf{S}$ and the fraction is read as $0$ when $w(\mathsf{T}) = 0$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.10, Theorem 4.6)][kersting2023measuring], stated
there with absolute values of both differences. -/
theorem imbalanceIndex_replace_weight (hT : T.HasPositiveEdges) (hS : S.HasPositiveEdges)
    (hpos : S.pos S.root = T.pos v) (hW : S.subtreeWeight S.root = T.subtreeWeight v)
    (hC : S.subtreeCentroid S.root = T.subtreeCentroid v) (i : NodeStatistic) :
    T.imbalanceIndex .weight i - (T.replace v S).imbalanceIndex .weight i =
      T.subtreeWeight v / T.subtreeWeight T.root *
        ((T.pendingSubtree v).imbalanceIndex .weight i - S.imbalanceIndex .weight i) := by
  have hδ : ∑ u ∈ univ.erase S.root, S.edgeWeighting .weight u =
      ∑ u ∈ (T.descendants v).erase v, T.edgeWeighting .weight u := by
    simp only [edgeWeighting]
    rw [← S.descendants_root_eq_univ]
    exact hW
  rw [T.imbalanceIndex_replace_aux v hT hS hpos hW hC .weight hδ i]
  simp only [edgeWeighting]
  rw [← T.descendants_root_eq_univ]
  rfl

/-- **Proportionality to length.** For rooted 3D trees $\mathsf{T}$ and $\mathsf{S}$ whose edges
have positive weights and positive lengths, a vertex $v$ of $\mathsf{T}$ such that the root of
$\mathsf{S}$ lies at the position of $v$ and $\mathsf{S}$ has the same weight, the same centroid
and the same length as the pending subtree $\mathsf{T}_v$, and a statistic
$i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$, replacing $\mathsf{T}_v$ by $\mathsf{S}$
changes the length-weighted index by the length fraction of $\mathsf{T}_v$ times the change of the
subtree's index: $\widetilde{I}^{\ell}(\mathsf{T}) - \widetilde{I}^{\ell}(\mathsf{T}') =
\frac{\ell(\mathsf{T}_v)}{\ell(\mathsf{T})}\big(\widetilde{I}^{\ell}(\mathsf{T}_v) -
\widetilde{I}^{\ell}(\mathsf{S})\big)$, where $\mathsf{T}'$ is $\mathsf{T}$ with $\mathsf{T}_v$
replaced by $\mathsf{S}$ and the fraction is read as $0$ when $\ell(\mathsf{T}) = 0$.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Definition 3.10, Theorem 4.6)][kersting2023measuring], stated
there with absolute values of both differences. -/
theorem imbalanceIndex_replace_length (hT : T.HasPositiveEdges) (hS : S.HasPositiveEdges)
    (hpos : S.pos S.root = T.pos v) (hW : S.subtreeWeight S.root = T.subtreeWeight v)
    (hC : S.subtreeCentroid S.root = T.subtreeCentroid v)
    (hℓ : S.subtreeLength S.root = T.subtreeLength v) (i : NodeStatistic) :
    T.imbalanceIndex .length i - (T.replace v S).imbalanceIndex .length i =
      T.subtreeLength v / T.subtreeLength T.root *
        ((T.pendingSubtree v).imbalanceIndex .length i - S.imbalanceIndex .length i) := by
  have hδ : ∑ u ∈ univ.erase S.root, S.edgeWeighting .length u =
      ∑ u ∈ (T.descendants v).erase v, T.edgeWeighting .length u := by
    simp only [edgeWeighting]
    rw [← S.descendants_root_eq_univ]
    exact hℓ
  rw [T.imbalanceIndex_replace_aux v hT hS hpos hW hC .length hδ i]
  simp only [edgeWeighting]
  rw [← T.descendants_root_eq_univ]
  rfl

end Replace

end RootedTree3D

end Domains.Biology.Phylogenetics.ThreeDimensionalImbalance
