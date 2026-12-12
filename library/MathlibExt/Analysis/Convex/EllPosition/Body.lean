/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Gauges of symmetric convex bodies

Elementary facts about the gauge `gauge K` of a compact convex set `K` that is symmetric about
the origin and has the origin in its interior: two-sided comparison with the Euclidean norm,
absolute homogeneity, subadditivity and continuity.

## References

* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University
  Press, 1989.
-/

@[expose] public section

namespace MathlibExt.ConvexBody

set_option autoImplicit false

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A *symmetric convex body*: a compact convex set, symmetric about the origin, with the
origin in its interior. -/
structure IsSymmBody (K : Set E) : Prop where
  convex : Convex ℝ K
  isCompact : IsCompact K
  symm : ∀ x ∈ K, -x ∈ K
  zero_mem_interior : (0 : E) ∈ interior K

namespace IsSymmBody

variable {K : Set E} (hK : IsSymmBody K)
include hK

/-- A symmetric convex body is a neighbourhood of the origin. -/
theorem mem_nhds_zero : K ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.1 hK.zero_mem_interior

/-- A symmetric convex body is absorbent. -/
theorem absorbent : Absorbent ℝ K := absorbent_nhds_zero hK.mem_nhds_zero

/-- A symmetric convex body contains the origin. -/
theorem zero_mem : (0 : E) ∈ K := interior_subset hK.zero_mem_interior

/-- A symmetric convex body contains a ball around the origin. -/
theorem exists_ball_subset : ∃ r > 0, ball (0 : E) r ⊆ K :=
  Metric.mem_nhds_iff.1 hK.mem_nhds_zero

/-- A symmetric convex body is contained in a closed ball around the origin. -/
theorem exists_subset_closedBall : ∃ R > 0, K ⊆ closedBall (0 : E) R := by
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall 0
  exact ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

omit hK in
/-- If the ball of radius `r` about the origin lies in `K`, then `gauge K y ≤ ‖y‖ / r`. -/
theorem gauge_le_norm_div {r : ℝ} (hr : 0 < r) (hball : ball (0 : E) r ⊆ K) (y : E) :
    gauge K y ≤ ‖y‖ / r := by
  rw [← gauge_ball hr.le y]
  exact gauge_mono (absorbent_ball_zero hr) hball y

/-- If `K` lies in the closed ball of radius `R` about the origin, then `‖y‖ / R ≤ gauge K y`. -/
theorem norm_div_le_gauge {R : ℝ} (hR : 0 < R) (hsub : K ⊆ closedBall (0 : E) R) (y : E) :
    ‖y‖ / R ≤ gauge K y := by
  rw [← gauge_closedBall hR.le y]
  exact gauge_mono hK.absorbent hsub y

/-- The gauge of a symmetric convex body is even: `gauge K (-y) = gauge K y`. -/
theorem gauge_neg (y : E) : gauge K (-y) = gauge K y := _root_.gauge_neg hK.symm y

/-- The gauge of a symmetric convex body is absolutely homogeneous: `gauge K (c • y) = |c| * gauge K
y`. -/
theorem gauge_smul (c : ℝ) (y : E) : gauge K (c • y) = |c| * gauge K y := by
  rcases le_or_gt 0 c with hc | hc
  · rw [gauge_smul_of_nonneg hc, abs_of_nonneg hc, smul_eq_mul]
  · have : c • y = (-c) • (-y) := by rw [neg_smul_neg]
    rw [this, gauge_smul_of_nonneg (neg_nonneg.2 hc.le), hK.gauge_neg, abs_of_neg hc,
      smul_eq_mul]

/-- The gauge of a symmetric convex body is subadditive. -/
theorem gauge_add_le (x y : E) : gauge K (x + y) ≤ gauge K x + gauge K y :=
  _root_.gauge_add_le hK.convex hK.absorbent x y

/-- `gauge K (x - y) ≤ gauge K x + gauge K y` for a symmetric convex body `K`. -/
theorem gauge_sub_le (x y : E) : gauge K (x - y) ≤ gauge K x + gauge K y := by
  rw [sub_eq_add_neg, ← hK.gauge_neg y]
  exact hK.gauge_add_le x (-y)

/-- The gauge of a symmetric convex body is continuous. -/
theorem continuous_gauge : Continuous (gauge K) :=
  _root_.continuous_gauge hK.convex hK.mem_nhds_zero

omit hK in
/-- A point of `K` has gauge at most one. -/
theorem gauge_le_one_of_mem {x : E} (hx : x ∈ K) : gauge K x ≤ 1 :=
  _root_.gauge_le_one_of_mem hx

/-- A point with gauge at most one lies in `K` (`K` is closed). -/
theorem mem_of_gauge_le_one {x : E} (hx : gauge K x ≤ 1) : x ∈ K := by
  have h := (gauge_le_one_iff_mem_closure hK.convex hK.mem_nhds_zero).1 hx
  rwa [hK.isCompact.isClosed.closure_eq] at h

end IsSymmBody

end MathlibExt.ConvexBody
