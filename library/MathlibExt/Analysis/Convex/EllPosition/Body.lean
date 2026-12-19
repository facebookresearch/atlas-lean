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

* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Symmetric convex body.** Let $E$ be a real inner product space. A set $K \subseteq E$ is a
symmetric convex body if it is convex and compact, contains $-x$ whenever it contains $x$, and
contains the origin in its interior. For a convex set with $-K = K$, having the origin as an
interior point is the same as having nonempty interior, so in $\mathbb{R}^n$ these are the symmetric
convex bodies in the usual sense.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2 (Preliminaries), paragraph before Section 2.1: definition
of a convex body and of a symmetric one (not read; unverified). -/
structure IsSymmBody (K : Set E) : Prop where
  convex : Convex ℝ K
  isCompact : IsCompact K
  symm : ∀ x ∈ K, -x ∈ K
  zero_mem_interior : (0 : E) ∈ interior K

/-- **Gauge bound from a ball inside the set.** Let $E$ be a real inner product space,
$K \subseteq E$ any set and $r > 0$. If the open ball of radius $r$ about the origin is contained in
$K$, then $\lVert y\rVert_K \le \lVert y\rVert / r$ for every $y \in E$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$ (taken to be $0$ when no dilate
$tK$ with $t > 0$ contains $y$). -/
theorem gauge_le_norm_div {K : Set E} {r : ℝ} (hr : 0 < r) (hball : ball (0 : E) r ⊆ K) (y : E) :
    gauge K y ≤ ‖y‖ / r := by
  rw [← gauge_ball hr.le y]
  exact gauge_mono (absorbent_ball_zero hr) hball y

namespace IsSymmBody

variable {K : Set E} (hK : IsSymmBody K)
include hK

/-- **A symmetric convex body as a neighborhood of the origin.** Let $E$ be a real inner product
space and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for
every $x \in K$ and with the origin in its interior. Then $K$ is a neighborhood of the origin. -/
theorem mem_nhds_zero : K ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.1 hK.zero_mem_interior

/-- **Absorbency of a symmetric convex body.** Let $E$ be a real inner product space and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Then $K$ is absorbent: for every $y \in E$ there is
$R > 0$ such that $y \in cK$ for every real $c$ with $|c| \ge R$. -/
theorem absorbent : Absorbent ℝ K := absorbent_nhds_zero hK.mem_nhds_zero

/-- **The origin as a point of a symmetric convex body.** Let $E$ be a real inner product space and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Then $K$ contains the origin. -/
theorem zero_mem : (0 : E) ∈ K := interior_subset hK.zero_mem_interior

/-- **Ball inscribed in a symmetric convex body.** Let $E$ be a real inner product space and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Then for some $r > 0$ the open ball of radius $r$
about the origin is contained in $K$. -/
theorem exists_ball_subset : ∃ r > 0, ball (0 : E) r ⊆ K :=
  Metric.mem_nhds_iff.1 hK.mem_nhds_zero

/-- **Ball circumscribed about a symmetric convex body.** Let $E$ be a real inner product space and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Then for some $R > 0$ the set $K$ is contained in the
closed ball of radius $R$ about the origin. -/
theorem exists_subset_closedBall : ∃ R > 0, K ⊆ closedBall (0 : E) R := by
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall 0
  exact ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

/-- **Gauge bound from a ball containing a symmetric convex body.** Let $E$ be a real inner product
space, $K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for
every $x \in K$ and with the origin in its interior, and $R > 0$ be such that $K$ lies in the closed
ball of radius $R$ about the origin. Then $\lVert y\rVert / R \le \lVert y\rVert_K$ for every
$y \in E$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$ (taken to be $0$
when no dilate $tK$ with $t > 0$ contains $y$). -/
theorem norm_div_le_gauge {R : ℝ} (hR : 0 < R) (hsub : K ⊆ closedBall (0 : E) R) (y : E) :
    ‖y‖ / R ≤ gauge K y := by
  rw [← gauge_closedBall hR.le y]
  exact gauge_mono hK.absorbent hsub y

/-- **Gauge of a symmetric convex body at a negated point.** Let $E$ be a real inner product space
and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Then $\lVert -y\rVert_K = \lVert y\rVert_K$ for every
$y \in E$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$ (taken to be $0$
when no dilate $tK$ with $t > 0$ contains $y$). -/
theorem gauge_neg (y : E) : gauge K (-y) = gauge K y := _root_.gauge_neg hK.symm y

/-- **Absolute homogeneity of the gauge of a symmetric convex body.** Let $E$ be a real inner
product space and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with
$-x \in K$ for every $x \in K$ and with the origin in its interior. Then
$\lVert c y\rVert_K = |c| \, \lVert y\rVert_K$ for every real $c$ and every $y \in E$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$ (taken to be $0$ when no dilate
$tK$ with $t > 0$ contains $y$). -/
theorem gauge_smul (c : ℝ) (y : E) : gauge K (c • y) = |c| * gauge K y := by
  rcases le_or_gt 0 c with hc | hc
  · rw [gauge_smul_of_nonneg hc, abs_of_nonneg hc, smul_eq_mul]
  · have : c • y = (-c) • (-y) := by rw [neg_smul_neg]
    rw [this, gauge_smul_of_nonneg (neg_nonneg.2 hc.le), hK.gauge_neg, abs_of_neg hc,
      smul_eq_mul]

/-- **Triangle inequality for the gauge of a symmetric convex body.** Let $E$ be a real inner
product space and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with
$-x \in K$ for every $x \in K$ and with the origin in its interior. Then $\lVert x + y\rVert_K \le
\lVert x\rVert_K + \lVert y\rVert_K$ for all $x, y \in E$, where
$\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$ (taken to be $0$ when no dilate
$tK$ with $t > 0$ contains $y$). -/
theorem gauge_add_le (x y : E) : gauge K (x + y) ≤ gauge K x + gauge K y :=
  _root_.gauge_add_le hK.convex hK.absorbent x y

/-- **Gauge of a difference for a symmetric convex body.** Let $E$ be a real inner product space and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Then $\lVert x - y\rVert_K \le \lVert x\rVert_K +
\lVert y\rVert_K$ for all $x, y \in E$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the
gauge of $K$ (taken to be $0$ when no dilate $tK$ with $t > 0$ contains $y$). -/
theorem gauge_sub_le (x y : E) : gauge K (x - y) ≤ gauge K x + gauge K y := by
  rw [sub_eq_add_neg, ← hK.gauge_neg y]
  exact hK.gauge_add_le x (-y)

/-- **Continuity of the gauge of a symmetric convex body.** Let $E$ be a real inner product space
and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Then the gauge
$y \mapsto \lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is continuous on $E$. -/
theorem continuous_gauge : Continuous (gauge K) :=
  _root_.continuous_gauge hK.convex hK.mem_nhds_zero

/-- **Points of gauge at most one of a symmetric convex body.** Let $E$ be a real inner product
space and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for
every $x \in K$ and with the origin in its interior. Every $x \in E$ with $\lVert x\rVert_K \le 1$
lies in $K$, where $\lVert y\rVert_K = \inf\{t > 0 : y \in tK\}$ is the gauge of $K$ (taken to be
$0$ when no dilate $tK$ with $t > 0$ contains $y$). -/
theorem mem_of_gauge_le_one {x : E} (hx : gauge K x ≤ 1) : x ∈ K := by
  have h := (gauge_le_one_iff_mem_closure hK.convex hK.mem_nhds_zero).1 hx
  rwa [hK.isCompact.isClosed.closure_eq] at h

end IsSymmBody

end MathlibExt.ConvexGeometry
