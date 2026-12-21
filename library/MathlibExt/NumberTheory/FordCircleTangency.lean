/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Farey
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation and tangency of Ford circles

Identify the Euclidean plane with the complex numbers. The center is directly above the
rational point by the radius. Squaring the external-tangency condition gives an integer
cross-determinant; the least nonzero absolute value for this determinant is one.

## References

* A. Hatcher, *Topology of Numbers*, September 2024 revision, §1.2, Ford Circles, pp. 32–33,
  <https://pi.math.cornell.edu/~hatcher/TN/TNbook.pdf>,
  for the radii and the tangency computation; the separation of circles at non-neighbouring
  rationals is proved here.
-/

namespace Farey

/-- **Ford radius.** The radius belonging to a reduced rational $a/b$ is $1/(2b^2)$.

Source: A. Hatcher, *Topology of Numbers*, §1.2, p. 33,
<https://pi.math.cornell.edu/~hatcher/TN/TNbook.pdf>. -/
public noncomputable def fordRadius (x : ℚ) : ℝ := 1 / (2 * (x.den : ℝ)^2)

/-- **Ford center.** For a rational number $a/b$ in lowest terms with $b>0$, the Ford circle
has center $(a/b,1/(2b^2))$ in the upper half-plane.

Source: A. Hatcher, *Topology of Numbers*, September 2024 revision, §1.2, pp. 32–33,
<https://pi.math.cornell.edu/~hatcher/TN/TNbook.pdf>. -/
public noncomputable def fordCenter (x : ℚ) : ℂ := ⟨x, fordRadius x⟩

private lemma det_pos {x y : ℚ} (h : x < y) : 0 < y.num * (x.den : ℤ) - x.num * (y.den : ℤ) := by
  rw [Rat.lt_iff] at h; omega

/-- **Ford separation and tangency.** For $a/b<c/d$ in lowest terms with $b,d>0$ the two Ford
disks have disjoint interiors. The distance between centers equals the sum of the radii exactly
when $bc-ad=1$.

Source: A. Hatcher, *Topology of Numbers*, September 2024 revision, §1.2, Ford Circles, pp. 32–33,
<https://pi.math.cornell.edu/~hatcher/TN/TNbook.pdf>. The disjointness of interiors and the
converse direction of the tangency criterion are derived here from the same computation. -/
public theorem ford_separation_tangency {x y : ℚ} (h : x < y) :
    Disjoint (Metric.ball (fordCenter x) (fordRadius x))
      (Metric.ball (fordCenter y) (fordRadius y)) ∧
    (dist (fordCenter x) (fordCenter y) = fordRadius x + fordRadius y ↔
      y.num * (x.den : ℤ) = x.num * (y.den : ℤ) + 1) := by
  let D := y.num * (x.den : ℤ) - x.num * (y.den : ℤ)
  let L := dist (fordCenter x) (fordCenter y)
  let R := fordRadius x + fordRadius y
  have hx : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hy : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  have hs : L^2 = ((x : ℝ) - y)^2 + (fordRadius x - fordRadius y)^2 := by
    dsimp only [L]; rw [Complex.dist_eq_re_im]; exact Real.sq_sqrt (by positivity)
  have H : (L^2-R^2) * ((x.den : ℝ)*y.den)^2 = (D : ℝ)^2-1 := by
    rw [hs]; dsimp only [R, D, fordRadius]; push_cast; rw [Rat.cast_def x, Rat.cast_def y]
    field_simp; ring
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast (det_pos h)
  have hL : 0 ≤ L := dist_nonneg
  have hR : 0 < R := by dsimp [R, fordRadius]; positivity
  have hP : 0 < ((x.den : ℝ)*y.den)^2 := by positivity
  have hdiff : 0 ≤ L^2-R^2 := nonneg_of_mul_nonneg_left (H ▸ by nlinarith) hP
  refine ⟨Metric.ball_disjoint_ball (show R ≤ L by nlinarith), ?_⟩
  change L = R ↔ _
  constructor
  · intro he; rw [he, sub_self, zero_mul] at H
    have hd' : (D : ℝ) = 1 := by nlinarith
    have H' : D = 1 := by exact_mod_cast hd'
    dsimp [D] at H'; omega
  · intro he; have h1 : D = 1 := by dsimp [D]; omega
    rw [h1] at H; norm_num at H
    nlinarith

/-- **Farey edges are exactly tangent Ford pairs.** For $0\le x<y\le1$ their Ford circles
are externally tangent if and only if $x,y$ are neighbors at some Farey order.

Source: A. Hatcher, *Topology of Numbers*, §1.2, pp. 32–33,
<https://pi.math.cornell.edu/~hatcher/TN/TNbook.pdf>, for the tangency of the Ford circles at
the two ends of a Farey edge; that Farey neighbors span such an edge is
`IsFareyNeighbor.det_eq_one`, and the converse (tangency implies a Farey edge) is derived here. -/
public theorem ford_tangent_iff_farey {x y : ℚ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) :
    dist (fordCenter x) (fordCenter y) = fordRadius x + fordRadius y ↔
      ∃ n, IsFareyNeighbor n x y := by
  rw [(ford_separation_tangency h).2]
  constructor
  · intro hd; refine ⟨max x.den y.den, det_one_and_sum_gt_imp_neighbor _ _ _ ?_ ?_ hd ?_⟩
    · exact (mem_fareyFinset_iff _ _).mpr ⟨hx,h.le.trans hy,le_max_left ..⟩
    · exact (mem_fareyFinset_iff _ _).mpr ⟨hx.trans h.le,hy,le_max_right ..⟩
    · have := x.den_pos; have := y.den_pos; omega
  · rintro ⟨n,hn⟩; exact hn.det_eq_one

end Farey
