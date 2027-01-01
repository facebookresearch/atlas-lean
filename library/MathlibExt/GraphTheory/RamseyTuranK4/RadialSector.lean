/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.Geometry.Isodiametric
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Volume of a radial sector with bounded diameter

Taking all radial contractions preserves a pairwise distance bound if that bound also
bounds the distances to the origin. The Euclidean isodiametric inequality then applies.
-/

open MeasureTheory Metric Set
open scoped Pointwise

namespace MathlibExt.GraphTheory.RamseyTuranK4

/-- **Volume of a radial sector.** Let $A$ be a subset of the closed unit ball in $\mathbb R^h$.
If $D\ge 1$ and all pairs of points in $A$ have distance at most $D$, the outer volume of
$\{t x : x\in A,\ 0\le t\le 1\}$ is at most $(D/2)^h$ times the unit ball's volume. -/
public theorem volume_radialSector_le {h : ℕ} {A : Set (EuclideanSpace ℝ (Fin h))} {D : ℝ}
    (hA : A ⊆ closedBall 0 1) (hD : 1 ≤ D) (hpair : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    volume (Icc (0 : ℝ) 1 • A) ≤ ENNReal.ofReal ((D / 2) ^ h) *
      volume (ball (0 : EuclideanSpace ℝ (Fin h)) 1) := by
  apply MathlibExt.EuclideanSpace.volume_le_of_dist_le
  rintro _ ⟨t, ht, x, hx, rfl⟩ _ ⟨s, hs, y, hy, rfl⟩
  have hrad {z} (hz : z ∈ A) : z ∈ closedBall 0 D := (hA hz).trans hD
  have hy' : s • y ∈ closedBall 0 D :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin h)) D).smul_mem_of_zero_mem
      (mem_closedBall_self (zero_le_one.trans hD)) (hrad hy) hs
  have hxy : s • y ∈ closedBall x D :=
    (convex_closedBall x D).smul_mem_of_zero_mem
      (by simpa only [mem_closedBall, dist_comm 0 x] using (hrad hx)) (hpair y hy x hx) hs
  apply (convex_closedBall (s • y) D).smul_mem_of_zero_mem _ _ ht
  · rwa [mem_closedBall, dist_comm]
  · rwa [mem_closedBall, dist_comm]

end MathlibExt.GraphTheory.RamseyTuranK4
