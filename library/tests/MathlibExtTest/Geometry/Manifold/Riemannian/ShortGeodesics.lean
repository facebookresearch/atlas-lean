/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.Riemannian.LengthSpace
import MathlibExt.Geometry.Manifold.Riemannian.ShortGeodesics
import MathlibExt.Topology.MetricSpace.GeodesicExtension

/-!
# Tests for short geodesics in Riemannian manifolds

A finite-dimensional inner product space, with its Riemannian structure over itself, satisfies the
hypotheses of the local results on geodesics and hence those of the extension theorem.
-/

open Metric Set
open scoped Manifold NNReal

namespace MathlibExtTest.Geometry.Manifold.Riemannian.ShortGeodesics

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

example : IsLengthSpace F := Manifold.isLengthSpace 𝓘(ℝ, F)

variable [FiniteDimensional ℝ F]

-- Every local geodesic of a finite-dimensional inner product space extends to all times.
example {γ : ℝ → F} {c : ℝ≥0} (h : IsGeodesicOnWithSpeed γ (Ioo 0 1) c) :
    ∃ γ' : ℝ → F, EqOn γ' γ (Ioo 0 1) ∧ IsGeodesicOnWithSpeed γ' univ c := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  exact h.exists_extension_univ one_pos (Manifold.isLengthSpace 𝓘(ℝ, F))
    (Manifold.exists_ball_dist_eq_of_isGeodesicOnWithSpeed 𝓘(ℝ, F))
    (Manifold.exists_ball_exists_dist_eq_add 𝓘(ℝ, F))

-- The endpoint `1` of the closed unit interval is not the interior point of a shortest path: the
-- continuation fails without the hypothesis that the manifold has no boundary.
example : ¬ ∃ r > 0, ∀ (x : Icc (0 : ℝ) 1) (h : ℝ), 0 < h → h < dist x 1 → dist x 1 < r →
    ∃ y, dist 1 y = h ∧ dist x y = dist x 1 + h := by
  rintro ⟨r, hr, H⟩
  set t := min r 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have htr : t < r := by have := min_le_left r 1; linarith
  have ht1 : t ≤ 1 / 2 := by have := min_le_right r 1; linarith
  have hx : dist (⟨1 - t, by linarith, by linarith⟩ : Icc (0 : ℝ) 1) 1 = t := by
    rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_one, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]
  obtain ⟨y, hy₁, hy₂⟩ := H _ (t / 2) (by positivity) (by rw [hx]; linarith) (by rw [hx]; exact htr)
  rw [hx] at hy₂
  rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_one, abs_of_nonneg (by linarith [y.2.2])] at hy₁
  rw [Subtype.dist_eq, Real.dist_eq] at hy₂
  have : (y : ℝ) = 1 - t / 2 := by linarith
  rw [this, abs_of_nonpos (by linarith)] at hy₂
  linarith

end MathlibExtTest.Geometry.Manifold.Riemannian.ShortGeodesics
