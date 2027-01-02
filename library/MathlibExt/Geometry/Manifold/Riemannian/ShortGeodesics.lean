/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import MathlibExt.Topology.MetricSpace.Geodesic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import MathlibExt.Geometry.Manifold.Riemannian.LengthSpace
import MathlibExt.Geometry.Manifold.Riemannian.MetricInCoordinates
import MathlibExt.Topology.MetricSpace.CohnVossen
import MathlibExt.Topology.MetricSpace.GeodesicExtension

/-!
# Short geodesics in Riemannian manifolds

Let `M` be a smooth manifold without boundary, modelled on a finite-dimensional space, with a
smooth Riemannian metric and its Riemannian distance. This file proves, for the local geodesics of
the metric space `M` (`Metric.IsGeodesicOnWithSpeed`), the two local facts that the Hopf–Rinow
theorem needs from the smoothness of the metric.

## Main results

* `Manifold.exists_ball_dist_eq_of_isGeodesicOnWithSpeed`: near every point, the local geodesics
  on an interval are shortest paths.
* `Manifold.exists_ball_exists_dist_eq_add`: near every point `p`, every shortest path ending at `p`
  can be continued beyond `p` as a shortest path.

## Implementation notes

The metric is read in a chart, on a small ball `U` of the model space. The private structure
`ChartBounds` records what is used there: bounds on the metric and on its first two derivatives,
and the comparison of the distance with the metric up to third order.
-/

open Set Filter Topology MeasureTheory Bundle Metric
open scoped Manifold ENNReal NNReal ContDiff

namespace Manifold

/-- A strict upper bound for a continuous function at `0` holds for small positive arguments. -/
theorem eventually_lt_of_continuous {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f) (h : f 0 < b) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), f θ < b :=
  nhdsWithin_le_nhds (hf.continuousAt.eventually_lt continuousAt_const h)

/-- A lower bound for a continuous function on an interval `(a, b)` holds at `a`. -/
theorem le_of_forall_mem_Ioo {f : ℝ → ℝ} {a b m : ℝ} (hf : Continuous f) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, m ≤ f x) : m ≤ f a :=
  ge_of_tendsto ((hf.tendsto a).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT hab) h)

/-! ### Distances in a chart with bounds on the metric -/

section ChartBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [PseudoMetricSpace X]

/-- **Bounds for a metric space read in a chart.** The map `ψ` parametrizes a part of the metric
space `X` by the convex set `U` of the normed space `E`. The positive definite forms `G x`, for
`x ∈ U`, are bounded above and below and have Lipschitz and quadratically small second-order
variations, and the squared distance between `ψ x` and `ψ y` is `G x (y - x) (y - x)` up to an
error of order three. -/
structure ChartBounds (ψ : E → X) (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (l C : ℝ) : Prop where
  convex : Convex ℝ U
  l_pos : 0 < l
  C_nonneg : 0 ≤ C
  symm : ∀ x ∈ U, ∀ v w, G x v w = G x w v
  lower : ∀ x ∈ U, ∀ v, l * ‖v‖ ^ 2 ≤ G x v v
  upper : ∀ x ∈ U, ∀ v, G x v v ≤ C * ‖v‖ ^ 2
  lip : ∀ x ∈ U, ∀ y ∈ U, ∀ v w, |G x v w - G y v w| ≤ C * ‖x - y‖ * ‖v‖ * ‖w‖
  second : ∀ x h, x - h ∈ U → x + h ∈ U → ∀ v,
    |G (x + h) v v + G (x - h) v v - 2 * G x v v| ≤ C * ‖h‖ ^ 2 * ‖v‖ ^ 2
  dist_sq : ∀ x ∈ U, ∀ y ∈ U, |dist (ψ x) (ψ y) ^ 2 - G x (y - x) (y - x)| ≤ C * ‖y - x‖ ^ 3
  norm_le : ∀ x ∈ U, ∀ y ∈ U, l * ‖y - x‖ ≤ dist (ψ x) (ψ y)

namespace ChartBounds

variable {ψ : E → X} {U : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {l C : ℝ}

theorem mem_of_sub_add (h : ChartBounds ψ U G l C) {z v : E} (h₀ : z - v ∈ U) (h₁ : z + v ∈ U) :
    z ∈ U := by
  have := h.convex h₀ h₁ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  convert this using 1
  module

/-- Pointwise convexity of the energy density along the average of two moving points. -/
theorem energy_le (h : ChartBounds ψ U G l C) {z v : E} (h₀ : z - v ∈ U) (h₁ : z + v ∈ U)
    (u w : E) :
    2 * G z u u ≤ G (z - v) (u - w) (u - w) + G (z + v) (u + w) (u + w) - 2 * l * ‖w‖ ^ 2
      + 4 * C * ‖v‖ * ‖u‖ * ‖w‖ + C * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  have e₀ : G (z - v) (u - w) (u - w) =
      G (z - v) u u - 2 * G (z - v) u w + G (z - v) w w := by
    simp only [map_sub, sub_apply]
    rw [h.symm _ h₀ w u]; ring
  have e₁ : G (z + v) (u + w) (u + w) =
      G (z + v) u u + 2 * G (z + v) u w + G (z + v) w w := by
    simp only [map_add, add_apply]
    rw [h.symm _ h₁ w u]; ring
  have a := abs_le.1 (h.second z v h₀ h₁ u)
  have b := abs_le.1 (h.lip _ h₁ _ h₀ u w)
  have hn : ‖z + v - (z - v)‖ = 2 * ‖v‖ := by
    rw [show z + v - (z - v) = (2 : ℝ) • v by module, norm_smul]; norm_num
  rw [hn] at b
  have c₀ := h.lower _ h₀ w
  have c₁ := h.lower _ h₁ w
  rw [e₀, e₁]
  linarith [a.1, a.2, b.1, b.2]

/-- One step of the discrete energy estimate. -/
theorem step_le (h : ChartBounds ψ U G l C) {z z' v v' : E} {r₀ r₁ s : ℝ}
    (h₀ : z - v ∈ U) (h₁ : z + v ∈ U) (h₀' : z' - v' ∈ U) (h₁' : z' + v' ∈ U)
    (d₀ : dist (ψ (z - v)) (ψ (z' - v')) ≤ r₀) (d₁ : dist (ψ (z + v)) (ψ (z' + v')) ≤ r₁)
    (s₀ : r₀ ≤ l * s) (s₁ : r₁ ≤ l * s) :
    2 * dist (ψ z) (ψ z') ^ 2 ≤ r₀ ^ 2 + r₁ ^ 2 + 4 * C * s ^ 3 - l * ‖v' - v‖ ^ 2
      + (4 * C ^ 2 / l + C) * s ^ 2 * ‖v‖ ^ 2 := by
  have hl := h.l_pos
  have hC := h.C_nonneg
  have hz := h.mem_of_sub_add h₀ h₁
  have hz' := h.mem_of_sub_add h₀' h₁'
  have n₀ : ‖z' - v' - (z - v)‖ ≤ s := by
    have := (h.norm_le _ h₀ _ h₀').trans (d₀.trans s₀)
    exact le_of_mul_le_mul_left this hl
  have n₁ : ‖z' + v' - (z + v)‖ ≤ s := by
    have := (h.norm_le _ h₁ _ h₁').trans (d₁.trans s₁)
    exact le_of_mul_le_mul_left this hl
  have hs : 0 ≤ s := (norm_nonneg _).trans n₀
  set u := z' - z with hu
  set w := v' - v with hw
  have e₀ : z' - v' - (z - v) = u - w := by rw [hu, hw]; abel
  have e₁ : z' + v' - (z + v) = u + w := by rw [hu, hw]; abel
  have nu : ‖u‖ ≤ s := by
    have : (2 : ℝ) • u = (z' - v' - (z - v)) + (z' + v' - (z + v)) := by rw [e₀, e₁]; module
    have h2 : 2 * ‖u‖ ≤ s + s := by
      calc 2 * ‖u‖ = ‖(2 : ℝ) • u‖ := by rw [norm_smul]; norm_num
        _ ≤ s + s := by rw [this]; exact (norm_add_le _ _).trans (add_le_add n₀ n₁)
    linarith
  have a := (abs_le.1 (h.dist_sq _ hz _ hz')).2
  have b₀ := (abs_le.1 (h.dist_sq _ h₀ _ h₀')).1
  have b₁ := (abs_le.1 (h.dist_sq _ h₁ _ h₁')).1
  rw [e₀] at b₀ n₀
  rw [e₁] at b₁ n₁
  have c := h.energy_le h₀ h₁ u w
  have q₀ : dist (ψ (z - v)) (ψ (z' - v')) ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ dist_nonneg d₀ 2
  have q₁ : dist (ψ (z + v)) (ψ (z' + v')) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ dist_nonneg d₁ 2
  have t : C * ‖u‖ ^ 3 ≤ C * s ^ 3 := by gcongr
  have t₀ : C * ‖u - w‖ ^ 3 ≤ C * s ^ 3 := by gcongr
  have t₁ : C * ‖u + w‖ ^ 3 ≤ C * s ^ 3 := by gcongr
  have m₁ : C * ‖v‖ ^ 2 * ‖u‖ ^ 2 ≤ C * s ^ 2 * ‖v‖ ^ 2 := by
    calc C * ‖v‖ ^ 2 * ‖u‖ ^ 2 ≤ C * ‖v‖ ^ 2 * s ^ 2 := by gcongr
      _ = C * s ^ 2 * ‖v‖ ^ 2 := by ring
  have m₂ : 4 * C * ‖v‖ * ‖u‖ * ‖w‖ ≤ l * ‖w‖ ^ 2 + 4 * C ^ 2 / l * s ^ 2 * ‖v‖ ^ 2 := by
    have k₁ : 4 * C * ‖v‖ * ‖u‖ * ‖w‖ ≤ 4 * C * ‖v‖ * s * ‖w‖ := by gcongr
    have k₂ : 0 ≤ (l * ‖w‖ - 2 * C * s * ‖v‖) ^ 2 / l := by positivity
    have k₃ : (l * ‖w‖ - 2 * C * s * ‖v‖) ^ 2 / l =
        l * ‖w‖ ^ 2 - 4 * C * ‖v‖ * s * ‖w‖ + 4 * C ^ 2 / l * s ^ 2 * ‖v‖ ^ 2 := by
      field_simp; ring
    linarith
  have : (4 * C ^ 2 / l + C) * s ^ 2 * ‖v‖ ^ 2 =
      4 * C ^ 2 / l * s ^ 2 * ‖v‖ ^ 2 + C * s ^ 2 * ‖v‖ ^ 2 := by ring
  rw [this]
  linarith

/-- Discrete energy estimate: chains with equal steps from a common point. -/
theorem chain_le (h : ChartBounds ψ U G l C) {z v : ℕ → E} {r₀ r₁ s : ℝ} {N : ℕ} (hN : 0 < N)
    (hv : v 0 = 0) (h₀ : ∀ j ≤ N, z j - v j ∈ U) (h₁ : ∀ j ≤ N, z j + v j ∈ U)
    (d₀ : ∀ j < N, dist (ψ (z j - v j)) (ψ (z (j + 1) - v (j + 1))) ≤ r₀ / N)
    (d₁ : ∀ j < N, dist (ψ (z j + v j)) (ψ (z (j + 1) + v (j + 1))) ≤ r₁ / N)
    (s₀ : r₀ ≤ l * s) (s₁ : r₁ ≤ l * s) (hs : (4 * C ^ 2 / l + C) * s ^ 2 ≤ l) :
    2 * dist (ψ (z 0)) (ψ (z N)) ^ 2 ≤ r₀ ^ 2 + r₁ ^ 2 + 4 * C * s ^ 3 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set W := ∑ j ∈ Finset.range N, ‖v (j + 1) - v j‖ ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ by positivity
  -- discrete Poincaré inequality
  have hvj : ∀ j ≤ N, ‖v j‖ ^ 2 ≤ N * W := by
    intro j hj
    have e : v j = ∑ k ∈ Finset.range j, (v (k + 1) - v k) := by
      rw [Finset.sum_range_sub, hv, sub_zero]
    calc ‖v j‖ ^ 2 ≤ (∑ k ∈ Finset.range j, ‖v (k + 1) - v k‖) ^ 2 := by
          gcongr
          rw [e]
          exact norm_sum_le _ _
      _ ≤ (Finset.range j).card * ∑ k ∈ Finset.range j, ‖v (k + 1) - v k‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ N * W := by
          rw [Finset.card_range]
          gcongr
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 hj) fun _ _ _ ↦ by positivity
  have hc : 0 ≤ 4 * C ^ 2 / l + C := by
    have := h.l_pos; have := h.C_nonneg; positivity
  have key : ∀ j ∈ Finset.range N, 2 * dist (ψ (z j)) (ψ (z (j + 1))) ^ 2 ≤
      (r₀ / N) ^ 2 + (r₁ / N) ^ 2 + 4 * C * (s / N) ^ 3 - l * ‖v (j + 1) - v j‖ ^ 2
      + (4 * C ^ 2 / l + C) * (s / N) ^ 2 * (N * W) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have := h.step_le (h₀ j hj'.le) (h₁ j hj'.le) (h₀ (j + 1) hj') (h₁ (j + 1) hj') (d₀ j hj')
      (d₁ j hj') (s := s / N) (by rw [← mul_div_assoc]; gcongr) (by rw [← mul_div_assoc]; gcongr)
    refine this.trans ?_
    gcongr
    exact hvj j hj'.le
  have tri : dist (ψ (z 0)) (ψ (z N)) ≤ ∑ j ∈ Finset.range N, dist (ψ (z j)) (ψ (z (j + 1))) :=
    dist_le_range_sum_dist (fun j ↦ ψ (z j)) N
  have cs : dist (ψ (z 0)) (ψ (z N)) ^ 2 ≤
      N * ∑ j ∈ Finset.range N, dist (ψ (z j)) (ψ (z (j + 1))) ^ 2 := by
    calc dist (ψ (z 0)) (ψ (z N)) ^ 2
        ≤ (∑ j ∈ Finset.range N, dist (ψ (z j)) (ψ (z (j + 1)))) ^ 2 := by gcongr
      _ ≤ (Finset.range N).card * ∑ j ∈ Finset.range N, dist (ψ (z j)) (ψ (z (j + 1))) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [Finset.card_range]
  have sumle := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_range, ← Finset.mul_sum, ← hW, nsmul_eq_mul, nsmul_eq_mul]
    at sumle
  have e₁ : (N : ℝ) * ((4 * C ^ 2 / l + C) * (s / N) ^ 2 * (N * W)) =
      (4 * C ^ 2 / l + C) * s ^ 2 * W := by
    field_simp
  rw [e₁] at sumle
  have e₂ : (4 * C ^ 2 / l + C) * s ^ 2 * W ≤ l * W := by gcongr
  have e₃ : 2 * ∑ j ∈ Finset.range N, dist (ψ (z j)) (ψ (z (j + 1))) ^ 2 ≤
      N * ((r₀ / N) ^ 2 + (r₁ / N) ^ 2 + 4 * C * (s / N) ^ 3) := by linarith
  calc 2 * dist (ψ (z 0)) (ψ (z N)) ^ 2
      ≤ N * (2 * ∑ j ∈ Finset.range N, dist (ψ (z j)) (ψ (z (j + 1))) ^ 2) := by linarith
    _ ≤ N * (N * ((r₀ / N) ^ 2 + (r₁ / N) ^ 2 + 4 * C * (s / N) ^ 3)) := by gcongr
    _ = r₀ ^ 2 + r₁ ^ 2 + 4 * C * s ^ 3 / N := by field_simp

/-- `f` is a path in `U` from `x` to `y` along which `ψ` is `r`-Lipschitz. -/
def IsPathIn (ψ : E → X) (U : Set E) (x y : E) (r : ℝ) (f : ℝ → E) : Prop :=
  f 0 = x ∧ f 1 = y ∧ (∀ u ∈ Icc (0 : ℝ) 1, f u ∈ U) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (ψ (f u)) (ψ (f w)) ≤ r * |u - w|

theorem dist_sq_le_of_path (h : ChartBounds ψ U G l C) {x c v : E} {r₀ r₁ s : ℝ}
    {f₀ f₁ : ℝ → E} (h₀ : IsPathIn ψ U x (c - v) r₀ f₀) (h₁ : IsPathIn ψ U x (c + v) r₁ f₁)
    (s₀ : r₀ ≤ l * s) (s₁ : r₁ ≤ l * s) (hs : (4 * C ^ 2 / l + C) * s ^ 2 ≤ l) :
    2 * dist (ψ x) (ψ c) ^ 2 ≤ r₀ ^ 2 + r₁ ^ 2 := by
  have key : ∀ N : ℕ, 2 * dist (ψ x) (ψ c) ^ 2 ≤
      r₀ ^ 2 + r₁ ^ 2 + 4 * C * s ^ 3 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    set n := N + 1 with hn
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    set z : ℕ → E := fun j ↦ (1 / 2 : ℝ) • (f₀ (j / n) + f₁ (j / n)) with hz
    set w : ℕ → E := fun j ↦ (1 / 2 : ℝ) • (f₁ (j / n) - f₀ (j / n)) with hw
    have em : ∀ j, z j - w j = f₀ (j / n) := fun j ↦ by simp only [hz, hw]; module
    have ep : ∀ j, z j + w j = f₁ (j / n) := fun j ↦ by simp only [hz, hw]; module
    have hmem : ∀ j ≤ n, (j / n : ℝ) ∈ Icc (0 : ℝ) 1 := fun j hj ↦
      ⟨by positivity, by rw [div_le_one hn']; exact_mod_cast hj⟩
    have hst : ∀ j : ℕ, |(j / n : ℝ) - ((j + 1 : ℕ) : ℝ) / n| = 1 / n := by
      intro j
      rw [← sub_div, abs_div, abs_of_pos hn']
      congr 1
      push_cast
      rw [show (j : ℝ) - (j + 1) = -1 by ring]; norm_num
    have := h.chain_le (z := z) (v := w) (r₀ := r₀) (r₁ := r₁) (s := s) hn0
      (by simp only [hw]; simp [h₀.1, h₁.1])
      (fun j hj ↦ by rw [em]; exact h₀.2.2.1 _ (hmem j hj))
      (fun j hj ↦ by rw [ep]; exact h₁.2.2.1 _ (hmem j hj))
      (fun j hj ↦ by
        rw [em, em]
        have := h₀.2.2.2 _ (hmem j hj.le) _ (hmem (j + 1) hj)
        rwa [hst, mul_one_div] at this)
      (fun j hj ↦ by
        rw [ep, ep]
        have := h₁.2.2.2 _ (hmem j hj.le) _ (hmem (j + 1) hj)
        rwa [hst, mul_one_div] at this) s₀ s₁ hs
    have z0 : z 0 = x := by
      simp only [hz]; simp [h₀.1, h₁.1]; module
    have zn : z n = c := by
      simp only [hz]; rw [div_self hn'.ne', h₀.2.1, h₁.2.1]; module
    rwa [z0, zn] at this
  have lim : Tendsto (fun N : ℕ ↦ r₀ ^ 2 + r₁ ^ 2 + 4 * C * s ^ 3 / ((N + 1 : ℕ) : ℝ)) atTop
      (𝓝 (r₀ ^ 2 + r₁ ^ 2 + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact (tendsto_const_div_atTop_nhds_zero_nat (4 * C * s ^ 3)).comp (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact ge_of_tendsto' lim key

/-- Paths between points of `V` staying in `U`, almost realizing the distance. -/
def PathsIn (ψ : E → X) (V U : Set E) (ρ : ℝ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ r, dist (ψ x) (ψ y) < r → r < ρ → ∃ f, IsPathIn ψ U x y r f

/-- **Midpoint convexity of the squared distance in a chart.** -/
theorem two_mul_dist_sq_le (h : ChartBounds ψ U G l C) {V : Set E} {ρ s : ℝ}
    (hV : PathsIn ψ V U ρ) (hρ : ρ ≤ l * s) (hs : (4 * C ^ 2 / l + C) * s ^ 2 ≤ l)
    (hd : ∀ x ∈ V, ∀ y ∈ V, dist (ψ x) (ψ y) < ρ)
    {x c v : E} (hx : x ∈ V) (h₀ : c - v ∈ V) (h₁ : c + v ∈ V) :
    2 * dist (ψ x) (ψ c) ^ 2 ≤ dist (ψ x) (ψ (c - v)) ^ 2 + dist (ψ x) (ψ (c + v)) ^ 2 := by
  have hδ : 0 < min (ρ - dist (ψ x) (ψ (c - v))) (ρ - dist (ψ x) (ψ (c + v))) :=
    lt_min (sub_pos.2 (hd x hx _ h₀)) (sub_pos.2 (hd x hx _ h₁))
  have key := le_of_forall_mem_Ioo (m := 2 * dist (ψ x) (ψ c) ^ 2)
    (f := fun ε : ℝ ↦ (dist (ψ x) (ψ (c - v)) + ε) ^ 2 + (dist (ψ x) (ψ (c + v)) + ε) ^ 2)
    (by fun_prop) hδ fun ε hε ↦ by
      have e₀ := hε.2.trans_le (min_le_left _ _)
      have e₁ := hε.2.trans_le (min_le_right _ _)
      obtain ⟨f₀, hf₀⟩ := hV x hx _ h₀ (dist (ψ x) (ψ (c - v)) + ε) (by linarith [hε.1])
        (by linarith)
      obtain ⟨f₁, hf₁⟩ := hV x hx _ h₁ (dist (ψ x) (ψ (c + v)) + ε) (by linarith [hε.1])
        (by linarith)
      exact h.dist_sq_le_of_path hf₀ hf₁ (by linarith) (by linarith) hs
  simpa only [add_zero] using key

/-- Distances from a point `b` near `w` to the two points `w ± τ³ ξ`, when `b` is at distance `τ²`
from `w`. -/
theorem dist_sq_add_le_of_near (h : ChartBounds ψ U G l C) {b w ξ : E} {τ : ℝ} (hb : b ∈ U)
    (hw : w ∈ U) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hbw : dist (ψ b) (ψ w) = τ ^ 2)
    (hp : w + τ ^ 3 • ξ ∈ U) (hm : w - τ ^ 3 • ξ ∈ U) :
    dist (ψ b) (ψ (w + τ ^ 3 • ξ)) ^ 2 + dist (ψ b) (ψ (w - τ ^ 3 • ξ)) ^ 2 ≤ 2 * τ ^ 4 +
      (2 * C / l ^ 3 + 2 * C * ‖ξ‖ ^ 2 + 2 * C * (1 / l + ‖ξ‖) ^ 3) * τ ^ 6 := by
  have hl := h.l_pos
  have hC := h.C_nonneg
  set u := w - b with hu
  have nu : ‖u‖ ≤ τ ^ 2 / l := by
    have := h.norm_le b hb w hw
    rw [hbw] at this
    rw [le_div_iff₀ hl]; linarith
  have t32 : τ ^ 3 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ.le hτ1 (by norm_num)
  have nξ : ‖τ ^ 3 • ξ‖ ≤ τ ^ 2 * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
  have np : ‖u + τ ^ 3 • ξ‖ ≤ τ ^ 2 * (1 / l + ‖ξ‖) := by
    refine (norm_add_le _ _).trans ((add_le_add nu nξ).trans (le_of_eq (by ring)))
  have nm : ‖u - τ ^ 3 • ξ‖ ≤ τ ^ 2 * (1 / l + ‖ξ‖) := by
    refine (norm_sub_le _ _).trans ((add_le_add nu nξ).trans (le_of_eq (by ring)))
  have g₀ := (abs_le.1 (h.dist_sq b hb w hw)).1
  rw [hbw, ← hu] at g₀
  have gp := (abs_le.1 (h.dist_sq b hb _ hp)).2
  have gm := (abs_le.1 (h.dist_sq b hb _ hm)).2
  rw [show w + τ ^ 3 • ξ - b = u + τ ^ 3 • ξ by rw [hu]; abel] at gp
  rw [show w - τ ^ 3 • ξ - b = u - τ ^ 3 • ξ by rw [hu]; abel] at gm
  have par : G b (u + τ ^ 3 • ξ) (u + τ ^ 3 • ξ) + G b (u - τ ^ 3 • ξ) (u - τ ^ 3 • ξ) =
      2 * G b u u + 2 * τ ^ 6 * G b ξ ξ := by
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have gξ : 2 * τ ^ 6 * G b ξ ξ ≤ 2 * τ ^ 6 * (C * ‖ξ‖ ^ 2) := by
    have := h.upper b hb ξ
    gcongr
  have c₀ : C * ‖u‖ ^ 3 ≤ C * (τ ^ 2 / l) ^ 3 := by gcongr
  have cp : C * ‖u + τ ^ 3 • ξ‖ ^ 3 ≤ C * (τ ^ 2 * (1 / l + ‖ξ‖)) ^ 3 := by gcongr
  have cm : C * ‖u - τ ^ 3 • ξ‖ ^ 3 ≤ C * (τ ^ 2 * (1 / l + ‖ξ‖)) ^ 3 := by gcongr
  have e : (2 * C / l ^ 3 + 2 * C * ‖ξ‖ ^ 2 + 2 * C * (1 / l + ‖ξ‖) ^ 3) * τ ^ 6 =
      2 * (C * (τ ^ 2 / l) ^ 3) + 2 * τ ^ 6 * (C * ‖ξ‖ ^ 2) +
        2 * (C * (τ ^ 2 * (1 / l + ‖ξ‖)) ^ 3) := by
    rw [mul_pow, div_pow]; ring
  have e' : (τ ^ 2) ^ 2 = τ ^ 4 := by ring
  rw [e]
  rw [e'] at g₀
  linarith

/-- Second-order upper bound for the distance from `a` at the end `w` of a minimizing segment. -/
theorem exists_dist_sq_add_le (h : ChartBounds ψ U G l C) {a w : E} {δ : ℝ} (hδ : 0 < δ)
    (hw : w ∈ U) (haw : ∀ θ, 0 < θ → θ < δ → ∃ b ∈ U, dist (ψ a) (ψ b) = δ - θ ∧
      dist (ψ b) (ψ w) = θ) (ξ : E) :
    ∃ A, 0 ≤ A ∧ ∀ τ, 0 < τ → τ ≤ 1 → τ ^ 2 < δ → w + τ ^ 3 • ξ ∈ U → w - τ ^ 3 • ξ ∈ U →
      dist (ψ a) (ψ (w + τ ^ 3 • ξ)) ^ 2 + dist (ψ a) (ψ (w - τ ^ 3 • ξ)) ^ 2 ≤
        2 * δ ^ 2 + A * τ ^ 4 := by
  have hl := h.l_pos
  have hC := h.C_nonneg
  set A := 2 * C / l ^ 3 + 2 * C * ‖ξ‖ ^ 2 + 2 * C * (1 / l + ‖ξ‖) ^ 3 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * (δ + 1), by positivity, fun τ hτ hτ1 hτδ hp hm ↦ ?_⟩
  obtain ⟨b, hb, hab, hbw⟩ := haw (τ ^ 2) (by positivity) hτδ
  have sum2 := h.dist_sq_add_le_of_near hb hw hτ hτ1 hbw hp hm
  rw [← hA] at sum2
  have pp : dist (ψ a) (ψ (w + τ ^ 3 • ξ)) ≤ δ - τ ^ 2 + dist (ψ b) (ψ (w + τ ^ 3 • ξ)) := by
    rw [← hab]; exact dist_triangle _ _ _
  have pm : dist (ψ a) (ψ (w - τ ^ 3 • ξ)) ≤ δ - τ ^ 2 + dist (ψ b) (ψ (w - τ ^ 3 • ξ)) := by
    rw [← hab]; exact dist_triangle _ _ _
  have hqp0 : 0 ≤ dist (ψ b) (ψ (w + τ ^ 3 • ξ)) := dist_nonneg
  have hqm0 : 0 ≤ dist (ψ b) (ψ (w - τ ^ 3 • ξ)) := dist_nonneg
  generalize dist (ψ b) (ψ (w + τ ^ 3 • ξ)) = qp at *
  generalize dist (ψ b) (ψ (w - τ ^ 3 • ξ)) = qm at *
  have sum1 : qp + qm ≤ 2 * τ ^ 2 + A / 2 * τ ^ 4 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h₁ : (qp + qm) ^ 2 ≤ 2 * (qp ^ 2 + qm ^ 2) := by linarith [sq_nonneg (qp - qm)]
    have e : (2 * τ ^ 2 + A / 2 * τ ^ 4) ^ 2 =
        2 * (2 * τ ^ 4 + A * τ ^ 6) + (A / 2 * τ ^ 4) ^ 2 := by ring
    rw [e]
    linarith [sq_nonneg (A / 2 * τ ^ 4)]
  have dt : 0 < δ - τ ^ 2 := by linarith
  calc dist (ψ a) (ψ (w + τ ^ 3 • ξ)) ^ 2 + dist (ψ a) (ψ (w - τ ^ 3 • ξ)) ^ 2
      ≤ (δ - τ ^ 2 + qp) ^ 2 + (δ - τ ^ 2 + qm) ^ 2 := by gcongr
    _ = 2 * (δ - τ ^ 2) ^ 2 + 2 * (δ - τ ^ 2) * (qp + qm) + (qp ^ 2 + qm ^ 2) := by ring
    _ ≤ 2 * (δ - τ ^ 2) ^ 2 + 2 * (δ - τ ^ 2) * (2 * τ ^ 2 + A / 2 * τ ^ 4) +
        (2 * τ ^ 4 + A * τ ^ 6) := by gcongr
    _ = 2 * δ ^ 2 + (δ - τ ^ 2) * A * τ ^ 4 + A * τ ^ 6 := by ring
    _ ≤ 2 * δ ^ 2 + δ * A * τ ^ 4 + A * τ ^ 4 := by
        have h64 : τ ^ 6 ≤ τ ^ 4 := pow_le_pow_of_le_one hτ.le hτ1 (by norm_num)
        have h2 : δ - τ ^ 2 ≤ δ := by linarith [sq_nonneg τ]
        gcongr
    _ = 2 * δ ^ 2 + A * (δ + 1) * τ ^ 4 := by ring

/-- Weighted sum of squared distances to `x` and `e` is bounded below along small steps. -/
theorem le_weighted_of_overlap (h : ChartBounds ψ U G l C) {V : Set E} {ρ s : ℝ}
    (hV : PathsIn ψ V U ρ) (hρ : ρ ≤ l * s) (hs : (4 * C ^ 2 / l + C) * s ^ 2 ≤ l)
    (hd : ∀ x ∈ V, ∀ y ∈ V, dist (ψ x) (ψ y) < ρ) {x a w e ζ : E} {δ B : ℝ} (hδ : 0 < δ)
    (hx : x ∈ V) (hp : w + ζ ∈ V) (hm : w - ζ ∈ V)
    (hxa : dist (ψ x) (ψ a) + δ = dist (ψ x) (ψ w)) (hae : dist (ψ a) (ψ e) = 2 * δ)
    (hB : dist (ψ a) (ψ (w + ζ)) ^ 2 + dist (ψ a) (ψ (w - ζ)) ^ 2 ≤ 2 * δ ^ 2 + B) :
    dist (ψ x) (ψ w) + δ - B / δ ≤
      dist (ψ x) (ψ (w + ζ)) ^ 2 / dist (ψ x) (ψ w) + dist (ψ e) (ψ (w + ζ)) ^ 2 / δ := by
  have k1 := h.two_mul_dist_sq_le hV hρ hs hd hx hm hp
  have hxa0 : 0 ≤ dist (ψ x) (ψ a) := dist_nonneg
  have t₁ := dist_triangle (ψ x) (ψ a) (ψ (w - ζ))
  have t₂ := dist_triangle (ψ a) (ψ (w + ζ)) (ψ e)
  rw [hae, dist_comm (ψ (w + ζ)) (ψ e)] at t₂
  have n₁ : 0 ≤ dist (ψ x) (ψ (w - ζ)) := dist_nonneg
  have n₂ : 0 ≤ dist (ψ a) (ψ (w - ζ)) := dist_nonneg
  have n₃ : 0 ≤ dist (ψ a) (ψ (w + ζ)) := dist_nonneg
  have n₄ : 0 ≤ dist (ψ e) (ψ (w + ζ)) := dist_nonneg
  generalize dist (ψ x) (ψ w) = L at *
  generalize dist (ψ x) (ψ (w - ζ)) = X₀ at *
  generalize dist (ψ x) (ψ (w + ζ)) = X₁ at *
  generalize dist (ψ a) (ψ (w - ζ)) = A₀ at *
  generalize dist (ψ a) (ψ (w + ζ)) = A₁ at *
  generalize dist (ψ e) (ψ (w + ζ)) = E₁ at *
  generalize dist (ψ x) (ψ a) = K at *
  have hL : δ ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  -- comparison of the distances from `x` and from `a`
  have c₁ : X₀ ^ 2 / L ≤ L + (A₀ ^ 2 / δ - δ) := by
    have e₁ : X₀ ^ 2 ≤ (L + (A₀ - δ)) ^ 2 := by
      apply pow_le_pow_left₀ n₁; linarith
    have e₂ : (A₀ - δ) ^ 2 / L ≤ (A₀ - δ) ^ 2 / δ := by gcongr
    calc X₀ ^ 2 / L ≤ (L + (A₀ - δ)) ^ 2 / L := by gcongr
      _ = L + 2 * (A₀ - δ) + (A₀ - δ) ^ 2 / L := by field_simp; ring
      _ ≤ L + 2 * (A₀ - δ) + (A₀ - δ) ^ 2 / δ := by gcongr
      _ = L + (A₀ ^ 2 / δ - δ) := by field_simp; ring
  have c₂ : 2 * L - X₀ ^ 2 / L ≤ X₁ ^ 2 / L := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hL0]; linarith
  have c₃ : 2 * δ - A₁ ^ 2 / δ ≤ E₁ ^ 2 / δ := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hδ]
    have : (2 * δ) ^ 2 ≤ (A₁ + E₁) ^ 2 := by apply pow_le_pow_left₀ (by positivity) t₂
    linarith [sq_nonneg (A₁ - E₁)]
  have c₄ : A₀ ^ 2 / δ + A₁ ^ 2 / δ ≤ 2 * δ + B / δ := by
    rw [← add_div, div_le_iff₀ hδ, add_mul, div_mul_cancel₀ _ hδ.ne']; linarith
  linarith

/-- **Overlapping minimizing segments concatenate.** -/
theorem add_le_dist_of_overlap (h : ChartBounds ψ U G l C) {V : Set E} (hVU : V ⊆ U)
    (hVo : IsOpen V) (hVc : Convex ℝ V) {ρ s : ℝ}
    (hV : PathsIn ψ V U ρ) (hρ : ρ ≤ l * s) (hs : (4 * C ^ 2 / l + C) * s ^ 2 ≤ l)
    (hd : ∀ x ∈ V, ∀ y ∈ V, dist (ψ x) (ψ y) < ρ) {x a w e : E} {δ r₁ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ V) (hw : w ∈ V) (he : e ∈ V)
    (hxa : dist (ψ x) (ψ a) + δ = dist (ψ x) (ψ w))
    (hwe : dist (ψ w) (ψ e) = δ) (hae : dist (ψ a) (ψ e) = 2 * δ)
    (haw : ∀ θ, 0 < θ → θ < δ → ∃ b ∈ U, dist (ψ a) (ψ b) = δ - θ ∧ dist (ψ b) (ψ w) = θ)
    (hr₁ : dist (ψ x) (ψ e) < r₁)
    (hxe : ∀ r, dist (ψ x) (ψ e) < r → r < r₁ → ∃ f, IsPathIn ψ V x e r f) :
    dist (ψ x) (ψ w) + δ ≤ dist (ψ x) (ψ e) := by
  set L := dist (ψ x) (ψ w) with hLdef
  have hL : δ ≤ L := by linarith [dist_nonneg (x := ψ x) (y := ψ a)]
  have hL0 : 0 < L := by linarith
  set H : E → ℝ := fun m ↦ dist (ψ x) (ψ m) ^ 2 / L + dist (ψ e) (ψ m) ^ 2 / δ with hH
  have Hw : H w = L + δ := by
    simp only [hH]
    rw [← hLdef, dist_comm (ψ e), hwe]
    field_simp
  -- `H` is convex along the segments from `w`
  have seg : ∀ m ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, w + t • (m - w) ∈ V := fun m hm t ht ↦
    hVc.add_smul_sub_mem hw hm ht
  have conv : ∀ m ∈ V, ∀ k : ℕ,
      H (w + (1 / 2 : ℝ) ^ k • (m - w)) - (L + δ) ≤ (1 / 2 : ℝ) ^ k * (H m - (L + δ)) := by
    intro m hm k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ∈ Icc (0 : ℝ) 1 := fun k ↦
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      set ζ := (1 / 2 : ℝ) ^ (k + 1) • (m - w) with hζ
      have e₀ : w + ζ - ζ = w := by abel
      have e₁ : w + ζ + ζ = w + (1 / 2 : ℝ) ^ k • (m - w) := by
        rw [hζ, pow_succ]; module
      have m₀ : w + ζ - ζ ∈ V := by rw [e₀]; exact hw
      have m₁ : w + ζ + ζ ∈ V := by rw [e₁]; exact seg m hm _ (hk k)
      have kx := h.two_mul_dist_sq_le hV hρ hs hd hx m₀ m₁
      have ke := h.two_mul_dist_sq_le hV hρ hs hd he m₀ m₁
      rw [e₀, e₁] at kx ke
      have : 2 * H (w + ζ) ≤ H w + H (w + (1 / 2 : ℝ) ^ k • (m - w)) := by
        simp only [hH]
        have a₁ := div_le_div_of_nonneg_right kx hL0.le
        have a₂ := div_le_div_of_nonneg_right ke hδ.le
        rw [add_div, mul_div_assoc] at a₁ a₂
        linarith
      rw [Hw] at this
      rw [pow_succ]
      linarith
  -- hence `w` minimizes `H` on `V`
  have hmin : ∀ m ∈ V, L + δ ≤ H m := by
    intro m hm
    obtain ⟨A, hA, hAle⟩ := h.exists_dist_sq_add_le hδ (hVU hw) haw (m - w)
    have lim0 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have evp : ∀ᶠ j : ℕ in atTop, w + ((1 / 2 : ℝ) ^ j) ^ 3 • (m - w) ∈ V := by
      have : Tendsto (fun j : ℕ ↦ w + ((1 / 2 : ℝ) ^ j) ^ 3 • (m - w)) atTop (𝓝 w) := by
        have := ((lim0.pow 3).smul_const (m - w)).const_add w
        simpa using this
      exact this.eventually (hVo.mem_nhds hw)
    have evm : ∀ᶠ j : ℕ in atTop, w - ((1 / 2 : ℝ) ^ j) ^ 3 • (m - w) ∈ V := by
      have : Tendsto (fun j : ℕ ↦ w - ((1 / 2 : ℝ) ^ j) ^ 3 • (m - w)) atTop (𝓝 w) := by
        have := ((lim0.pow 3).smul_const (m - w)).const_sub w
        simpa using this
      exact this.eventually (hVo.mem_nhds hw)
    have evδ : ∀ᶠ j : ℕ in atTop, ((1 / 2 : ℝ) ^ j) ^ 2 < δ := by
      have := lim0.pow 2
      rw [zero_pow two_ne_zero] at this
      exact this.eventually (Iio_mem_nhds hδ)
    have ev : ∀ᶠ j : ℕ in atTop, L + δ - A / δ * (1 / 2 : ℝ) ^ j ≤ H m := by
      filter_upwards [evp, evm, evδ] with j hp hm' hj
      have τ0 : (0 : ℝ) < (1 / 2) ^ j := by positivity
      have τ1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have lo := h.le_weighted_of_overlap hV hρ hs hd hδ hx hp hm' hxa hae
        (hAle _ τ0 τ1 hj (hVU hp) (hVU hm'))
      have up := conv m hm (3 * j)
      rw [show (1 / 2 : ℝ) ^ (3 * j) = ((1 / 2 : ℝ) ^ j) ^ 3 by rw [← pow_mul, mul_comm]] at up
      generalize (1 / 2 : ℝ) ^ j = τ at *
      simp only [hH] at up ⊢
      have fin : -(A * τ ^ 4 / δ) ≤ τ ^ 3 *
          (dist (ψ x) (ψ m) ^ 2 / L + dist (ψ e) (ψ m) ^ 2 / δ - (L + δ)) := by linarith
      have e : -(A * τ ^ 4 / δ) = τ ^ 3 * (-(A / δ * τ)) := by ring
      rw [e] at fin
      have := le_of_mul_le_mul_left fin (by positivity)
      linarith
    have lim : Tendsto (fun j : ℕ ↦ L + δ - A / δ * (1 / 2 : ℝ) ^ j) atTop
        (𝓝 (L + δ - A / δ * 0)) := (lim0.const_mul _).const_sub _
    rw [mul_zero, sub_zero] at lim
    exact le_of_tendsto lim ev
  -- evaluate at the point dividing an almost shortest path from `x` to `e`
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨r', hr', hr'2⟩ := exists_between (lt_min hr hr₁)
  have hr'r : r' < r := hr'2.trans_le (min_le_left _ _)
  obtain ⟨f, f0, f1, fV, fd⟩ := hxe r' hr' (hr'2.trans_le (min_le_right _ _))
  have r0 : 0 ≤ r' := dist_nonneg.trans hr'.le
  have hLδ : 0 < L + δ := by linarith
  have ht : L / (L + δ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hLδ]; linarith⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have d₁ := fd 0 h01 _ ht
  have d₂ := fd 1 h11 _ ht
  rw [f0, zero_sub, abs_neg, abs_of_nonneg ht.1] at d₁
  rw [f1, abs_of_nonneg (by linarith [ht.2]), show 1 - L / (L + δ) = δ / (L + δ) by
    field_simp; ring] at d₂
  have := hmin _ (fV _ ht)
  simp only [hH] at this
  have b₁ : dist (ψ x) (ψ (f (L / (L + δ)))) ^ 2 / L ≤ (r' * (L / (L + δ))) ^ 2 / L := by gcongr
  have b₂ : dist (ψ e) (ψ (f (L / (L + δ)))) ^ 2 / δ ≤ (r' * (δ / (L + δ))) ^ 2 / δ := by gcongr
  have e : (r' * (L / (L + δ))) ^ 2 / L + (r' * (δ / (L + δ))) ^ 2 / δ = r' ^ 2 / (L + δ) := by
    field_simp
  have fin : (L + δ) ^ 2 ≤ r' ^ 2 := by
    have : L + δ ≤ r' ^ 2 / (L + δ) := by linarith
    rw [le_div_iff₀ hLδ] at this
    linarith
  exact (le_of_sq_le_sq fin r0).trans hr'r.le

/-- **The distance function from `x` has slope one.** If `x` and `y` are joined by a shortest path
in `U`, then the distance from `x` increases at almost unit rate from `y` to some point `y'`
arbitrarily close to `y`. -/
theorem exists_dist_add_le (h : ChartBounds ψ U G l C) {V : Set E} (hVU : V ⊆ U)
    (hVo : IsOpen V) {ρ s : ℝ}
    (hV : PathsIn ψ V U ρ) (hρ : ρ ≤ l * s) (hs : (4 * C ^ 2 / l + C) * s ^ 2 ≤ l)
    (hd : ∀ x ∈ V, ∀ y ∈ V, dist (ψ x) (ψ y) < ρ) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : 0 < dist (ψ x) (ψ y))
    (hay : ∀ θ, 0 < θ → θ < dist (ψ x) (ψ y) → ∃ a ∈ U,
      dist (ψ x) (ψ a) = dist (ψ x) (ψ y) - θ ∧ dist (ψ a) (ψ y) = θ)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) :
    ∃ y' ∈ V, dist (ψ y) (ψ y') < η ∧ dist (ψ x) (ψ y) < dist (ψ x) (ψ y') ∧
      (1 - ε) * dist (ψ y) (ψ y') ≤ dist (ψ x) (ψ y') - dist (ψ x) (ψ y) := by
  have hl := h.l_pos
  have hC := h.C_nonneg
  set D := dist (ψ x) (ψ y) with hD
  set K := C / l ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hVo y hy
  -- conditions on the step `θ`
  have ev₁ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ / l < r :=
    eventually_lt_of_continuous (by fun_prop) (by simpa using r0)
  have ev₂ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < D := eventually_lt_of_continuous (by fun_prop) hxy
  have ev₃ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ * (1 + K * θ) < η :=
    eventually_lt_of_continuous (by fun_prop) (by simpa using hη)
  have ev₄ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ * (1 + ((1 - ε) * (1 + K * θ)) ^ 2)
      - 2 * D * (1 - (1 - ε) * (1 + K * θ)) < 0 := by
    refine eventually_lt_of_continuous (by fun_prop) ?_
    have : 0 < 2 * D * ε := by positivity
    linarith
  obtain ⟨θ, h₁, h₂, h₃, h₄, h₀⟩ :=
    (ev₁.and (ev₂.and (ev₃.and (ev₄.and self_mem_nhdsWithin)))).exists
  have θ0 : 0 < θ := h₀
  obtain ⟨a, haU, hxa, hayθ⟩ := hay θ θ0 h₂
  set u := y - a with hu
  have nu : ‖u‖ ≤ θ / l := by
    have := h.norm_le a haU y (hVU hy)
    rw [hayθ] at this
    rw [le_div_iff₀ hl]; linarith
  have haV : y - u ∈ V := hr (by
    rw [mem_ball, dist_eq_norm, show y - u - y = -u by abel, norm_neg]
    exact nu.trans_lt h₁)
  have hy'V : y + u ∈ V := hr (by
    rw [mem_ball, dist_eq_norm, show y + u - y = u by abel]
    exact nu.trans_lt h₁)
  have ea : y - u = a := by rw [hu]; abel
  have k1 := h.two_mul_dist_sq_le hV hρ hs hd hx haV hy'V
  rw [ea, hxa, ← hD] at k1
  -- the step has length almost `θ`
  have g₁ := (abs_le.1 (h.dist_sq y (hVU hy) _ (hVU hy'V))).2
  have g₂ := (abs_le.1 (h.dist_sq y (hVU hy) a haU)).1
  rw [show y + u - y = u by abel] at g₁
  rw [show a - y = -u by rw [hu]; abel, norm_neg, dist_comm, hayθ, map_neg, map_neg, neg_apply,
    neg_neg] at g₂
  have cu : C * ‖u‖ ^ 3 ≤ K * θ ^ 3 := by
    calc C * ‖u‖ ^ 3 ≤ C * (θ / l) ^ 3 := by gcongr
      _ = K * θ ^ 3 := by rw [hK]; field_simp
  have step : dist (ψ y) (ψ (y + u)) ≤ θ * (1 + K * θ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : (θ * (1 + K * θ)) ^ 2 = θ ^ 2 + 2 * (K * θ ^ 3) + (K * θ ^ 2) ^ 2 := by ring
    rw [e]
    linarith [sq_nonneg (K * θ ^ 2)]
  have main : D + (1 - ε) * (θ * (1 + K * θ)) ≤ dist (ψ x) (ψ (y + u)) := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    have e₁ : D ^ 2 + 2 * D * θ - θ ^ 2 ≤ dist (ψ x) (ψ (y + u)) ^ 2 := by linarith
    refine le_trans ?_ e₁
    have e₂ : D ^ 2 + 2 * D * θ - θ ^ 2 - (D + (1 - ε) * (θ * (1 + K * θ))) ^ 2 =
        -(θ * (θ * (1 + ((1 - ε) * (1 + K * θ)) ^ 2) - 2 * D * (1 - (1 - ε) * (1 + K * θ)))) := by
      ring
    have e₃ : 0 ≤ -(θ * (θ * (1 + ((1 - ε) * (1 + K * θ)) ^ 2)
        - 2 * D * (1 - (1 - ε) * (1 + K * θ)))) := by
      have := mul_nonpos_of_nonneg_of_nonpos θ0.le h₄.le
      linarith
    linarith
  have hε' : 0 < 1 - ε := by linarith
  refine ⟨y + u, hy'V, step.trans_lt h₃, ?_, ?_⟩
  · have : 0 < (1 - ε) * (θ * (1 + K * θ)) := by positivity
    linarith
  · have : (1 - ε) * dist (ψ y) (ψ (y + u)) ≤ (1 - ε) * (θ * (1 + K * θ)) := by gcongr
    linarith

end ChartBounds

/-- If the distance from `x` can be increased at almost unit rate from every point of a compact
ball around `z`, then some point of the boundary of the ball continues a shortest path from `x` to
`z`. -/
theorem exists_dist_eq_add_of_slope {X : Type*} [PseudoMetricSpace X] {x z : X} {h : ℝ}
    (hh : 0 < h) (hc : IsCompact (closedBall z h))
    (slope : ∀ y ∈ closedBall z h, ∀ ε, 0 < ε → ε < 1 → ∀ η, 0 < η → ∃ y',
      dist y y' < η ∧ dist x y < dist x y' ∧ (1 - ε) * dist y y' ≤ dist x y' - dist x y) :
    ∃ y, dist z y = h ∧ dist x y = dist x z + h := by
  have hz : z ∈ closedBall z h := mem_closedBall_self hh.le
  have hcont : Continuous fun y ↦ dist x y := by fun_prop
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn ⟨z, hz⟩ hcont.continuousOn
  have key : ∀ ε, 0 < ε → ε < 1 → dist x z + (1 - ε) * h ≤ dist x y := by
    intro ε hε hε1
    set Y := closedBall z h ∩ {y | (1 - ε) * dist z y ≤ dist x y - dist x z} with hY
    have hYc : IsCompact Y := hc.inter_right (isClosed_le (by fun_prop) (by fun_prop))
    obtain ⟨p, hp, hpmax⟩ := hYc.exists_isMaxOn ⟨z, hz, by simp⟩ hcont.continuousOn
    have hpz : dist z p ≤ h := by rw [dist_comm]; exact hp.1
    have hph : dist z p = h := by
      by_contra hne
      have hlt : dist z p < h := lt_of_le_of_ne hpz hne
      obtain ⟨p', h₁, h₂, h₃⟩ := slope p hp.1 ε hε hε1 (h - dist z p) (sub_pos.2 hlt)
      have tri := dist_triangle z p p'
      have hp' : p' ∈ Y := by
        refine ⟨by rw [mem_closedBall, dist_comm]; linarith, ?_⟩
        have h₄ : (1 - ε) * dist z p ≤ dist x p - dist x z := hp.2
        have h₅ : (1 - ε) * dist z p' ≤ (1 - ε) * (dist z p + dist p p') :=
          mul_le_mul_of_nonneg_left tri (by linarith)
        change (1 - ε) * dist z p' ≤ dist x p' - dist x z
        linarith
      exact absurd (hpmax hp') (not_le.2 h₂)
    have h₄ : (1 - ε) * dist z p ≤ dist x p - dist x z := hp.2
    have h₅ : dist x p ≤ dist x y := hmax hp.1
    rw [hph] at h₄
    linarith
  have hge : dist x z + h ≤ dist x y := by
    have := le_of_forall_mem_Ioo (f := fun ε : ℝ ↦ -(dist x z + (1 - ε) * h)) (m := -dist x y)
      (by fun_prop) one_pos fun ε hε ↦ neg_le_neg (key ε hε.1 hε.2)
    simpa using this
  have hzy : dist z y ≤ h := by rw [dist_comm]; exact hy
  have tri := dist_triangle x z y
  exact ⟨y, by linarith, by linarith⟩

end ChartBounds

/-! ### The distance of a Riemannian manifold in a chart -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*}

section Lipschitz

variable [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The length of a `C¹` path bounds the variation along it of a `C¹` map with bounded
derivative. -/
theorem enorm_sub_le_mul_pathELength {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Set M} (hN : IsOpen N) {f : M → F} (hf : ContMDiffOn I 𝓘(ℝ, F) 1 f N) {K : ℝ≥0}
    (hK : ∀ m ∈ N, ∀ ξ : TangentSpace I m, ‖mvfderiv I f m ξ‖ₑ ≤ K * ‖ξ‖ₑ)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hγN : ∀ t ∈ Icc a b, γ t ∈ N) :
    ‖f (γ b) - f (γ a)‖ₑ ≤ K * pathELength I γ a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hC : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 (f ∘ γ) (Icc a b) := hf.comp hγ hγN
  calc ‖f (γ b) - f (γ a)‖ₑ
      ≤ ∫⁻ t in Icc a b, ‖derivWithin (f ∘ γ) (Icc a b) t‖ₑ :=
        eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
          (contMDiffOn_iff_contDiffOn.1 hC) hab
    _ ≤ ∫⁻ t in Icc a b, K * ‖mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t 1‖ₑ := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        have hfa : MDifferentiableAt I 𝓘(ℝ, F) f (γ t) :=
          (hf.contMDiffAt (hN.mem_nhds (hγN t ht))).mdifferentiableAt one_ne_zero
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) t := by
          rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc hlt t ht
        have e := mvfderiv_comp_mfderivWithin (I := I) t hfa
          (hγ.mdifferentiableOn one_ne_zero t ht) hu
        have e' : derivWithin (f ∘ γ) (Icc a b) t =
            mvfderiv I f (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t 1) := by
          rw [← ContinuousLinearMap.comp_apply, ← e, mvfderivWithin_eq_fderivWithin]
          rfl
        rw [e']
        exact hK _ (hγN t ht) _
    _ = K * pathELength I γ a b := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          pathELength_eq_lintegral_mfderivWithin_Icc]

end Lipschitz

section Metric

variable [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- A `C¹` map with derivative bounded by `K` on a ball around `m` is `K`-Lipschitz at `m`. -/
theorem enorm_sub_le_of_edist_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {m m' : M} {r : ℝ≥0∞} (hr : edist m m' < r)
    (hf : ContMDiffOn I 𝓘(ℝ, F) 1 f (eball m r)) {K : ℝ≥0}
    (hK : ∀ q ∈ eball m r, ∀ ξ : TangentSpace I q, ‖mvfderiv I f q ξ‖ₑ ≤ K * ‖ξ‖ₑ) :
    ‖f m' - f m‖ₑ ≤ K * r := by
  have hr' := hr
  rw [IsRiemannianManifold.out (I := I) m m'] at hr'
  obtain ⟨γ, h0, h1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr' zero_lt_one
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ eball m r := by
    intro t ht
    rw [mem_eball, edist_comm, IsRiemannianManifold.out (I := I) m (γ t)]
    calc riemannianEDist I m (γ t) ≤ pathELength I γ 0 t :=
          riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl ht.1
      _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl ht.2
      _ < r := hlen
  have := enorm_sub_le_mul_pathELength isOpen_eball hf hK zero_le_one hγ.contMDiffOn hmem
  rw [h0, h1] at this
  exact this.trans (by gcongr)

end Metric

section Chart

open scoped ContDiff

/-- **The metric in a chart.** The metric of a smooth Riemannian manifold without boundary, read in
the chart at `p`. -/
theorem exists_metric_extChartAt [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M) :
    ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, ContDiffOn ℝ ∞ G (extChartAt I p).target ∧
      (∀ x ∈ (extChartAt I p).target, ∀ v w : E, G x v w =
        inner ℝ (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm x v)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm x w)) := by
  obtain ⟨g, hg, hinner⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
      (E := fun x : M ↦ TangentSpace I x)
  let g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    { inner := g
      symm := fun b v w ↦ by rw [← hinner, ← hinner, real_inner_comm]
      pos := fun b v hv ↦ by rw [← hinner]; exact real_inner_self_pos.2 hv
      isVonNBounded := fun b ↦ by
        have : {v : TangentSpace I b | g b v v < 1} = ball 0 1 := by
          ext v
          rw [mem_ofPred_eq, ← hinner, real_inner_self_eq_norm_sq, mem_ball_zero_iff,
            sq_lt_one_iff₀ (norm_nonneg _)]
        rw [this]
        exact NormedSpace.isVonNBounded_ball ℝ (TangentSpace I b) 1
      contMDiff := hg }
  refine ⟨metricInCoordinates g' (chartAt H p),
    contDiffOn_metricInCoordinates g' (IsManifold.chart_mem_maximalAtlas p), fun x hx v w ↦ ?_⟩
  have hT : (extChartAt I p).target ∈ 𝓝 x := (isOpen_extChartAt_target p).mem_nhds hx
  have e := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, E)) (I' := I) (f := (extChartAt I p).symm) hT
  rw [metricInCoordinates_apply, ← e]
  exact (hinner _ _ _).symm

/-- A `C²` map is locally Lipschitz, with quadratically small second differences. -/
theorem exists_lipschitz_second_difference {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : E → F} {c : E} (hG : ContDiffAt ℝ 2 G c) :
    ∃ ρ > 0, ∃ K ≥ (0 : ℝ),
      (∀ x ∈ ball c ρ, ∀ y ∈ ball c ρ, ‖G x - G y‖ ≤ K * ‖x - y‖) ∧
      ∀ x h, x - h ∈ ball c ρ → x + h ∈ ball c ρ →
        ‖G (x + h) + G (x - h) - (2 : ℝ) • G x‖ ≤ K * ‖h‖ ^ 2 := by
  obtain ⟨K₁, t₁, ht₁, hK₁⟩ := (hG.of_le one_le_two).exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, hK₂⟩ :=
    (hG.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ 2 G y := hG.eventually (by simp)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem ht₁ ht₂) hd)
  have h₁ : ∀ x ∈ ball c ρ, x ∈ t₁ := fun x hx ↦ (hsub hx).1.1
  have h₂ : ∀ x ∈ ball c ρ, x ∈ t₂ := fun x hx ↦ (hsub hx).1.2
  have h₃ : ∀ x ∈ ball c ρ, DifferentiableAt ℝ G x := fun x hx ↦
    ContDiffAt.differentiableAt (hsub hx).2 two_ne_zero
  refine ⟨ρ, hρ, max K₁ (2 * K₂), by positivity, fun x hx y hy ↦ ?_, fun x h hm hp ↦ ?_⟩
  · have := hK₁.norm_sub_le (h₁ x hx) (h₁ y hy)
    exact this.trans (by gcongr; exact le_max_left _ _)
  · have hconv := convex_ball c ρ
    have hx : x ∈ ball c ρ := by
      have := hconv hm hp (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      convert this using 1
      module
    -- first-order Taylor estimate at `x`
    have taylor : ∀ k, x + k ∈ ball c ρ → ‖k‖ = ‖h‖ →
        ‖G (x + k) - G x - fderiv ℝ G x k‖ ≤ K₂ * ‖h‖ * ‖h‖ := by
      intro k hk hkh
      have :=
        (hconv.inter (convex_closedBall x ‖h‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := G) (f' := fderiv ℝ G) (φ := fderiv ℝ G x) (C := K₂ * ‖h‖) (x := x) (y := x + k)
        (fun z (hz : z ∈ ball c ρ ∩ closedBall x ‖h‖) ↦
          (h₃ z hz.1).hasFDerivAt.hasFDerivWithinAt)
        (fun z (hz : z ∈ ball c ρ ∩ closedBall x ‖h‖) ↦
          (hK₂.norm_sub_le (h₂ z hz.1) (h₂ x hx)).trans (by
            gcongr; exact mem_closedBall_iff_norm.1 hz.2))
        ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
        ⟨hk, by rw [mem_closedBall_iff_norm, add_sub_cancel_left, hkh]⟩
      rwa [add_sub_cancel_left, hkh] at this
    have a := taylor h hp rfl
    have b := taylor (-h) (by rwa [← sub_eq_add_neg]) (norm_neg h)
    rw [← sub_eq_add_neg, map_neg] at b
    have e : G (x + h) + G (x - h) - (2 : ℝ) • G x =
        (G (x + h) - G x - fderiv ℝ G x h) + (G (x - h) - G x - -fderiv ℝ G x h) := by module
    calc ‖G (x + h) + G (x - h) - (2 : ℝ) • G x‖ ≤ K₂ * ‖h‖ * ‖h‖ + K₂ * ‖h‖ * ‖h‖ := by
          rw [e]; exact (norm_add_le _ _).trans (add_le_add a b)
      _ = 2 * K₂ * ‖h‖ ^ 2 := by ring
      _ ≤ max K₁ (2 * K₂) * ‖h‖ ^ 2 := by gcongr; exact le_max_right _ _

/-- The distance between the endpoints of a segment read in a chart is at most the supremum of the
speeds. -/
theorem edist_extChartAt_symm_le [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {p : M} {u w : E} {R : ℝ≥0∞}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, u + t • w ∈ (extChartAt I p).target)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (u + t • w) w :
        TangentSpace I ((extChartAt I p).symm (u + t • w)))‖ₑ ≤ R) :
    edist ((extChartAt I p).symm u) ((extChartAt I p).symm (u + w)) ≤ R := by
  set ψ := (extChartAt I p).symm with hψ
  set line : ℝ → E := fun t ↦ u + t • w with hline
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (ψ ∘ line) (Icc 0 1) := by
    refine ((contMDiffOn_extChartAt_symm (n := 1) p).comp (t := (extChartAt I p).target) ?_ hseg)
    exact (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
  have hle := riemannianEDist_le_pathELength (I := I) hsm (x := ψ u) (y := ψ (u + w))
    (by simp [hline]) (by simp [hline]) zero_le_one
  rw [IsRiemannianManifold.out (I := I)]
  refine hle.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I (ψ ∘ line) t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, R := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        have h₁ : MDifferentiableAt 𝓘(ℝ, E) I ψ (line t) :=
          ((contMDiffOn_extChartAt_symm (n := 1) p).contMDiffAt
            ((isOpen_extChartAt_target p).mem_nhds (hseg t ht))).mdifferentiableAt one_ne_zero
        have h₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) line t
            (ContinuousLinearMap.toSpanSingleton ℝ w) := by
          have : HasDerivAt line w t := by
            simpa [hline] using ((hasDerivAt_id t).smul_const w).const_add u
          exact this.hasFDerivAt.hasMFDerivAt
        have h₃ := (h₁.hasMFDerivAt.comp t h₂).mfderiv
        rw [h₃]
        have h₄ : ((mfderiv 𝓘(ℝ, E) I ψ (line t)).comp
            (ContinuousLinearMap.toSpanSingleton ℝ w)) (1 : ℝ) =
            mfderiv 𝓘(ℝ, E) I ψ (line t) w :=
          congrArg (mfderiv 𝓘(ℝ, E) I ψ (line t)) (one_smul ℝ w)
        exact (congrArg (fun ξ ↦ ‖ξ‖ₑ) h₄).le.trans (hR t ht)
    _ = R := by simp

/-- A positive definite bilinear form on a finite-dimensional space is bounded below. -/
theorem exists_pos_mul_sq_le [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ μ > 0, ∀ v, μ * ‖v‖ ^ 2 ≤ B v v := by
  by_cases hE : ∃ v : E, v ≠ 0
  · obtain ⟨v₀, hv₀⟩ := hE
    have hne : (sphere (0 : E) 1).Nonempty :=
      ⟨(‖v₀‖⁻¹ : ℝ) • v₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]⟩
    have hcont : Continuous fun v : E ↦ B v v := by fun_prop
    obtain ⟨e, he, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont.continuousOn
    have he0 : e ≠ 0 := by
      rintro rfl
      simp at he
    refine ⟨B e e, hB e he0, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have hmem : (‖v‖⁻¹ : ℝ) • v ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have h₁ : B e e ≤ B ((‖v‖⁻¹ : ℝ) • v) ((‖v‖⁻¹ : ℝ) • v) := hmin hmem
      have h₂ : B ((‖v‖⁻¹ : ℝ) • v) ((‖v‖⁻¹ : ℝ) • v) = B v v / ‖v‖ ^ 2 := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        field_simp
      rw [h₂, le_div_iff₀ (by positivity)] at h₁
      exact h₁
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have : v = 0 := by by_contra h; exact hE ⟨v, h⟩
    simp [this]

section MetricSpace

variable [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- A `C¹` map with derivative bounded by `K` on a ball around `m` is `K`-Lipschitz at `m`. -/
theorem norm_sub_le_of_dist_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {m m' : M} {r K : ℝ} (hr : dist m m' < r) (hK0 : 0 ≤ K)
    (hf : ContMDiffOn I 𝓘(ℝ, F) 1 f (ball m r))
    (hK : ∀ q ∈ ball m r, ∀ ξ : TangentSpace I q, ‖mvfderiv I f q ξ‖ ≤ K * ‖ξ‖) :
    ‖f m' - f m‖ ≤ K * r := by
  have hr0 : 0 < r := dist_nonneg.trans_lt hr
  lift K to ℝ≥0 using hK0
  have h := enorm_sub_le_of_edist_lt (I := I) (f := f) (m := m) (m' := m')
    (r := ENNReal.ofReal r) (K := K)
    (by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 hr)
    (by rwa [eball_ofReal]) (by
      rw [eball_ofReal]
      intro q hq ξ
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
      exact ENNReal.ofReal_le_ofReal (hK q hq ξ))
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

variable [IsManifold I ∞ M] [I.Boundaryless]

/-- Upper bound for the squared distance in a chart, along a segment. -/
theorem dist_sq_extChartAt_symm_le {p : M} {u w : E} {Q : ℝ} (hQ : 0 ≤ Q)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, u + t • w ∈ (extChartAt I p).target)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (u + t • w) w :
        TangentSpace I ((extChartAt I p).symm (u + t • w)))‖ ^ 2 ≤ Q) :
    dist ((extChartAt I p).symm u) ((extChartAt I p).symm (u + w)) ^ 2 ≤ Q := by
  have h := edist_extChartAt_symm_le (I := I) (p := p) (R := ENNReal.ofReal √Q) hseg
    fun t ht ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (hle t ht))
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at h
  calc dist ((extChartAt I p).symm u) ((extChartAt I p).symm (u + w)) ^ 2 ≤ √Q ^ 2 := by gcongr
    _ = Q := Real.sq_sqrt hQ

omit [I.Boundaryless] in
/-- Lower bound for the distance in a chart. If the form `g`, applied to the derivative of the chart
at each point of the ball of radius `r` around the point `u`, is at most `S ^ 2` times the squared
norm, then `g w w` is at most `(S * r) ^ 2` for every point `u + w` of this ball. -/
theorem metric_le_of_dist_lt {p : M} {u w : E} {r S : ℝ} (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hu : u ∈ (extChartAt I p).target) (huw : u + w ∈ (extChartAt I p).target)
    (hr : dist ((extChartAt I p).symm u) ((extChartAt I p).symm (u + w)) < r) (hS : 0 ≤ S)
    (hsource : ball ((extChartAt I p).symm u) r ⊆ (extChartAt I p).source)
    (hg0 : ∀ z, 0 ≤ g z z) (hgCS : ∀ z, |g w z| ≤ √(g w w) * √(g z z))
    (hgS : ∀ q ∈ ball ((extChartAt I p).symm u) r, ∀ ξ : TangentSpace I q,
      g (mvfderiv I (extChartAt I p) q ξ) (mvfderiv I (extChartAt I p) q ξ) ≤ (S * ‖ξ‖) ^ 2) :
    g w w ≤ (S * r) ^ 2 := by
  have hr0 : 0 < r := dist_nonneg.trans_lt hr
  have hsm : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I p)
      (ball ((extChartAt I p).symm u) r) :=
    (contMDiffOn_extChartAt (n := 1)).mono (by rwa [extChartAt_source] at hsource)
  have h := norm_sub_le_of_dist_lt (I := I) (f := fun q ↦ g w (extChartAt I p q)) hr
    (K := √(g w w) * S) (by positivity) ((g w).contDiff.contMDiff.comp_contMDiffOn hsm) (by
      intro q hq ξ
      have h₁ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) q :=
        (hsm.contMDiffAt (isOpen_ball.mem_nhds hq)).mdifferentiableAt one_ne_zero
      have h₂ : mvfderiv I (fun q ↦ g w (extChartAt I p q)) q ξ =
          g w (mvfderiv I (extChartAt I p) q ξ) := by
        have h₃ := ((g w).hasFDerivAt.hasMFDerivAt.comp q h₁.hasMFDerivAt).mfderiv
        have h₄ : mvfderiv I (fun q ↦ g w (extChartAt I p q)) q =
          (g w).comp (mvfderiv I (extChartAt I p) q) := h₃
        rw [h₄]; rfl
      rw [h₂, Real.norm_eq_abs]
      calc |g w (mvfderiv I (extChartAt I p) q ξ)|
          ≤ √(g w w) * √(g (mvfderiv I (extChartAt I p) q ξ) (mvfderiv I (extChartAt I p) q ξ)) :=
            hgCS _
        _ ≤ √(g w w) * (S * ‖ξ‖) := by
            gcongr
            exact Real.sqrt_le_iff.2 ⟨by positivity, hgS q hq ξ⟩
        _ = √(g w w) * S * ‖ξ‖ := by ring)
  simp only [(extChartAt I p).right_inv hu, (extChartAt I p).right_inv huw] at h
  rw [map_add, add_sub_cancel_left, Real.norm_of_nonneg (hg0 w)] at h
  have hsq := Real.sq_sqrt (hg0 w)
  have hle : √(g w w) ≤ S * r := by
    rcases (Real.sqrt_nonneg (g w w)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_left ?_ hpos
      linarith
  calc g w w = √(g w w) ^ 2 := hsq.symm
    _ ≤ (S * r) ^ 2 := by gcongr

end MetricSpace

end Chart

section Bounds

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Local bounds for the metric in a chart.** -/
theorem exists_metric_bounds [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M) :
    ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, ∃ ρ > 0, ∃ μ > 0, ∃ K ≥ (0 : ℝ),
      ball (extChartAt I p p) ρ ⊆ (extChartAt I p).target ∧
      (∀ x ∈ (extChartAt I p).target, ∀ v w, G x v w = G x w v) ∧
      (∀ x ∈ (extChartAt I p).target, ∀ v w, |G x v w| ≤ √(G x v v) * √(G x w w)) ∧
      (∀ x ∈ (extChartAt I p).target, ∀ v : E,
        G x v v = ‖(mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm x v :
          TangentSpace I ((extChartAt I p).symm x))‖ ^ 2) ∧
      (∀ q ∈ (extChartAt I p).source, ∀ ξ : TangentSpace I q,
        G (extChartAt I p q) (mvfderiv I (extChartAt I p) q ξ) (mvfderiv I (extChartAt I p) q ξ) =
          ‖ξ‖ ^ 2) ∧
      (∀ x ∈ ball (extChartAt I p p) ρ, ∀ v, μ * ‖v‖ ^ 2 ≤ G x v v) ∧
      (∀ x ∈ ball (extChartAt I p p) ρ, ∀ v, G x v v ≤ K * ‖v‖ ^ 2) ∧
      (∀ x ∈ ball (extChartAt I p p) ρ, ∀ y ∈ ball (extChartAt I p p) ρ,
        ‖G x - G y‖ ≤ K * ‖x - y‖) ∧
      ∀ x h, x - h ∈ ball (extChartAt I p p) ρ → x + h ∈ ball (extChartAt I p p) ρ →
        ‖G (x + h) + G (x - h) - (2 : ℝ) • G x‖ ≤ K * ‖h‖ ^ 2 := by
  obtain ⟨G, hG, hGA⟩ := exists_metric_extChartAt (I := I) p
  set φ := extChartAt I p with hφ
  set c := φ p with hc
  have hTo : IsOpen φ.target := isOpen_extChartAt_target p
  have hcT : c ∈ φ.target := mem_extChartAt_target p
  have hself : ∀ x ∈ φ.target, ∀ v : E, G x v v =
      ‖(mfderiv 𝓘(ℝ, E) I φ.symm x v : TangentSpace I (φ.symm x))‖ ^ 2 := fun x hx v ↦ by
    rw [hGA x hx, real_inner_self_eq_norm_sq]
  have hpos : ∀ x ∈ φ.target, ∀ v : E, v ≠ 0 → 0 < G x v v := by
    intro x hx v hv
    rw [hself x hx]
    refine pow_pos (norm_pos_iff.2 fun h0 ↦ hv ?_) 2
    have e := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (x := p) hx
    rw [I.range_eq_univ, mfderivWithin_univ] at e
    have e' : mfderiv I 𝓘(ℝ, E) φ (φ.symm x) (mfderiv 𝓘(ℝ, E) I φ.symm x v) = v :=
      congrArg (fun L ↦ L v) e
    rw [h0, map_zero] at e'
    exact e'.symm
  obtain ⟨ρ₁, hρ₁, K₀, hK₀, hlip, hsec⟩ := exists_lipschitz_second_difference
    ((hG.of_le (m := 2) (by norm_cast)).contDiffAt (hTo.mem_nhds hcT))
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_mul_sq_le (G c) (hpos c hcT)
  obtain ⟨ρ₂, hρ₂, hρ₂T⟩ := Metric.isOpen_iff.1 hTo c hcT
  set ρ := min (min ρ₁ ρ₂) (μ / 2 / (K₀ + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (by positivity)
  have hb₁ : ball c ρ ⊆ ball c ρ₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hb₂ : ball c ρ ⊆ φ.target :=
    (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hρ₂T
  have hcb : c ∈ ball c ρ := mem_ball_self hρ0
  have hK₀ρ : K₀ * ρ ≤ μ / 2 := by
    calc K₀ * ρ ≤ (K₀ + 1) * (μ / 2 / (K₀ + 1)) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = μ / 2 := by field_simp
  -- comparison with the metric at the center
  have hcomp : ∀ x ∈ ball c ρ, ∀ v, |G x v v - G c v v| ≤ μ / 2 * ‖v‖ ^ 2 := by
    intro x hx v
    calc |G x v v - G c v v| = ‖(G x - G c) v v‖ := by
          rw [sub_apply, sub_apply, Real.norm_eq_abs]
      _ ≤ ‖G x - G c‖ * ‖v‖ * ‖v‖ := (G x - G c).le_opNorm₂ v v
      _ ≤ (K₀ * ‖x - c‖) * ‖v‖ * ‖v‖ := by gcongr; exact hlip x (hb₁ hx) c (hb₁ hcb)
      _ ≤ (K₀ * ρ) * ‖v‖ * ‖v‖ := by gcongr; exact (mem_ball_iff_norm.1 hx).le
      _ ≤ (μ / 2) * ‖v‖ * ‖v‖ := by gcongr
      _ = μ / 2 * ‖v‖ ^ 2 := by ring
  refine ⟨G, ρ, hρ0, μ / 2, by positivity, max K₀ (‖G c‖ + μ / 2), hK₀.le.trans (le_max_left _ _),
    hb₂, fun x hx v w ↦ ?_, fun x hx v w ↦ ?_, hself, fun q hq ↦ ?_, fun x hx v ↦ ?_,
    fun x hx v ↦ ?_, fun x hx y hy ↦ ?_, fun x h hm hp ↦ ?_⟩
  · rw [hGA x hx, hGA x hx, real_inner_comm]
  · rw [hGA x hx v w, hself x hx, hself x hx, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ φ.target, φ.symm x = q :=
      ⟨φ q, φ.map_source hq, φ.left_inv hq⟩
    intro ξ
    rw [φ.right_inv hx, hself x hx]
    have e := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := p) hx
    rw [I.range_eq_univ, mfderivWithin_univ] at e
    have e' : mfderiv 𝓘(ℝ, E) I φ.symm x (mvfderiv I φ (φ.symm x) ξ) = ξ :=
      congrArg (fun L ↦ L ξ) e
    rw [e']
  · have := (abs_le.1 (hcomp x hx v)).1
    linarith [hμle v]
  · have h₁ := (abs_le.1 (hcomp x hx v)).2
    have h₂ : G c v v ≤ ‖G c‖ * ‖v‖ * ‖v‖ := (le_abs_self _).trans ((G c).le_opNorm₂ v v)
    calc G x v v ≤ (‖G c‖ + μ / 2) * ‖v‖ ^ 2 := by linarith
      _ ≤ max K₀ (‖G c‖ + μ / 2) * ‖v‖ ^ 2 := by gcongr; exact le_max_right _ _
  · exact (hlip x (hb₁ hx) y (hb₁ hy)).trans (by gcongr; exact le_max_left _ _)
  · exact (hsec x h (hb₁ hm) (hb₁ hp)).trans (by gcongr; exact le_max_left _ _)

/-- **Two-sided bounds for the Riemannian distance in a chart.** -/
theorem exists_chartBounds [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (p : M) :
    ∃ ρ > 0, ∃ G l C, ball (extChartAt I p p) ρ ⊆ (extChartAt I p).target ∧
      ChartBounds (extChartAt I p).symm (ball (extChartAt I p p) ρ) G l C := by
  obtain ⟨G, ρ₁, hρ₁, μ, hμ, K, hK, hsub, hsymm, hCS, hself, hinv, hlow, hup, hlip, hsec⟩ :=
    exists_metric_bounds (I := I) p
  set φ := extChartAt I p with hφ
  set c := φ p with hc
  set C₀ := 1 / √μ with hC₀
  have hμ' : 0 < √μ := Real.sqrt_pos.2 hμ
  have hC₀0 : 0 < C₀ := by positivity
  -- the derivative of the chart is bounded
  have hder : ∀ q ∈ φ.source, φ q ∈ ball c ρ₁ → ∀ ξ : TangentSpace I q,
      ‖mvfderiv I φ q ξ‖ ≤ C₀ * ‖ξ‖ := by
    intro q hq hqB ξ
    have h₁ := hlow _ hqB (mvfderiv I φ q ξ)
    rw [hinv q hq] at h₁
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hC₀, div_pow, one_pow, Real.sq_sqrt hμ.le, one_div, inv_mul_eq_div,
      le_div_iff₀ hμ]
    linarith
  -- radii
  obtain ⟨η, hη, hηsub⟩ : ∃ η > 0, ∀ q, dist q p < η → q ∈ φ.source ∧ φ q ∈ ball c ρ₁ := by
    have h₁ : φ.source ∈ 𝓝 p := extChartAt_source_mem_nhds p
    have h₂ : φ ⁻¹' ball c ρ₁ ∈ 𝓝 p :=
      (continuousAt_extChartAt p).preimage_mem_nhds (ball_mem_nhds _ hρ₁)
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 (inter_mem h₁ h₂)
    exact ⟨η, hη, fun q hq ↦ h hq⟩
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ : ∃ ρ₂ > 0, ∀ x ∈ ball c ρ₂, dist (φ.symm x) p < η / 4 := by
    have h₁ : φ.symm ⁻¹' ball p (η / 4) ∈ 𝓝 c := by
      refine (continuousAt_extChartAt_symm (I := I) p).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact ball_mem_nhds _ (by positivity)
    obtain ⟨ρ₂, hρ₂, h⟩ := Metric.mem_nhds_iff.1 h₁
    exact ⟨ρ₂, hρ₂, fun x hx ↦ h hx⟩
  set ρ := min ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hρ₂
  have hB₁ : ball c ρ ⊆ ball c ρ₁ := ball_subset_ball (min_le_left _ _)
  have hB₂ : ball c ρ ⊆ ball c ρ₂ := ball_subset_ball (min_le_right _ _)
  have hBT : ball c ρ ⊆ φ.target := hB₁.trans hsub
  have hdlt : ∀ u ∈ ball c ρ, ∀ v ∈ ball c ρ, dist (φ.symm u) (φ.symm v) < η / 2 := by
    intro u hu v hv
    have h₁ := hρ₂sub u (hB₂ hu)
    have h₂ := hρ₂sub v (hB₂ hv)
    linarith [dist_triangle_right (φ.symm u) (φ.symm v) p]
  have hnear : ∀ u ∈ ball c ρ, ∀ r ≤ η / 2, ∀ q ∈ ball (φ.symm u) r,
      q ∈ φ.source ∧ φ q ∈ ball c ρ₁ := by
    intro u hu r hr q hq
    refine hηsub q ?_
    have h₁ := hρ₂sub u (hB₂ hu)
    have h₂ : dist q (φ.symm u) < r := hq
    linarith [dist_triangle q (φ.symm u) p]
  -- the chart is Lipschitz
  have rough : ∀ u ∈ ball c ρ, ∀ r ≤ η / 2, ∀ q, dist (φ.symm u) q < r →
      ‖φ q - u‖ ≤ C₀ * r := by
    intro u hu r hr q hq
    have h := norm_sub_le_of_dist_lt (I := I) (f := φ) hq hC₀0.le
      ((contMDiffOn_extChartAt (n := 1)).mono fun q' hq' ↦ by
        have := (hnear u hu r hr q' hq').1
        rwa [hφ, extChartAt_source] at this)
      fun q' hq' ↦ hder q' (hnear u hu r hr q' hq').1 (hnear u hu r hr q' hq').2
    rwa [φ.right_inv (hBT hu)] at h
  have hnorm : ∀ u ∈ ball c ρ, ∀ v ∈ ball c ρ,
      ‖v - u‖ ≤ C₀ * dist (φ.symm u) (φ.symm v) := by
    intro u hu v hv
    refine le_of_forall_mem_Ioo (f := fun r ↦ C₀ * r) (by fun_prop) (hdlt u hu v hv) fun r hr ↦ ?_
    have := rough u hu r hr.2.le (φ.symm v) hr.1
    rwa [φ.right_inv (hBT hv)] at this
  -- upper bound
  have upper : ∀ u ∈ ball c ρ, ∀ v ∈ ball c ρ,
      dist (φ.symm u) (φ.symm v) ^ 2 ≤ G u (v - u) (v - u) + K * ‖v - u‖ ^ 3 := by
    intro u hu v hv
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, u + t • (v - u) ∈ ball c ρ := fun t ht ↦
      (convex_ball c ρ).add_smul_sub_mem hu hv ht
    have h0 : 0 ≤ G u (v - u) (v - u) :=
      (by positivity : 0 ≤ μ * ‖v - u‖ ^ 2).trans (hlow u (hB₁ hu) _)
    have := dist_sq_extChartAt_symm_le (I := I) (p := p) (u := u) (w := v - u)
      (Q := G u (v - u) (v - u) + K * ‖v - u‖ ^ 3) (by positivity)
      (fun t ht ↦ hBT (hseg t ht)) fun t ht ↦ by
        rw [← hself _ (hBT (hseg t ht))]
        have h₁ : G (u + t • (v - u)) (v - u) (v - u) - G u (v - u) (v - u) =
            (G (u + t • (v - u)) - G u) (v - u) (v - u) := by rw [sub_apply, sub_apply]
        have h₂ : (G (u + t • (v - u)) - G u) (v - u) (v - u) ≤ K * ‖v - u‖ ^ 3 := by
          calc (G (u + t • (v - u)) - G u) (v - u) (v - u)
              ≤ ‖G (u + t • (v - u)) - G u‖ * ‖v - u‖ * ‖v - u‖ :=
                (le_abs_self _).trans ((G (u + t • (v - u)) - G u).le_opNorm₂ _ _)
            _ ≤ (K * ‖u + t • (v - u) - u‖) * ‖v - u‖ * ‖v - u‖ := by
                gcongr; exact hlip _ (hB₁ (hseg t ht)) u (hB₁ hu)
            _ ≤ (K * ‖v - u‖) * ‖v - u‖ * ‖v - u‖ := by
                gcongr
                rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
                exact mul_le_of_le_one_left (norm_nonneg _) ht.2
            _ = K * ‖v - u‖ ^ 3 := by ring
        linarith
    rwa [add_sub_cancel] at this
  -- lower bound
  have lower : ∀ u ∈ ball c ρ, ∀ v ∈ ball c ρ, G u (v - u) (v - u) ≤
      (1 + K * C₀ ^ 3 * dist (φ.symm u) (φ.symm v)) * dist (φ.symm u) (φ.symm v) ^ 2 := by
    intro u hu v hv
    refine le_of_forall_mem_Ioo (f := fun r ↦ (1 + K * C₀ ^ 3 * r) * r ^ 2) (by fun_prop)
      (hdlt u hu v hv) fun r hr ↦ ?_
    have hr0 : 0 < r := dist_nonneg.trans_lt hr.1
    have hS0 : 0 ≤ 1 + K * C₀ ^ 3 * r := by positivity
    have := metric_le_of_dist_lt (I := I) (p := p) (u := u) (w := v - u) (r := r)
      (S := √(1 + K * C₀ ^ 3 * r)) (G u) (hBT hu) (by rw [add_sub_cancel]; exact hBT hv)
      (by rw [add_sub_cancel]; exact hr.1) (Real.sqrt_nonneg _)
      (fun q hq ↦ (hnear u hu r hr.2.le q hq).1)
      (fun z ↦ (by positivity : 0 ≤ μ * ‖z‖ ^ 2).trans (hlow u (hB₁ hu) z))
      (fun z ↦ hCS u (hBT hu) _ _) fun q hq ξ ↦ by
        obtain ⟨hqS, hqB⟩ := hnear u hu r hr.2.le q hq
        set z := mvfderiv I φ q ξ with hz
        have h₁ : ‖z‖ ≤ C₀ * ‖ξ‖ := hder q hqS hqB ξ
        have h₂ : ‖φ q - u‖ ≤ C₀ * r := rough u hu r hr.2.le q (by rw [dist_comm]; exact hq)
        have h₃ : G u z z - G (φ q) z z = (G u - G (φ q)) z z := by rw [sub_apply, sub_apply]
        have h₄ : (G u - G (φ q)) z z ≤ K * C₀ ^ 3 * r * ‖ξ‖ ^ 2 := by
          calc (G u - G (φ q)) z z ≤ ‖G u - G (φ q)‖ * ‖z‖ * ‖z‖ :=
                (le_abs_self _).trans ((G u - G (φ q)).le_opNorm₂ _ _)
            _ ≤ (K * ‖u - φ q‖) * ‖z‖ * ‖z‖ := by gcongr; exact hlip u (hB₁ hu) _ hqB
            _ ≤ (K * (C₀ * r)) * (C₀ * ‖ξ‖) * (C₀ * ‖ξ‖) := by
                rw [norm_sub_rev]; gcongr
            _ = K * C₀ ^ 3 * r * ‖ξ‖ ^ 2 := by ring
        have h₅ : G (φ q) z z = ‖ξ‖ ^ 2 := hinv q hqS ξ
        rw [mul_pow, Real.sq_sqrt hS0]
        linarith
    rwa [mul_pow, Real.sq_sqrt hS0] at this
  -- the inverse chart is Lipschitz
  set C₃ := √(K * (1 + 2 * ρ)) with hC₃
  have hlipinv : ∀ u ∈ ball c ρ, ∀ v ∈ ball c ρ,
      dist (φ.symm u) (φ.symm v) ≤ C₃ * ‖v - u‖ := by
    intro u hu v hv
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hC₃, Real.sq_sqrt (by positivity)]
    have h₁ := upper u hu v hv
    have h₂ := hup u (hB₁ hu) (v - u)
    have h₃ : ‖v - u‖ ≤ 2 * ρ := by
      rw [← dist_eq_norm]
      have a₁ : dist v c < ρ := hv
      have a₂ : dist u c < ρ := hu
      linarith [dist_triangle_right v u c]
    have h₄ : K * ‖v - u‖ ^ 3 ≤ K * (2 * ρ) * ‖v - u‖ ^ 2 := by
      calc K * ‖v - u‖ ^ 3 = K * ‖v - u‖ * ‖v - u‖ ^ 2 := by ring
        _ ≤ K * (2 * ρ) * ‖v - u‖ ^ 2 := by gcongr
    linarith
  set C := max K (K * C₀ ^ 3 * C₃ ^ 3) with hC
  have hKC : K ≤ C := le_max_left _ _
  have hC' : K * C₀ ^ 3 * C₃ ^ 3 ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := le_trans hK hKC
  refine ⟨ρ, hρ0, G, min μ √μ, C, hBT, ⟨convex_ball _ _, lt_min hμ hμ', hC0,
    fun x hx ↦ hsymm x (hBT hx), fun x hx v ↦ ?_, fun x hx v ↦ ?_, fun x hx y hy v w ↦ ?_,
    fun x h hm hp v ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
  · exact le_trans (by gcongr; exact min_le_left _ _) (hlow x (hB₁ hx) v)
  · exact (hup x (hB₁ hx) v).trans (by gcongr)
  · calc |G x v w - G y v w| = ‖(G x - G y) v w‖ := by
          rw [sub_apply, sub_apply, Real.norm_eq_abs]
      _ ≤ ‖G x - G y‖ * ‖v‖ * ‖w‖ := (G x - G y).le_opNorm₂ v w
      _ ≤ (K * ‖x - y‖) * ‖v‖ * ‖w‖ := by gcongr; exact hlip x (hB₁ hx) y (hB₁ hy)
      _ ≤ (C * ‖x - y‖) * ‖v‖ * ‖w‖ := by gcongr
  · calc |G (x + h) v v + G (x - h) v v - 2 * G x v v|
        = ‖(G (x + h) + G (x - h) - (2 : ℝ) • G x) v v‖ := by
          rw [sub_apply, sub_apply, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul,
            Real.norm_eq_abs]
      _ ≤ ‖G (x + h) + G (x - h) - (2 : ℝ) • G x‖ * ‖v‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm₂ _ v v
      _ ≤ (K * ‖h‖ ^ 2) * ‖v‖ * ‖v‖ := by gcongr; exact hsec x h (hB₁ hm) (hB₁ hp)
      _ ≤ (C * ‖h‖ ^ 2) * ‖v‖ * ‖v‖ := by gcongr
      _ = C * ‖h‖ ^ 2 * ‖v‖ ^ 2 := by ring
  · have h₁ := upper x hx y hy
    have h₂ := lower x hx y hy
    have h₃ := hlipinv x hx y hy
    have h₄ : K * C₀ ^ 3 * dist (φ.symm x) (φ.symm y) ^ 3 ≤ C * ‖y - x‖ ^ 3 := by
      calc K * C₀ ^ 3 * dist (φ.symm x) (φ.symm y) ^ 3
          ≤ K * C₀ ^ 3 * (C₃ * ‖y - x‖) ^ 3 := by gcongr
        _ = K * C₀ ^ 3 * C₃ ^ 3 * ‖y - x‖ ^ 3 := by ring
        _ ≤ C * ‖y - x‖ ^ 3 := by gcongr
    have h₅ : K * ‖y - x‖ ^ 3 ≤ C * ‖y - x‖ ^ 3 := by gcongr
    rw [abs_le]
    constructor
    · linarith
    · linarith
  · have h₁ := hnorm x hx y hy
    have h₂ : √μ * C₀ = 1 := by rw [hC₀]; field_simp
    calc min μ √μ * ‖y - x‖ ≤ √μ * (C₀ * dist (φ.symm x) (φ.symm y)) := by
          gcongr
          exact min_le_right _ _
      _ = dist (φ.symm x) (φ.symm y) := by rw [← mul_assoc, h₂, one_mul]

end Bounds

/-! ### Local geodesics in small balls -/

variable [MetricSpace M] [ChartedSpace H M]

/-- Almost shortest paths between points near `p`, read in the chart at `p`. -/
theorem exists_isPathIn_extChartAt (hX : IsLengthSpace M) {p : M} {W : Set E} {η : ℝ}
    (hW : ∀ q, dist q p < η → q ∈ (extChartAt I p).source ∧ extChartAt I p q ∈ W) {x y : E}
    (hx : x ∈ (extChartAt I p).target) (hy : y ∈ (extChartAt I p).target)
    (hxp : dist ((extChartAt I p).symm x) p < η / 2) {r : ℝ}
    (hr : dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) < r) (hr' : r ≤ η / 2) :
    ∃ f, ChartBounds.IsPathIn (extChartAt I p).symm W x y r f := by
  lift r to ℝ≥0 using dist_nonneg.trans hr.le
  obtain ⟨g, g0, g1, hg⟩ := hX.exists_lipschitzOnWith (r := r)
    (by rw [edist_nndist]; exact_mod_cast hr)
  have hgs : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ (extChartAt I p).source ∧ extChartAt I p (g u) ∈ W := by
    intro u hu
    refine hW _ ?_
    have h₁ := hg.dist_le_mul u hu 0 ⟨le_rfl, zero_le_one⟩
    rw [g0, Real.dist_eq, sub_zero, abs_of_nonneg hu.1] at h₁
    have h₂ : (r : ℝ) * u ≤ r := mul_le_of_le_one_right r.2 hu.2
    linarith [dist_triangle (g u) ((extChartAt I p).symm x) p]
  refine ⟨fun u ↦ extChartAt I p (g u), ?_, ?_, fun u hu ↦ (hgs u hu).2, fun u hu v hv ↦ ?_⟩
  · simp only [g0]; exact (extChartAt I p).right_inv hx
  · simp only [g1]; exact (extChartAt I p).right_inv hy
  · simp only [(extChartAt I p).left_inv (hgs u hu).1, (extChartAt I p).left_inv (hgs v hv).1]
    exact hg.dist_le_mul u hu v hv

/-- The points of a shortest path between two nearby points. -/
theorem exists_dist_eq_of_isCompact (hX : IsLengthSpace M) {x y : M} {R θ : ℝ}
    (hR : dist x y < R) (hK : IsCompact (closedBall x R)) (hθ : 0 < θ) (hθ' : θ < dist x y) :
    ∃ b, dist x b = dist x y - θ ∧ dist b y = θ := by
  obtain ⟨γ, hγ⟩ := hX.exists_isGeodesicSegment hR hK
  exact ⟨γ (dist x y - θ), hγ.dist_left (by linarith) (by linarith), by
    rw [hγ.dist_right (by linarith) (by linarith)]; ring⟩

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A ball around `p` in the chart at `p` in which the estimates for almost shortest paths apply. -/
theorem exists_good_chart (hX : IsLengthSpace M) (p : M) :
    ∃ U V : Set E, ∃ G l C, ∃ ρ s η : ℝ, 0 < η ∧ V ⊆ U ∧ IsOpen V ∧ Convex ℝ V ∧
      U ⊆ (extChartAt I p).target ∧ ChartBounds (extChartAt I p).symm U G l C ∧
      ChartBounds.PathsIn (extChartAt I p).symm V U ρ ∧ ρ ≤ l * s ∧
      (4 * C ^ 2 / l + C) * s ^ 2 ≤ l ∧
      (∀ x ∈ V, ∀ y ∈ V, dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) < ρ) ∧
      ∀ q, dist q p < η → q ∈ (extChartAt I p).source ∧ extChartAt I p q ∈ V := by
  obtain ⟨ρ₁, hρ₁, G, l, C, hsub, h⟩ := exists_chartBounds (I := I) p
  set φ := extChartAt I p with hφ
  set c := φ p with hc
  have hl := h.l_pos
  have hC := h.C_nonneg
  -- metric balls contained in chart balls
  have hball : ∀ ρ > 0, ∃ η > 0, ∀ q, dist q p < η → q ∈ φ.source ∧ φ q ∈ ball c ρ := by
    intro ρ hρ
    have h₁ : φ.source ∈ 𝓝 p := extChartAt_source_mem_nhds p
    have h₂ : φ ⁻¹' ball c ρ ∈ 𝓝 p :=
      (continuousAt_extChartAt p).preimage_mem_nhds (ball_mem_nhds _ hρ)
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 (inter_mem h₁ h₂)
    exact ⟨η, hη, fun q hq ↦ h hq⟩
  obtain ⟨η₁, hη₁, hη₁sub⟩ := hball ρ₁ hρ₁
  set K := 4 * C ^ 2 / l + C with hK
  have hK0 : 0 ≤ K := by positivity
  set s := √(l / (K + 1)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : K * s ^ 2 ≤ l := by
    rw [hs, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  set ρ := min (l * s) (η₁ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ : ∃ ρ₂ > 0, ∀ x ∈ ball c ρ₂, dist (φ.symm x) p < ρ / 2 := by
    have h₁ : φ.symm ⁻¹' ball p (ρ / 2) ∈ 𝓝 c := by
      refine (continuousAt_extChartAt_symm (I := I) p).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact ball_mem_nhds _ (by positivity)
    obtain ⟨ρ₂, hρ₂, h⟩ := Metric.mem_nhds_iff.1 h₁
    exact ⟨ρ₂, hρ₂, fun x hx ↦ h hx⟩
  obtain ⟨η, hη, hηsub⟩ := hball (min ρ₁ ρ₂) (lt_min hρ₁ hρ₂)
  have hV₁ : ball c (min ρ₁ ρ₂) ⊆ ball c ρ₁ := ball_subset_ball (min_le_left _ _)
  have hV₂ : ball c (min ρ₁ ρ₂) ⊆ ball c ρ₂ := ball_subset_ball (min_le_right _ _)
  refine ⟨ball c ρ₁, ball c (min ρ₁ ρ₂), G, l, C, ρ, s, η, hη, hV₁, isOpen_ball,
    convex_ball _ _, hsub, h, fun x hx y hy r hr hr' ↦ ?_, min_le_left _ _, hs2,
    fun x hx y hy ↦ ?_, hηsub⟩
  · refine exists_isPathIn_extChartAt hX hη₁sub (hsub (hV₁ hx)) (hsub (hV₁ hy)) ?_ hr
      (hr'.le.trans (min_le_right _ _))
    linarith [hρ₂sub x (hV₂ hx), min_le_right (l * s) (η₁ / 2)]
  · have h₁ := hρ₂sub x (hV₂ hx)
    have h₂ := hρ₂sub y (hV₂ hy)
    linarith [dist_triangle_right (φ.symm x) (φ.symm y) p]

include I in
/-- Shortest paths overlapping on a segment near `p` concatenate to a shortest path. -/
theorem exists_ball_add_le_dist (p : M) :
    ∃ r > 0, ∀ x ∈ ball p r, ∀ a ∈ ball p r, ∀ w ∈ ball p r, ∀ e ∈ ball p r, ∀ δ > 0,
      dist x a + δ = dist x w → dist a w = δ → dist w e = δ → dist a e = 2 * δ →
        dist x w + δ ≤ dist x e := by
  have hX : IsLengthSpace M := isLengthSpace I
  have : LocallyCompactSpace M := locallyCompact_of_finiteDimensional I
  obtain ⟨U, V, G, l, C, ρ, s, η, hη, hVU, hVo, hVc, hUT, h, hV, hρ, hs, hd, hηV⟩ :=
    exists_good_chart (I := I) hX p
  obtain ⟨κ, hκ, hκc⟩ := exists_isCompact_closedBall p
  set φ := extChartAt I p with hφ
  set r := min (η / 4) (κ / 4) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrη : r ≤ η / 4 := min_le_left _ _
  have hrκ : r ≤ κ / 4 := min_le_right _ _
  refine ⟨r, hr0, fun x hx a ha w hw e he δ hδ hxa haw hwe hae ↦ ?_⟩
  rw [mem_ball] at hx ha hw he
  have mem : ∀ q, dist q p < r → φ.symm (φ q) = q ∧ φ q ∈ V := fun q hq ↦
    ⟨φ.left_inv (hηV q (by linarith)).1, (hηV q (by linarith)).2⟩
  obtain ⟨ex, hxV⟩ := mem x hx
  obtain ⟨ea, haV⟩ := mem a ha
  obtain ⟨ew, hwV⟩ := mem w hw
  obtain ⟨ee, heV⟩ := mem e he
  have hxe : dist x e < η / 2 := by linarith [dist_triangle_right x e p]
  have := h.add_le_dist_of_overlap (x := φ x) (a := φ a) (w := φ w) (e := φ e) (r₁ := η / 2)
    hVU hVo hVc hV hρ hs hd hδ hxV hwV heV (by rw [ex, ea, ew]; exact hxa)
    (by rw [ew, ee]; exact hwe) (by rw [ea, ee]; exact hae) (fun θ hθ hθ' ↦ ?_)
    (by rw [ex, ee]; exact hxe) (fun r' hr' hr'' ↦ ?_)
  · rwa [ex, ew, ee] at this
  · rw [ea, ew]
    have haw₂ : dist a w < 2 * r := by linarith [dist_triangle_right a w p]
    obtain ⟨b, hb₁, hb₂⟩ := exists_dist_eq_of_isCompact hX (x := a) (y := w) (R := κ / 2)
      (by linarith)
      (hκc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall' (by linarith)))
      hθ (by rwa [haw])
    have hbp : dist b p < η := by linarith [dist_triangle b w p]
    refine ⟨φ b, hVU (hηV b hbp).2, ?_, ?_⟩
    · rw [φ.left_inv (hηV b hbp).1, hb₁, haw]
    · rw [φ.left_inv (hηV b hbp).1, hb₂]
  · exact exists_isPathIn_extChartAt hX hηV (hUT (hVU hxV)) (hUT (hVU heV))
      (by rw [← hφ, ex]; linarith) hr' hr''.le

/-- If overlapping shortest paths in the ball around `z` concatenate, then local geodesics in this
ball are shortest paths. -/
theorem dist_eq_of_isGeodesicOnWithSpeed {X : Type*} [MetricSpace X] {γ : ℝ → X} {c : ℝ≥0} {z : X}
    {r : ℝ} (hr : ∀ x ∈ ball z r, ∀ a ∈ ball z r, ∀ w ∈ ball z r, ∀ e ∈ ball z r, ∀ δ > 0,
      dist x a + δ = dist x w → dist a w = δ → dist w e = δ → dist a e = 2 * δ →
        dist x w + δ ≤ dist x e) {s t : ℝ} (hst : s ≤ t)
    (h : IsGeodesicOnWithSpeed γ (Icc s t) c) (hball : ∀ u ∈ Icc s t, γ u ∈ ball z r) :
    dist (γ s) (γ t) = c * (t - s) := by
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have ht : t ∈ Icc s t := ⟨hst, le_rfl⟩
  have hle : ∀ u ∈ Icc s t, dist (γ s) (γ u) ≤ c * (u - s) := fun u hu ↦ by
    have := h.dist_le ordConnected_Icc hs hu
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.1)] at this
  rcases c.2.eq_or_lt with hc | hc
  · refine le_antisymm (hle t ht) ?_
    change (c : ℝ) * (t - s) ≤ _
    rw [show (c : ℝ) = 0 from hc.symm, zero_mul]
    exact dist_nonneg
  have hc' : (0 : ℝ) < c := hc
  suffices Icc s t ⊆ {u | dist (γ s) (γ u) = c * (u - s)} from this ht
  refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ (by simp) ?_
  · have hcont : ContinuousOn (fun u ↦ dist (γ s) (γ u) - c * (u - s)) (Icc s t) :=
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk h.continuousOn)).sub
        (by fun_prop)
    convert hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
      using 1
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero]
    tauto
  intro u hu hsub
  have huI : u ∈ Icc s t := ⟨hu.1, hu.2.le⟩
  obtain ⟨ε, hε, H⟩ := isGeodesicOnWithSpeed_iff_dist.1 h u huI
  have eu : dist (γ s) (γ u) = c * (u - s) := hsub ⟨hu.1, le_rfl⟩
  have a₁ : |u - u| < ε := by simpa using hε
  rcases hu.1.eq_or_lt with heq | hlt
  · subst heq
    filter_upwards [Ioo_mem_nhdsGT (show s < min t (s + ε) from lt_min hu.2 (by linarith))]
      with w hw
    have hwt : w < t := hw.2.trans_le (min_le_left _ _)
    have hwε : w < s + ε := hw.2.trans_le (min_le_right _ _)
    have hws : |w - s| = w - s := abs_of_pos (sub_pos.2 hw.1)
    have := H s hs w ⟨hw.1.le, hwt.le⟩ a₁ (by rw [hws]; linarith)
    rwa [abs_sub_comm, hws] at this
  filter_upwards [Ioo_mem_nhdsGT (show u < min t (min (u + ε) (u + (u - s))) from
    lt_min hu.2 (lt_min (by linarith) (by linarith)))] with w hw
  have hwt : w < t := hw.2.trans_le (min_le_left _ _)
  have hwε : w < u + ε := hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hws : w < u + (u - s) := hw.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the times `u - η < u < w = u + η` lie on a shortest path
  obtain ⟨η, hη, rfl⟩ : ∃ η, 0 < η ∧ w = u + η := ⟨w - u, sub_pos.2 hw.1, by ring⟩
  have hwI : u + η ∈ Icc s t := ⟨by linarith, hwt.le⟩
  have hvI : u - η ∈ Icc s t := ⟨by linarith, by linarith [huI.2]⟩
  have ev : dist (γ s) (γ (u - η)) = c * (u - η - s) := hsub ⟨hvI.1, by linarith⟩
  have a₂ : |u + η - u| < ε := by rw [add_sub_cancel_left, abs_of_pos hη]; linarith
  have a₃ : |u - η - u| < ε := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]; linarith
  have d₁ := H _ hvI u huI a₃ a₁
  have d₂ := H u huI _ hwI a₁ a₂
  have d₃ := H _ hvI _ hwI a₃ a₂
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη] at d₁
  rw [sub_add_cancel_left, abs_neg, abs_of_pos hη] at d₂
  rw [show u - η - (u + η) = -(2 * η) by ring, abs_neg, abs_of_pos (by linarith)] at d₃
  have glue := hr _ (hball _ hs) _ (hball _ hvI) _ (hball _ huI) _ (hball _ hwI) (c * η)
    (by positivity) (by rw [ev, eu]; ring) d₁ d₂ (by rw [d₃]; ring)
  refine le_antisymm (hle _ hwI) ?_
  rw [eu] at glue
  linarith

variable (I) in
include I in
/-- **Short local geodesics are shortest paths.** Let $M$ be a smooth manifold without boundary,
modelled on a finite-dimensional real normed space, with a smooth Riemannian metric whose Riemannian
distance is finite and is the distance $d$ of the metric space $M$. Then every $p \in M$ has a
radius $r > 0$ with the following property. Let $c \ge 0$ be a real number, let
$s \subseteq \mathbb{R}$ be an interval and let $\gamma : \mathbb{R} \to M$ map $s$ into the open
ball of radius $r$ around $p$. If $\gamma$ is a local geodesic of speed $c$ on $s$, that is, if
every $t \in s$ has some $\varepsilon > 0$ with $d(\gamma(t_1), \gamma(t_2)) = c\,|t_1 - t_2|$ for
all $t_1, t_2 \in s$ with $|t_1 - t| < \varepsilon$ and $|t_2 - t| < \varepsilon$, then
$d(\gamma(t_1), \gamma(t_2)) = c\,|t_1 - t_2|$ for all $t_1, t_2 \in s$. -/
public theorem exists_ball_dist_eq_of_isGeodesicOnWithSpeed (p : M) :
    ∃ r > 0, ∀ (γ : ℝ → M) (s : Set ℝ) (c : ℝ≥0), s.OrdConnected → IsGeodesicOnWithSpeed γ s c →
      (∀ t ∈ s, γ t ∈ ball p r) → ∀ t₁ ∈ s, ∀ t₂ ∈ s, dist (γ t₁) (γ t₂) = c * |t₁ - t₂| := by
  obtain ⟨r, hr, h⟩ := exists_ball_add_le_dist (I := I) p
  refine ⟨r, hr, fun γ s c hs hγ hball t₁ h₁ t₂ h₂ ↦ ?_⟩
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, abs_sub_comm]
    exact this t₂ h₂ t₁ h₁ (le_of_not_ge h12)
  have hsub : Icc t₁ t₂ ⊆ s := hs.out h₁ h₂
  rw [dist_eq_of_isGeodesicOnWithSpeed h h12 (hγ.mono hsub) fun u hu ↦ hball u (hsub hu),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)]

variable (I) in
include I in
/-- **Continuation of shortest paths.** Let $M$ be a smooth manifold without boundary, modelled on a
finite-dimensional real normed space, with a smooth Riemannian metric whose Riemannian distance is
finite and is the distance $d$ of the metric space $M$. Then every $p \in M$ has a radius $r > 0$
such that for every $x \in M$ and every real number $h$ with $0 < h < d(x, p) < r$ there is a point
$y \in M$ with $d(p, y) = h$ and $d(x, y) = d(x, p) + h$. -/
public theorem exists_ball_exists_dist_eq_add (p : M) :
    ∃ r > 0, ∀ (x : M) (h : ℝ), 0 < h → h < dist x p → dist x p < r →
      ∃ y, dist p y = h ∧ dist x y = dist x p + h := by
  have hX : IsLengthSpace M := isLengthSpace I
  have : LocallyCompactSpace M := locallyCompact_of_finiteDimensional I
  obtain ⟨U, V, G, l, C, ρ, s, η, hη, hVU, hVo, hVc, hUT, H, hV, hρ, hs, hd, hηV⟩ :=
    exists_good_chart (I := I) hX p
  obtain ⟨κ, hκ, hκc⟩ := exists_isCompact_closedBall p
  set φ := extChartAt I p with hφ
  set r := min (η / 4) (κ / 4) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrη : r ≤ η / 4 := min_le_left _ _
  have hrκ : r ≤ κ / 4 := min_le_right _ _
  refine ⟨r, hr0, fun x h h0 hhx hx ↦ ?_⟩
  have mem : ∀ q, dist q p < r → φ.symm (φ q) = q ∧ φ q ∈ V := fun q hq ↦
    ⟨φ.left_inv (hηV q (by linarith)).1, (hηV q (by linarith)).2⟩
  obtain ⟨ex, hxV⟩ := mem x hx
  have hcomp : ∀ q R, dist q p + R ≤ κ → IsCompact (closedBall q R) := fun q R hqR ↦
    hκc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall' (by linarith))
  refine exists_dist_eq_add_of_slope h0 (hcomp p h (by rw [dist_self]; linarith))
    fun y hy ε hε hε1 κ' hκ' ↦ ?_
  rw [mem_closedBall] at hy
  obtain ⟨ey, hyV⟩ := mem y (by linarith)
  have hxy0 : 0 < dist x y := by linarith [dist_triangle x y p]
  have hxyr : dist x y < 2 * r := by linarith [dist_triangle_right x y p]
  obtain ⟨y', hy'V, h₁, h₂, h₃⟩ := H.exists_dist_add_le (x := φ x) (y := φ y) hVU hVo hV hρ hs
    hd hxV hyV (by rw [ex, ey]; exact hxy0) (fun θ hθ hθ' ↦ by
      rw [ex, ey] at hθ' ⊢
      obtain ⟨b, hb₁, hb₂⟩ := exists_dist_eq_of_isCompact hX (x := x) (y := y) (R := 2 * r)
        hxyr (hcomp x (2 * r) (by linarith)) hθ hθ'
      have hbp : dist b p < η := by linarith [dist_triangle b x p, dist_comm b x]
      refine ⟨φ b, hVU (hηV b hbp).2, ?_, ?_⟩
      · rw [φ.left_inv (hηV b hbp).1, hb₁]
      · rw [φ.left_inv (hηV b hbp).1, hb₂]) hε hε1 hκ'
  rw [ex, ey] at h₂ h₃
  rw [ey] at h₁
  exact ⟨φ.symm y', h₁, h₂, h₃⟩

end Manifold
