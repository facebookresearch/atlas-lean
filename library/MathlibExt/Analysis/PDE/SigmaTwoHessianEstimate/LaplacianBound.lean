/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Solution
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Doubling
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Expansion

/-!
# A bound for the Laplacian at the centre of the ball

The Laplacian at the origin of a smooth solution of the sigma-2 equation on the unit ball of
$\mathbb{R}^4$ is bounded by a constant depending only on a bound for the solution and its gradient
(`exists_laplacian_bound`).
-/

@[expose] public section

open Set Metric Filter ContDiff MeasureTheory Laplacian
open scoped Topology RealInnerProductSpace ENNReal

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

-- The estimate and the plan of its proof are due to R. Shankar and Y. Yuan.
/-- The Laplacian of a solution at the origin is bounded in terms of the bound `Λ` only. -/
theorem exists_laplacian_bound {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, ∀ u, IsSolution u Λ → Δ u (0 : ℝ⁴) ≤ C := by
  by_contra hcon
  push Not at hcon
  choose U₀ hU₀ hbig using fun n : ℕ => hcon n
  obtain ⟨φ, v, hφ, hlim⟩ := exists_subseq hΛ hU₀
  obtain ⟨K, c, hK, hc, htouch⟩ := touchBoth_measure hΛ
  set U : ℕ → ℝ⁴ → ℝ := fun k => U₀ (φ k) with hUdef
  have hU : ∀ k, IsSolution (U k) Λ := fun k => hU₀ _
  have hv : ∀ z ∈ closedBall (0 : ℝ⁴) (1 / 2), Tendsto (fun k => U k z) atTop (𝓝 (v z)) := by
    intro z hz
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlim (ε / 2) (by positivity)] with k hk
    rw [Real.dist_eq]
    exact (hk z hz).trans_lt (by linarith)
  -- the limit of the touching sets has positive measure
  have hSm := measurableSet_limitTouch hU K
  have hSpos : volume (limitTouch U K) ≠ 0 := by
    have h1 := measure_limitTouch hU (K := K) (c := c) fun n => htouch _ (hU n)
    have h2 : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    exact (h2.trans_le h1).ne'
  have hslope : ∀ x, ∃ p : ℝ⁴ →L[ℝ] ℝ, x ∈ limitTouch U K →
      ∀ z ∈ closedBall (0 : ℝ⁴) (1 / 2),
        |v z - v x - p (z - x)| ≤ K / 2 * ‖z - x‖ ^ 2 := fun x => by
    by_cases hx : x ∈ limitTouch U K
    · obtain ⟨p, hp⟩ := limitTouch_slope hU hv hx
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose P hP using hslope
  have hPL : LipschitzOnWith (Real.toNNReal (7 * (K / 2))) P (limitTouch U K) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    exact slope_lipschitz limitTouch_subset hP hx hy
  obtain ⟨x₀, hx₀, hdiff, hdens⟩ := exists_density_point hSm hSpos hPL
  obtain ⟨A, hA⟩ := hdiff
  -- closeness of the solutions to a quadratic polynomial
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (96 * (4 * ‖A‖ + 64)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    have := norm_nonneg A
    linarith
  have hεA : 96 * ε * (4 * ‖A‖ + 64 * ε) ≤ 1 := by
    calc 96 * ε * (4 * ‖A‖ + 64 * ε) ≤ 96 * ε * (4 * ‖A‖ + 64 * 1) := by gcongr
      _ = 1 := by rw [hε]; field_simp
  obtain ⟨r, hr0, hr8, hr⟩ := second_order limitTouch_subset (by positivity) hP hx₀ hA hdens
    (half_pos hε0)
  have hx₀4 : ‖x₀‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp (limitTouch_subset hx₀)
  have hball : closedBall x₀ r ⊆ closedBall (0 : ℝ⁴) (1 / 2) := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_zero_right]
    linarith
  obtain ⟨K₁, hK₁⟩ := exists_laplacian_bound_of_close hΛ hr0 hε0 (P x₀) A hεA
  obtain ⟨C, hC⟩ := exists_doubling_bound hΛ (ρ := r / 4) (by positivity) (by linarith) K₁
  have hev : ∀ᶠ k in atTop, Real.log (Δ (U k) 0) ≤ C := by
    filter_upwards [hlim (ε / 2 * r ^ 2) (by positivity)] with k hk
    refine hC (U k) x₀ (hU k) hx₀4 fun z _ hz => ?_
    refine hK₁ (U k) x₀ (v x₀) (hU k) (hball.trans (closedBall_subset_ball (by norm_num)))
      (fun z hz => ?_) z (ball_subset_closedBall hz)
    have h1 := hk z (hball hz)
    have h2 := hr z hz
    calc |U k z - (v x₀ + P x₀ (z - x₀) + A (z - x₀) (z - x₀) / 2)|
        ≤ |U k z - v z| + |v z - (v x₀ + P x₀ (z - x₀) + A (z - x₀) (z - x₀) / 2)| :=
          abs_sub_le _ _ _
      _ ≤ ε / 2 * r ^ 2 + ε / 2 * r ^ 2 := add_le_add h1 h2
      _ = ε * r ^ 2 := by ring
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp C)
  obtain ⟨k, hk1, hk2⟩ := (hev.and (eventually_ge_atTop N)).exists
  have h1 : ((φ k : ℕ) : ℝ) < Δ (U k) 0 := hbig (φ k)
  have h2 : (N : ℝ) ≤ φ k := by exact_mod_cast hk2.trans (hφ.id_le k)
  have h3 : Δ (U k) 0 ≤ Real.exp C := by
    rw [← Real.log_le_iff_le_exp ((hU k).pos 0 (by simp))]
    exact hk1
  linarith

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
