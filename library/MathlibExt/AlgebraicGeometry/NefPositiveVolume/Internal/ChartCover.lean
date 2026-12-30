/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SubsolutionOps

/-!
# Finite covers by chart balls and mollification in charts

A compact Hausdorff smooth manifold has a finite cover by chart balls with subordinate smooth bumps
(`ChartCover`, `exists_chartCover`). Functions in charts are cut off and mollified. For a fixed
positive radius, a common absolute bound on continuous inputs and a fixed `z₀`, the mollifications
satisfy a common Lipschitz estimate relative to `z₀` for `‖z - z₀‖ ≤ 1` (`mollify_equi`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

-- A finite cover of the manifold by chart balls with bump functions. The data are a finite set `t`
-- of points and, for every point `a`, a radius `ρ a > 0` and a smooth function `θ a` with values in
-- `[0, 1]`. The closed ball of radius `10 * ρ a` around the coordinate of `a` lies in the target of
-- the chart at `a`, the points of the support of `θ a` lie in the source of this chart and have
-- coordinates in the closed ball of radius `2 * ρ a`, and for every point `x` there is `a ∈ t` with
-- `θ a x = 1`.
structure ChartCover (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (En n) M] where
  -- The centres of the chart balls.
  t : Finset M
  -- The radii.
  ρ : M → ℝ
  ρ_pos : ∀ a, 0 < ρ a
  ball : ∀ a, Metric.closedBall (realChart n a a) (10 * ρ a) ⊆ (realChart n a).target
  -- The bump functions.
  θ : M → M → ℝ
  smooth : ∀ a, Smooth n (θ a)
  nonneg : ∀ a x, 0 ≤ θ a x
  le_one : ∀ a x, θ a x ≤ 1
  supp : ∀ a, ∀ x ∈ tsupport (θ a), x ∈ (realChart n a).source ∧
    realChart n a x ∈ Metric.closedBall (realChart n a a) (2 * ρ a)
  cover : ∀ x, ∃ a ∈ t, θ a x = 1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]

theorem exists_chartCover [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ, En n) ∞ M] :
    Nonempty (ChartCover n M) := by
  have h1 : ∀ a : M, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (realChart n a a) (10 * r) ⊆
    (realChart n a).target := by
    intro a
    obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (extChartAt_target_mem_nhds (I := 𝓘(ℝ, En n)) a)
    exact ⟨ε / 10, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num)]⟩
  choose ρ hρ hball using h1
  let f : ∀ a : M, SmoothBumpFunction 𝓘(ℝ, En n) a := fun a ↦
    ⟨⟨ρ a, 2 * ρ a, hρ a, by linarith [hρ a]⟩, by
      refine inter_subset_left.trans (Subset.trans ?_ (hball a))
      exact Metric.closedBall_subset_closedBall (by linarith [hρ a])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun a ↦ {x | f a x = 1})
    fun a _ ↦ (f a).eventuallyEq_one
  refine ⟨⟨t, ρ, hρ, hball, fun a ↦ f a, fun a ↦ (f a).contMDiff, fun a x ↦ (f a).nonneg,
    fun a x ↦ (f a).le_one, fun a x hx ↦ ?_, fun x ↦ ?_⟩⟩
  · have h2 := (f a).tsupport_subset_symm_image_closedBall hx
    obtain ⟨z, ⟨hz, -⟩, rfl⟩ := h2
    have hz2 : z ∈ (realChart n a).target := hball a
      (Metric.closedBall_subset_closedBall (by linarith [hρ a]) hz)
    refine ⟨(realChart n a).map_target hz2, ?_⟩
    rw [(realChart n a).right_inv hz2]
    exact hz
  · have := ht.2 (mem_univ x)
    simpa using this

-- A smooth function on `ℂⁿ` which equals `1` on the closed ball of radius `8 * ρ a` around the
-- coordinate of `a` and vanishes outside of the open ball of radius `9 * ρ a`.
def chartCutoff (𝒞 : ChartCover n M) (a : M) : ContDiffBump (realChart n a a) :=
  ⟨8 * 𝒞.ρ a, 9 * 𝒞.ρ a, by linarith [𝒞.ρ_pos a], by linarith [𝒞.ρ_pos a]⟩

-- The function `v` read in the chart at `a` and multiplied by the cutoff function
-- `chartCutoff 𝒞 a`, as a function on `ℂⁿ`.
def cutInChart (𝒞 : ChartCover n M) (v : M → ℝ) (a : M) (z : En n) : ℝ :=
    chartCutoff 𝒞 a z * inChart n v a z

variable (𝒞 : ChartCover n M)

theorem cutInChart_eq (v : M → ℝ) {a : M} {z : En n}
    (hz : z ∈ Metric.ball (realChart n a a) (8 * 𝒞.ρ a)) :
    cutInChart 𝒞 v a =ᶠ[𝓝 z] inChart n v a := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  have : chartCutoff 𝒞 a y = 1 := (chartCutoff 𝒞 a).one_of_mem_closedBall
    (Metric.ball_subset_closedBall hy)
  rw [cutInChart, this, one_mul]

theorem abs_cutInChart_le {v : M → ℝ} {C : ℝ} (hv : ∀ x, |v x| ≤ C) (a : M) (z : En n) :
    |cutInChart 𝒞 v a z| ≤ C := by
  rw [cutInChart, abs_mul, abs_of_nonneg (chartCutoff 𝒞 a).nonneg]
  calc chartCutoff 𝒞 a z * |inChart n v a z| ≤ 1 * C :=
        mul_le_mul (chartCutoff 𝒞 a).le_one (hv _) (abs_nonneg _) zero_le_one
    _ = C := one_mul _

variable [IsManifold 𝓘(ℝ, En n) ∞ M]

theorem cutInChart_contDiff {v : M → ℝ} (hv : Smooth n v) (a : M) :
    ContDiff ℝ ∞ (cutInChart 𝒞 v a) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ (realChart n a).target
  · exact (chartCutoff 𝒞 a).contDiffAt.mul (hv.inChart_contDiffAt hz)
  · have h1 : z ∉ Metric.closedBall (realChart n a a) (9 * 𝒞.ρ a) := fun h ↦ hz (𝒞.ball a
      (Metric.closedBall_subset_closedBall (by linarith [𝒞.ρ_pos a]) h))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with y hy
    have : chartCutoff 𝒞 a y = 0 := (chartCutoff 𝒞 a).zero_of_le_dist (by
      have := hy
      rw [mem_compl_iff, Metric.mem_closedBall, not_le] at this
      exact this.le)
    rw [cutInChart, this, zero_mul]

-- The average of `cutInChart 𝒞 v a` against the mollifier of radius `r`.
def chartMollify (r : ℝ) (hr : 0 < r) (v : M → ℝ) (a : M) : En n → ℝ :=
    mollify (mollifier n r hr) (cutInChart 𝒞 v a)

theorem chartMollify_contDiff {r : ℝ} (hr : 0 < r) {v : M → ℝ} (hv : Smooth n v) (a : M) :
    ContDiff ℝ ∞ (chartMollify 𝒞 r hr v a) :=
  mollify_contDiff (mollifier_contDiff hr) (mollifier_compact hr)
    (cutInChart_contDiff 𝒞 hv a).continuous

theorem abs_mollify_le {r : ℝ} (hr : 0 < r) {U : En n → ℝ} (hU : Continuous U) {C : ℝ}
    (hC : ∀ z, |U z| ≤ C) (z : En n) : |mollify (mollifier n r hr) U z| ≤ C := by
  have hk := mollifier_integral (n := n) hr
  have hi : ∀ g : En n → ℝ, Continuous g → Integrable fun q ↦ mollifier n r hr q * g q := fun g hg ↦
    mollify_integrable (mollifier_contDiff hr).continuous (mollifier_compact hr) hg
  have hU' : Continuous fun q ↦ U (z - q) := hU.comp (by fun_prop)
  have e : ∀ c : ℝ, ∫ q, mollifier n r hr q * c = c :=
    fun c ↦ by rw [integral_mul_const, hk, one_mul]
  rw [abs_le]
  constructor
  · rw [← e (-C)]
    exact integral_mono (hi _ continuous_const) (hi _ hU') fun q ↦
      mul_le_mul_of_nonneg_left (abs_le.mp (hC _)).1 (mollifier_nonneg hr q)
  · conv_rhs => rw [← e C]
    exact integral_mono (hi _ hU') (hi _ continuous_const) fun q ↦
      mul_le_mul_of_nonneg_left (abs_le.mp (hC _)).2 (mollifier_nonneg hr q)

theorem mollify_equi {r : ℝ} (hr : 0 < r) (C : ℝ) (z₀ : En n) : ∃ L, 0 ≤ L ∧
    ∀ U : En n → ℝ, Continuous U → (∀ z, |U z| ≤ C) → ∀ z, ‖z - z₀‖ ≤ 1 →
      |mollify (mollifier n r hr) U z - mollify (mollifier n r hr) U z₀| ≤ L * ‖z - z₀‖ := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    (mollifier_compact (n := n) hr)
    ((mollifier_contDiff hr).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) (by norm_num)
  set V : ℝ := (volume : Measure (En n)).real (Metric.closedBall z₀ (r + 1)) with hV
  refine ⟨L * |C| * V, by positivity, fun U hU hC z hz ↦ ?_⟩
  have hsub : ∀ w : En n, mollify (mollifier n r hr) U w = ∫ y, mollifier n r hr (w - y) * U y :=
    fun w ↦ by
    rw [mollify, ← integral_sub_left_eq_self (fun q ↦ mollifier n r hr q * U (w - q)) volume w]
    simp
  have hpc : Continuous (mollifier n r hr) := (mollifier_contDiff hr).continuous
  have hi : ∀ w : En n, Integrable fun y ↦ mollifier n r hr (w - y) * U y := fun w ↦ by
    have h1 := mollify_integrable hpc (mollifier_compact hr) (g := fun q ↦ U (w - q))
      (hU.comp (by fun_prop))
    have h2 := h1.comp_sub_left w
    simpa using h2
  rw [hsub, hsub, ← integral_sub (hi z) (hi z₀)]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hbound : ∀ y, ‖mollifier n r hr (z - y) * U y - mollifier n r hr (z₀ - y) * U y‖ ≤
      (Metric.closedBall z₀ (r + 1)).indicator (fun _ ↦ L * |C| * ‖z - z₀‖) y := fun y ↦ by
    rw [← sub_mul, norm_mul]
    by_cases hy : y ∈ Metric.closedBall z₀ (r + 1)
    · rw [indicator_of_mem hy]
      have h1 : ‖mollifier n r hr (z - y) - mollifier n r hr (z₀ - y)‖ ≤ L * ‖z - z₀‖ := by
        have := hL.dist_le_mul (z - y) (z₀ - y)
        rwa [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at this
      have h2 : ‖U y‖ ≤ |C| := (hC y).trans (le_abs_self C)
      calc _ ≤ (L * ‖z - z₀‖) * |C| := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hy]
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      have e1 : mollifier n r hr (z₀ - y) = 0 := mollifier_zero hr (by rw [norm_sub_rev]; linarith)
      have e2 : mollifier n r hr (z - y) = 0 := mollifier_zero hr (by
        have : ‖y - z₀‖ ≤ ‖z - y‖ + ‖z - z₀‖ := by
          calc ‖y - z₀‖ = ‖(z - z₀) - (z - y)‖ := by congr 1; abel
            _ ≤ ‖z - z₀‖ + ‖z - y‖ := norm_sub_le _ _
            _ = _ := by ring
        linarith)
      rw [e1, e2]; simp
  have hint : Integrable ((Metric.closedBall z₀ (r + 1)).indicator
      fun _ : En n ↦ L * |C| * ‖z - z₀‖) := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact integrableOn_const (hs := (isCompact_closedBall _ _).measure_lt_top.ne)
  have h3 := norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
    smul_eq_mul] at h3
  calc _ ≤ _ := h3
    _ = _ := by rw [hV]; ring

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
