/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallSmoothing
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Bounds for derivatives and derivatives of averages

For a symmetric continuous real bilinear form on a real inner product space, `|B(u,u)| ≤ C ‖u‖²`
with `C ≥ 0` gives `‖B‖ ≤ C` (`norm_bilin_le`). For a `C²` function with `|f| ≤ ε` and Hessian norm
at most `K` on a closed ball of radius `τ > 0`, the derivative norm at the centre is at most
`2 ε / τ + K τ` (`norm_fderiv_le_of_small`). For an a.e. strongly measurable function with
finite-dimensional target, Lipschitz on the open ball of radius `R` about zero, mollification
differentiates under the integral at `x₀` when `r > 0` and `‖x₀‖ + r < R`
(`hasFDerivAt_mollify_of_lipschitz`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ}

theorem norm_bilin_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ u v, B u v = B v u) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ u, |B u u| ≤ C * ‖u‖ ^ 2) : ‖B‖ ≤ C := by
  have h1 : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |B u v| ≤ C := fun u v hu hv ↦ by
    have e : B u v = 1 / 4 * (B (u + v) (u + v) - B (u - v) (u - v)) := by
      simp only [map_add, map_sub, add_apply, sub_apply]
      rw [hs v u]; ring
    have h2 := parallelogram_law_with_norm ℝ u v
    have h3 := abs_le.mp (hB (u + v))
    have h4 := abs_le.mp (hB (u - v))
    have h5 : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
      rw [hu, hv] at h2
      nlinarith
    have h6 : C * ‖u + v‖ ^ 2 + C * ‖u - v‖ ^ 2 = 4 * C := by rw [← mul_add, h5]; ring
    rw [e, abs_le]
    constructor <;> linarith
  refine B.opNorm_le_bound₂ hC fun u v ↦ ?_
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  have hu0 := norm_pos_iff.mpr hu
  have hv0 := norm_pos_iff.mpr hv
  have h2 := h1 (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne'])
  have e : B (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) = ‖u‖⁻¹ * ‖v‖⁻¹ * B u v := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < ‖u‖⁻¹ * ‖v‖⁻¹)] at h2
  rw [Real.norm_eq_abs]
  calc |B u v| = ‖u‖ * ‖v‖ * (‖u‖⁻¹ * ‖v‖⁻¹ * |B u v|) := by field_simp
    _ ≤ ‖u‖ * ‖v‖ * C := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * ‖u‖ * ‖v‖ := by ring

theorem norm_fderiv_le_of_small {f : En n → ℝ} (hf : ContDiff ℝ 2 f) {x : En n} {τ ε K : ℝ}
    (hτ : 0 < τ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (h2 : ∀ y ∈ Metric.closedBall x τ, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K)
    (h0 : ∀ y ∈ Metric.closedBall x τ, |f y| ≤ ε) : ‖fderiv ℝ f x‖ ≤ 2 * ε / τ + K * τ := by
  have hx : x ∈ Metric.closedBall x τ := Metric.mem_closedBall_self hτ.le
  have hconv := convex_closedBall x τ
  have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h3 : ∀ y ∈ Metric.closedBall x τ, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * τ := fun y hy ↦ by
    have := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f)
      (fun z _ ↦ (hd1.differentiable (by norm_num)) z) h2 hx hy
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hK)
    simpa [dist_eq_norm] using hy
  have h4 : ∀ y ∈ Metric.closedBall x τ, ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ K * τ * τ :=
    fun y hy ↦ by
      have := hconv.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f x)
        (fun z _ ↦ (hf.differentiable (by norm_num)) z) h3 hx hy
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa [dist_eq_norm] using hy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv0 := norm_pos_iff.mpr hv
  set w := (τ * ‖v‖⁻¹) • v with hw
  have hwn : ‖w‖ = τ := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hxw : x + w ∈ Metric.closedBall x τ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hwn]
  have h5 := h4 _ hxw
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h5
  have h6 : |fderiv ℝ f x w| ≤ 2 * ε + K * τ * τ := by
    have a := abs_le.mp h5
    have b := abs_le.mp (h0 _ hxw)
    have c := abs_le.mp (h0 _ hx)
    rw [abs_le]; constructor <;> linarith
  have h7 : fderiv ℝ f x v = ‖v‖ / τ * fderiv ℝ f x w := by
    rw [hw, map_smul, smul_eq_mul]; field_simp
  rw [h7, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ‖v‖ / τ)]
  calc ‖v‖ / τ * |fderiv ℝ f x w| ≤ ‖v‖ / τ * (2 * ε + K * τ * τ) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (2 * ε / τ + K * τ) * ‖v‖ := by field_simp

theorem hasFDerivAt_mollify_of_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : En n → V} {L : NNReal} {R r : ℝ} (hr : 0 < r)
    (hf : LipschitzOnWith L f (Metric.ball 0 R)) (hfm : AEStronglyMeasurable f)
    {x₀ : En n} (hx₀ : ‖x₀‖ + r < R) :
    HasFDerivAt (fun x ↦ ∫ q, mollifier n r hr q • f (x - q))
      (∫ q, mollifier n r hr q • fderiv ℝ f (x₀ - q)) x₀ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  set p := mollifier n r hr with hp
  have hpc : Continuous p := (mollifier_contDiff hr).continuous
  set s := Metric.ball x₀ (R - ‖x₀‖ - r) with hs
  have hs0 : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds _ (by linarith)
  have hin : ∀ x ∈ s, ∀ q, p q ≠ 0 → x - q ∈ Metric.ball (0 : En n) R := fun x hx q hq ↦ by
    have h1 : ‖q‖ ≤ r := by
      by_contra h; exact hq (mollifier_zero hr (not_le.mp h))
    rw [hs, Metric.mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    calc ‖x - q‖ = ‖(x - x₀) + x₀ - q‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖x₀‖ + ‖q‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < R := by linarith
  have hmeas : ∀ x : En n, AEStronglyMeasurable (fun q ↦ f (x - q)) :=
    fun x ↦ hfm.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left volume x)
  have hdiff : ∀ᵐ q : En n, x₀ - q ∈ Metric.ball (0 : En n) R → DifferentiableAt ℝ f (x₀ - q) := by
    have h1 : ∀ᵐ y : En n, y ∈ Metric.ball (0 : En n) R → DifferentiableAt ℝ f y := by
      filter_upwards [hf.ae_differentiableWithinAt_of_mem] with y hy hyR
      exact (hy hyR).differentiableAt (Metric.isOpen_ball.mem_nhds hyR)
    exact (quasiMeasurePreserving_sub_left volume x₀).ae h1
  obtain ⟨B, hB⟩ : ∃ B, ∀ y ∈ Metric.ball (0 : En n) R, ‖f y‖ ≤ B := by
    refine ⟨‖f x₀‖ + L * (2 * R), fun y hy ↦ ?_⟩
    have hx₀R : x₀ ∈ Metric.ball (0 : En n) R := by rw [mem_ball_zero_iff]; linarith
    have h1 := hf.dist_le_mul y hy x₀ hx₀R
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : ‖y - x₀‖ ≤ 2 * R := by
      rw [mem_ball_zero_iff] at hy hx₀R
      linarith [norm_sub_le y x₀]
    calc ‖f y‖ = ‖(f y - f x₀) + f x₀‖ := by congr 1; abel
      _ ≤ ‖f y - f x₀‖ + ‖f x₀‖ := norm_add_le _ _
      _ ≤ L * (2 * R) + ‖f x₀‖ := by
          have := mul_le_mul_of_nonneg_left h2 L.2
          have h3 : (L : ℝ) * ‖y - x₀‖ ≤ L * (2 * R) := this
          linarith
      _ = _ := by ring
  have hpi : Integrable p := hpc.integrable_of_hasCompactSupport (mollifier_compact hr)
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (F := fun x q ↦ p q • f (x - q)) (F' := fun q ↦ p q • fderiv ℝ f (x₀ - q))
    (bound := fun q ↦ p q * L) hs0 ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x ↦ hpc.aestronglyMeasurable.smul (hmeas x)
  · refine (hpi.mul_const B).mono' (hpc.aestronglyMeasurable.smul (hmeas x₀))
      (Eventually.of_forall fun q ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg hr q)]
    by_cases hq : p q = 0
    · have hq' : mollifier n r hr q = 0 := hq
      rw [hq, hq']; simp
    · exact mul_le_mul_of_nonneg_left (hB _ (hin x₀ (mem_of_mem_nhds hs0) q hq))
        (mollifier_nonneg hr q)
  · have h1 : Measurable (fderiv ℝ f) := measurable_fderiv ℝ f
    have h2 : Measurable fun q : En n ↦ fderiv ℝ f (x₀ - q) := h1.comp (by fun_prop)
    exact hpc.aestronglyMeasurable.smul h2.aestronglyMeasurable
  · refine Eventually.of_forall fun q ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    by_cases hq : p q = 0
    · simp [hq]
    · have h1 := hf.dist_le_mul _ (hin x hx q hq) _ (hin y hy q hq)
      rw [dist_smul₀, Real.norm_of_nonneg (mollifier_nonneg hr q), dist_sub_right] at *
      have h2 : |p q * L| = p q * L := abs_of_nonneg (mul_nonneg (mollifier_nonneg hr q) L.2)
      rw [Real.coe_nnabs, h2, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (mollifier_nonneg hr q)
  · exact hpi.mul_const _
  · filter_upwards [hdiff] with q hq
    by_cases hq0 : p q = 0
    · simp only [hq0, zero_smul]
      exact hasFDerivAt_const _ _
    · have h1 := (hq (hin x₀ (mem_of_mem_nhds hs0) q hq0)).hasFDerivAt
      have h2 : HasFDerivAt (fun x ↦ f (x - q)) (fderiv ℝ f (x₀ - q)) x₀ :=
        (h1.comp x₀ ((hasFDerivAt_id x₀).sub_const q)).congr_fderiv (by ext v; rfl)
      exact h2.const_smul (p q)

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
