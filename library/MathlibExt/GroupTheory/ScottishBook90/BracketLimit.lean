/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ScottishBook90.LocalProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rescaling the local group operations

Let `G` be a real analytic Lie group modeled on a real normed space `E`. In the centered
identity chart, as `(x, y) → (0, 0)`, the operator norm of
`rightPartial G (x, y) - (ContinuousLinearMap.id ℝ E + mixed G x)` is little-o of `‖x‖`.
The mean value inequality in the second variable then shows that
`product G (x, y) - x - y - mixed G x y` is little-o of `‖x‖ * ‖y‖` in the same limit.
-/

noncomputable section

open Filter Topology Asymptotics Metric
open scoped Manifold ContDiff

namespace LieGroup.IdentityChart

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ⊤ G]

private lemma strict_along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × E → F} {n : ℕ∞ω} (h : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    (fun p : E × E => f p - f (0, p.2) - fderiv ℝ f 0 (p.1, 0)) =o[𝓝 0] Prod.fst := by
  have ht : Tendsto (fun p : E × E => (p, ((0 : E), p.2))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto)
  have hs := (h.hasStrictFDerivAt_fderiv hn).isLittleO.comp_tendsto ht
  rw [isLittleO_iff] at hs ⊢
  intro ε hε
  filter_upwards [hs hε] with ⟨x, y⟩ hxy
  simpa [Function.comp_def, -map_sub, Prod.mk_sub_mk] using hxy

variable (E G)

private lemma partial_error : (fun p : E × E =>
    rightPartial G p - (ContinuousLinearMap.id ℝ E + mixed G p.1)) =o[𝓝 0] Prod.fst := by
  have h : (fun y : E => product G (0, y)) =ᶠ[𝓝 0] id := by
    simpa [product, EventuallyEq] using coord_point E G
  have h' : ∀ᶠ y : E in 𝓝 0, rightPartial G (0, y) = ContinuousLinearMap.id ℝ E := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact hy.fderiv_eq.trans (fderiv_id ..)
  refine (strict_along (smooth_rightPartial E G) one_ne_zero).congr' ?_ .rfl
  filter_upwards [(continuousAt_snd (p := (0 : E × E))).tendsto.eventually h'] with p hp
  rw [hp, ← sub_add_eq_sub_sub]
  rfl

private lemma product_error : (fun p : E × E =>
    product G p - p.1 - p.2 - mixed G p.1 p.2) =o[𝓝 0] fun p => ‖p.1‖ * ‖p.2‖ := by
  rw [isLittleO_iff]
  intro ε hε
  have hd := (smooth_product E G).eventually (by simp)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (((partial_error E G).bound hε).and hd)
  filter_upwards [Metric.ball_mem_nhds (0 : E × E) hδ,
    (continuousAt_fst (p := (0 : E × E))).tendsto.eventually (coord_point E G)] with ⟨x,y⟩ hxy hx
  have hs (w : E) (hw : w ∈ closedBall 0 ‖y‖) : dist (x, w) (0 : E × E) < δ := by
    rw [dist_zero_right, Prod.norm_def]
    rw [mem_ball, dist_zero_right, Prod.norm_def] at hxy
    rw [mem_closedBall, dist_zero_right] at hw
    exact lt_of_le_of_lt (max_le_max le_rfl hw) hxy
  have hf (w : E) (hw : w ∈ closedBall 0 ‖y‖) :
      DifferentiableAt ℝ (fun z => product G (x, z)) w := by
    exact ((h (hs w hw)).2.differentiableAt (by simp)).comp (f := fun z => (x, z)) w
      (hasFDerivAt_prodMk_right x w).differentiableAt
  have hb (w : E) (hw : w ∈ closedBall 0 ‖y‖) :
      ‖fderiv ℝ (fun z => product G (x, z)) w -
        (ContinuousLinearMap.id ℝ E + mixed G x)‖ ≤ ε * ‖x‖ := (h (hs w hw)).1
  have hm := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le' hf hb
    (mem_closedBall_self (norm_nonneg _)) (show y ∈ closedBall 0 ‖y‖ by simp)
  have hx0 : product G (x, (0 : E)) = x := by simpa [product] using hx
  simpa only [hx0, sub_zero, add_apply, ContinuousLinearMap.id_apply, sub_add_eq_sub_sub,
    mul_assoc, Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))] using hm

/-- In the centered identity chart of a real analytic Lie group, the difference between the
product of `x` and `y` and their sum is little-o of `y` as `(x, y)` tends to zero. -/
public lemma product_increment : (fun p : E × E => product G p - p.1 - p.2) =o[𝓝 0]
    Prod.snd := by
  have ht : Tendsto (fun p : E × E => (p, (p.1, (0 : E)))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds (continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds)
  have hs := ((smooth_product E G).hasStrictFDerivAt_fderiv (by simp)).isLittleO.comp_tendsto ht
  have hd := ((smooth_product E G).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun y : E => ((0 : E), y)) 0 (hasFDerivAt_prodMk_right (0 : E) 0)
  have he (y : E) : fderiv ℝ (product G) 0 (0, y) = y :=
    DFunLike.congr_fun (hd.fderiv.symm.trans (rightPartial_zero E G)) y
  rw [isLittleO_iff] at hs ⊢
  intro ε hε
  filter_upwards [hs hε, (continuousAt_fst (p := (0 : E × E))).tendsto.eventually
    (coord_point E G)] with ⟨x, y⟩ hxy hx
  have hx0 : product G (x, (0 : E)) = x := by simpa [product] using hx
  simpa [Function.comp_def, -map_sub, Prod.mk_sub_mk, hx0, he] using hxy

private lemma quotient_increment : (fun p : E × E => quotient G p - (p.1 - p.2)) =o[𝓝 0]
    fun p => p.1 - p.2 := by
  have ht : Tendsto (fun p : E × E => (p, (p.2, p.2))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds continuousAt_snd.tendsto)
  have hs := ((smooth_quotient E G).hasStrictFDerivAt_fderiv (by simp)).isLittleO.comp_tendsto ht
  have hd := ((smooth_quotient E G).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun x : E => (x, (0 : E))) 0 (hasFDerivAt_prodMk_left (0 : E) 0)
  have h : (fun x : E => quotient G (x, 0)) =ᶠ[𝓝 0] id := by
    simpa [quotient, EventuallyEq] using coord_point E G
  have he (x : E) : fderiv ℝ (quotient G) 0 (x, 0) = x :=
    DFunLike.congr_fun (hd.fderiv.symm.trans (h.fderiv_eq.trans (fderiv_id ..))) x
  rw [isLittleO_iff] at hs ⊢
  intro ε hε
  filter_upwards [hs hε] with ⟨x, y⟩ hxy
  have hy : quotient G (y, y) = 0 := by simp [quotient]
  simpa [Function.comp_def, -map_sub, Prod.mk_sub_mk, hy, he] using hxy

variable {E G}
variable {r : ℕ → ℝ} {x y : ℕ → E} {a b : E}

private lemma scaled_bound (hr : ∀ n, 0 < r n)
    (hx : Tendsto (fun n => (r n)⁻¹ • x n) atTop (𝓝 a)) : x =O[atTop] r := by
  refine IsBigO.of_bound (‖a‖ + 1) ?_
  filter_upwards [hx.norm.eventually_lt_const (lt_add_one ‖a‖)] with n hn
  rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr (hr n).ne')] at hn
  exact hn.le.trans_eq (mul_comm _ _)

/-- If the real scales `r n` are positive and tend to zero, and `(r n)⁻¹ • x n` converges
in a real normed space, then `x n` tends to zero. -/
public lemma tendsto_of_scaled (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hx : Tendsto (fun n => (r n)⁻¹ • x n) atTop (𝓝 a)) : Tendsto x atTop (𝓝 0) := by
  simpa [smul_inv_smul₀ (hr _).ne'] using hr₀.smul hx

variable (G)

/-- Let `G` be a real analytic Lie group modeled on a real normed space `E`. Suppose the real
scales `r n` are positive for every `n` and tend to zero. If `x n → 0` and `(r n)⁻¹ • y n → b`
in `E`, then the rescaled right increment in the centered identity chart satisfies
`(r n)⁻¹ • (product G (x n, y n) - x n) → b`. -/
public lemma scaled_increment (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto (fun n => (r n)⁻¹ • y n) atTop (𝓝 b)) :
    Tendsto (fun n => (r n)⁻¹ • (product G (x n, y n) - x n)) atTop (𝓝 b) := by
  have hp := hx.prodMk_nhds (tendsto_of_scaled hr hr₀ hy)
  have h := ((product_increment E G).comp_tendsto hp).trans_isBigO (scaled_bound hr hy)
  simpa only [Function.comp_def, smul_sub, sub_add_cancel, zero_add] using
    h.tendsto_inv_smul_nhds_zero.add hy

/-- In a real analytic Lie group's centered chart, suppose `r n` is positive and tends to zero.
If scaling `x n` and `y n` by `(r n)⁻¹` gives limits `a` and `b`, then scaling their chart
product by the same factor gives the limit `a + b`. -/
public lemma scaled_product (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hx : Tendsto (fun n => (r n)⁻¹ • x n) atTop (𝓝 a))
    (hy : Tendsto (fun n => (r n)⁻¹ • y n) atTop (𝓝 b)) :
    Tendsto (fun n => (r n)⁻¹ • product G (x n, y n)) atTop (𝓝 (a + b)) := by
  simpa only [smul_sub, add_sub_cancel] using
    hx.add (scaled_increment G hr hr₀ (tendsto_of_scaled hr hr₀ hx) hy)

/-- In a real analytic Lie group's centered chart, let `x n` and `y n` tend to zero and `r n` be
positive. If `(r n)⁻¹ • (x n - y n)` tends to `a`, the chart right quotient scaled by
`(r n)⁻¹` also tends to `a`. -/
public lemma scaled_quotient (hr : ∀ n, 0 < r n) (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0))
    (hd : Tendsto (fun n => (r n)⁻¹ • (x n - y n)) atTop (𝓝 a)) :
    Tendsto (fun n => (r n)⁻¹ • quotient G (x n, y n)) atTop (𝓝 a) := by
  have h := ((quotient_increment E G).comp_tendsto (hx.prodMk_nhds hy)).trans_isBigO
    (scaled_bound (x := fun n => x n - y n) hr hd)
  simpa only [Function.comp_def, smul_sub, sub_add_cancel, zero_add] using
    h.tendsto_inv_smul_nhds_zero.add hd

private lemma scaled_mixed (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hx : Tendsto (fun n => (r n)⁻¹ • x n) atTop (𝓝 a))
    (hy : Tendsto (fun n => (r n)⁻¹ • y n) atTop (𝓝 b)) :
    Tendsto (fun n => (r n * r n)⁻¹ • (product G (x n, y n) - x n - y n))
      atTop (𝓝 (mixed G a b)) := by
  have hp := (tendsto_of_scaled hr hr₀ hx).prodMk_nhds (tendsto_of_scaled hr hr₀ hy)
  have he := ((product_error E G).comp_tendsto hp).trans_isBigO
    ((scaled_bound hr hx).norm_left.mul (scaled_bound hr hy).norm_left)
  have hc : Continuous (fun p : E × E => mixed G p.1 p.2) :=
    ((mixed G).continuous.comp continuous_fst).clm_apply continuous_snd
  have hm : Tendsto (fun n => (r n * r n)⁻¹ • mixed G (x n) (y n)) atTop (𝓝 (mixed G a b)) := by
    simpa only [Function.comp_def, map_smul, smul_apply, smul_smul,
      mul_inv_rev] using (hc.tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def, smul_sub, sub_add_cancel, zero_add] using
    he.tendsto_inv_smul_nhds_zero.add hm

/-- Let `G` be a real analytic Lie group modeled on a real normed space `E`. Suppose the real
scales `r n` are positive for every `n` and tend to zero. If `(r n)⁻¹ • x n → a` and
`(r n)⁻¹ • y n → b` in `E`, then the commutator in the centered identity chart,
`quotient G (product G (x n, y n), product G (y n, x n))`, scaled by `(r n * r n)⁻¹`,
tends to `mixed G a b - mixed G b a`. -/
public theorem scaled_commutator (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hx : Tendsto (fun n => (r n)⁻¹ • x n) atTop (𝓝 a))
    (hy : Tendsto (fun n => (r n)⁻¹ • y n) atTop (𝓝 b)) :
    Tendsto (fun n => (r n * r n)⁻¹ •
      quotient G (product G (x n, y n), product G (y n, x n))) atTop
      (𝓝 (mixed G a b - mixed G b a)) := by
  have h := (scaled_mixed G hr hr₀ hx hy).sub (scaled_mixed G hr hr₀ hy hx)
  refine scaled_quotient G (r := fun n => r n * r n) (fun n => mul_pos (hr n) (hr n))
    (tendsto_of_scaled hr hr₀ (scaled_product G hr hr₀ hx hy))
    (tendsto_of_scaled hr hr₀ (scaled_product G hr hr₀ hy hx)) ?_
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [← smul_sub]
  congr 1
  abel

end LieGroup.IdentityChart
