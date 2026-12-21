/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LegendreFunction
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Filter Topology Set Real
open MathlibExt.Analysis.Convex.MirrorDescent MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.Analysis.Convex.LegendreFunction

/-! ## The half-line `{x | 0 < x₀}` of `ℝ¹ = Fin 1 → ℝ` -/

-- The open half-line `D = {x | 0 < x₀}`; its closure is `{x | 0 ≤ x₀}` and its boundary is `{0}`.
private def halfLine : Set (Fin 1 → ℝ) := {x | 0 < x 0}

private lemma isOpen_halfLine : IsOpen halfLine :=
  isOpen_lt continuous_const (continuous_apply 0)

private lemma convex_halfLine : Convex ℝ halfLine :=
  (convex_Ioi (0 : ℝ)).is_linear_preimage
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear

private lemma closure_halfLine_subset : closure halfLine ⊆ {x | 0 ≤ x 0} :=
  closure_minimal (fun x (hx : x ∈ halfLine) => by
    simp only [halfLine, mem_ofPred_eq] at hx ⊢
    exact hx.le) (isClosed_le continuous_const (continuous_apply 0))

private lemma zero_mem_closure_halfLine : (0 : Fin 1 → ℝ) ∈ closure halfLine := by
  refine mem_closure_of_tendsto (f := fun n : ℕ => fun _ : Fin 1 => 1 / ((n : ℝ) + 1))
    (b := atTop) ?_ (Eventually.of_forall fun n => ?_)
  · exact tendsto_pi_nhds.2 fun _ => by
      simpa only [Pi.zero_apply] using tendsto_one_div_add_atTop_nhds_zero_nat
  · simp only [halfLine, mem_ofPred_eq]
    positivity

private lemma zero_mem_boundary : (0 : Fin 1 → ℝ) ∈ closure halfLine \ halfLine :=
  ⟨zero_mem_closure_halfLine, fun h => by simp [halfLine] at h⟩

private lemma eq_zero_of_mem_boundary {z : Fin 1 → ℝ} (hz : z ∈ closure halfLine \ halfLine) :
    z 0 = 0 :=
  le_antisymm (not_lt.1 hz.2) (closure_halfLine_subset hz.1)

-- Strict convexity of a function of one variable carries over to `ℝ¹`.
private lemma strictConvexOn_comp_eval {s : Set ℝ} {g : ℝ → ℝ} (hg : StrictConvexOn ℝ s g) :
    StrictConvexOn ℝ {x : Fin 1 → ℝ | x 0 ∈ s} (fun x => g (x 0)) := by
  refine ⟨hg.1.is_linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear,
    fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hne : x 0 ≠ y 0 := fun h => hxy (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  simpa using hg.2 hx hy hne ha hb hab

/-! ## A Legendre function with a nonempty boundary: `x log x` on the half-line -/

private noncomputable def xlogx (x : Fin 1 → ℝ) : ℝ := x 0 * log (x 0)

private lemma grad_xlogx {x : Fin 1 → ℝ} (hx : x 0 ≠ 0) (i : Fin 1) :
    grad xlogx x i = log (x 0) + 1 := by
  have hd : HasFDerivAt xlogx
      ((log (x 0) + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) x := by
    unfold xlogx
    exact (hasDerivAt_mul_log hx).comp_hasFDerivAt (f := fun y : Fin 1 → ℝ => y 0) x
      (hasFDerivAt_apply 0 x)
  simp only [grad, pderiv, hd.fderiv]
  fin_cases i
  simp

private lemma isLegendre_xlogx : IsLegendre xlogx halfLine where
  isOpen := isOpen_halfLine
  convex := convex_halfLine
  nonempty := ⟨fun _ => 1, by simp [halfLine]⟩
  continuousOn := (continuous_mul_log.comp (continuous_apply 0)).continuousOn
  strictConvexOn :=
    (strictConvexOn_comp_eval strictConvexOn_mul_log).subset closure_halfLine_subset
      convex_halfLine.closure
  contDiffOn := by
    have hlog : ContDiffOn ℝ 1 (fun t : ℝ => t * log t) (Ioi 0) :=
      contDiffOn_id.mul (contDiffOn_log.mono fun t (ht : 0 < t) => ht.ne')
    exact hlog.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn fun _ hx => hx
  tendsto_norm_grad := by
    intro z hz
    have hz0 := eq_zero_of_mem_boundary hz
    have h0 : Tendsto (fun x : Fin 1 → ℝ => x 0) (𝓝[halfLine] z) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hz0]
        exact ((continuous_apply 0).tendsto z).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using hx
    have hlog : Tendsto (fun x : Fin 1 → ℝ => -(log (x 0) + 1)) (𝓝[halfLine] z) atTop :=
      tendsto_neg_atBot_atTop.comp
        (tendsto_atBot_add_const_right _ 1 (tendsto_log_nhdsGT_zero.comp h0))
    refine tendsto_atTop_mono' _ ?_ hlog
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hle := norm_le_pi_norm (grad xlogx x) 0
    rw [grad_xlogx (ne_of_gt hx), Real.norm_eq_abs] at hle
    exact (neg_le_abs _).trans hle

-- `x log x` is a Legendre function on the closed half-line.
example : IsLegendre xlogx halfLine := isLegendre_xlogx

-- The boundary is not empty: `0` is a boundary point, and the gradient `log x₀ + 1` is unbounded
-- as `x` tends to `0` from inside.
example : Tendsto (fun x => ‖grad xlogx x‖) (𝓝[halfLine] 0) atTop :=
  isLegendre_xlogx.tendsto_norm_grad 0 zero_mem_boundary

-- The same condition without the norm: the gradient leaves every compact set.
example : Tendsto (grad xlogx) (𝓝[halfLine] 0) (cocompact (Fin 1 → ℝ)) :=
  isLegendre_xlogx.tendsto_grad_cocompact zero_mem_boundary

-- The gradient at `x₀ = 1` is `log 1 + 1 = 1`, a point of the dual space.
example : (fun _ => (1 : ℝ)) ∈ dualSpace xlogx halfLine :=
  ⟨fun _ => 1, by simp [halfLine], funext fun i => by rw [grad_xlogx one_ne_zero]; simp⟩

-- The dual space is not empty, and the gradient is injective on the half-line.
example : (dualSpace xlogx halfLine).Nonempty := isLegendre_xlogx.dualSpace_nonempty
example : InjOn (grad xlogx) halfLine := isLegendre_xlogx.injOn_grad
example : BijOn (grad xlogx) halfLine (dualSpace xlogx halfLine) := isLegendre_xlogx.bijOn_grad

-- The Bregman divergence from `y₀ = 1` to `x₀ = 2` is `2 log 2 - 1`.
example : bregman xlogx (fderiv ℝ xlogx) (fun _ => 1) (fun _ => 2) = 2 * log 2 - 1 := by
  rw [bregman_fderiv_eq, Fin.sum_univ_one, grad_xlogx one_ne_zero]
  simp [xlogx]
  ring

-- The Bregman divergence from `y₀ = 1` to the boundary point `x₀ = 0` is positive (it is `1`).
example : 0 < bregman xlogx (fderiv ℝ xlogx) (fun _ => 1) 0 :=
  isLegendre_xlogx.bregman_pos zero_mem_closure_halfLine (by simp [halfLine])
    fun h => zero_ne_one (congrFun h 0)

-- Values outside the closure do not matter: changing `x log x` to `37` on `{x₀ < 0}` keeps a
-- Legendre function.
example : IsLegendre (fun x => if 0 ≤ x 0 then xlogx x else 37) halfLine :=
  isLegendre_xlogx.congr fun x hx => by
    have h0 : 0 ≤ x 0 := closure_halfLine_subset hx
    simp [h0]

/-! ## The boundary condition decides: `x²` on the half-line and on the whole line -/

private def sq (x : Fin 1 → ℝ) : ℝ := x 0 ^ 2

private lemma grad_sq (x : Fin 1 → ℝ) (i : Fin 1) : grad sq x i = 2 * x 0 := by
  have hd : HasFDerivAt sq
      ((((2 : ℕ) : ℝ) * x 0 ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) x := by
    unfold sq
    exact (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt (f := fun y : Fin 1 → ℝ => y 0) x
      (hasFDerivAt_apply 0 x)
  simp only [grad, pderiv, hd.fderiv]
  fin_cases i
  simp

-- On the half-line, `x²` is continuous, strictly convex and smooth, but its gradient `2 x₀` tends
-- to `0` at the boundary point `0`, so it is not a Legendre function there.
example : ¬ IsLegendre sq halfLine := by
  intro h
  have htop := h.tendsto_norm_grad 0 zero_mem_boundary
  have : (𝓝[halfLine] (0 : Fin 1 → ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_halfLine
  have hnorm : Tendsto (fun x : Fin 1 → ℝ => ‖x‖) (𝓝[halfLine] 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : Fin 1 → ℝ)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ x in 𝓝[halfLine] (0 : Fin 1 → ℝ), ‖grad sq x‖ < 1 := by
    filter_upwards [hnorm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
    have hle : ‖grad sq x‖ ≤ 2 * ‖x‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
        rw [grad_sq, norm_mul, Real.norm_two]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x 0) zero_le_two
    linarith
  obtain ⟨x, hx1, hx2⟩ := (hsmall.and (htop.eventually_ge_atTop 1)).exists
  linarith

-- On the whole line the boundary is empty, the condition holds vacuously, and `x²` is a Legendre
-- function.
example : IsLegendre sq univ where
  isOpen := isOpen_univ
  convex := convex_univ
  nonempty := univ_nonempty
  continuousOn := ((continuous_apply 0).pow 2).continuousOn
  strictConvexOn := by
    rw [closure_univ]
    unfold sq
    simpa using strictConvexOn_comp_eval (Even.strictConvexOn_pow even_two two_ne_zero)
  contDiffOn := ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 2).contDiffOn
  tendsto_norm_grad := fun _ hz => (hz.2 (mem_univ _)).elim

end MathlibExt.Analysis.Convex.LegendreFunction
