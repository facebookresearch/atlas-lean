/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Logarithmic derivatives on zero-free disks

A primitive of the logarithmic derivative supplies the branch of the logarithm. Apply
Borel–Carathéodory to its increment at the center, then Cauchy's estimate on a smaller disk.
-/

open Complex Metric

namespace MetaMathlibExt

/-- Let `f` be analytic without zeros on a disk of radius `R > 0` about `c`. If its norm
is at most `exp M` times its norm at the center, with `M > 0`, then on the closed disk of
radius `R/4` the logarithmic derivative has norm at most `8M/R`. -/
public theorem norm_logDeriv_le_of_ne_zero_on_ball {f : ℂ → ℂ} {c z : ℂ} {M R : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hn : ∀ w ∈ ball c R, f w ≠ 0) (hb : ∀ w ∈ ball c R, ‖f w‖ ≤ ‖f c‖ * Real.exp M)
    (hz : z ∈ closedBall c (R / 4)) : ‖logDeriv f z‖ ≤ 8 * M / R := by
  have hl : DifferentiableOn ℂ (logDeriv f) (ball c R) := by
    intro w hw
    exact ((hf w hw).deriv.div (hf w hw) (hn w hw)).differentiableAt.differentiableWithinAt
  obtain ⟨g, hg⟩ := hl.isExactOn_ball
  let L (w : ℂ) := g w - g c
  have hL (w : ℂ) (hw : w ∈ ball c R) : HasDerivAt L (logDeriv f w) w :=
    (hg w hw).sub_const _
  have he : Set.EqOn (logDeriv f) (logDeriv (fun w ↦ exp (L w))) (ball c R) := by
    intro w hw
    rw [logDeriv_apply (fun w ↦ exp (L w)), (hL w hw).cexp.deriv,
      mul_div_cancel_left₀ _ (exp_ne_zero _)]
  obtain ⟨a, -, ha⟩ := (logDeriv_eqOn_iff hf.differentiableOn
    (fun w hw ↦ (hL w hw).cexp.differentiableAt.differentiableWithinAt) isOpen_ball
    (convex_ball c R).isPreconnected (fun w _ ↦ exp_ne_zero _) hn).mp he
  have hc := mem_ball_self hR (x := c)
  have ha' : f c = a := by simpa [L] using ha hc
  have hre (w : ℂ) (hw : w ∈ ball c R) : (L w).re ≤ M := by
    have h := hb w hw
    rw [ha hw, Pi.smul_apply, smul_eq_mul, norm_mul, norm_exp, ← ha'] at h
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h (norm_pos_iff.mpr (hn c hc)))
  have hhalf (w : ℂ) (hw : dist w c ≤ R / 2) : ‖L w‖ ≤ 2 * M := by
    have hmem (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) : c + v ∈ ball c R := by
      simpa [mem_ball, dist_eq_norm] using hv
    have hv : w - c ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]
      linarith
    have h := borelCaratheodory_zero (f := fun v ↦ L (c + v)) hM
      (fun v h ↦ ((hL _ (hmem _ h)).comp_const_add c v).differentiableAt.differentiableWithinAt)
      (fun v h ↦ hre _ (hmem v h)) hR hv (by simp [L])
    rw [add_sub_cancel, ← dist_eq_norm w c] at h
    exact h.trans ((div_le_iff₀ (by linarith : 0 < R - dist w c)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hw hM.le]))
  have hd : DifferentiableOn ℂ L (ball c R) := fun w hw ↦
    (hL w hw).differentiableAt.differentiableWithinAt
  rw [mem_closedBall] at hz
  have hs : closedBall z (R / 4) ⊆ ball c R := closedBall_subset_ball' (by linarith)
  have h := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 4)
    (hd.diffContOnCl_ball hs) (fun w hw ↦ hhalf w (by
      rw [mem_sphere] at hw
      exact (dist_triangle w z c).trans (by linarith)))
  rw [(hL z (hs (mem_closedBall_self (by positivity)))).deriv] at h
  exact h.trans (by apply le_of_eq; ring)

end MetaMathlibExt
