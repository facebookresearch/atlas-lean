/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.BergmanPlateaux.ExitObstruction
public import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Poisson comparison for a truncated logarithm

For continuous real boundary data, the real part of the Herglotz integral extends continuously
to the closed disc. This suffices for the maximum modulus argument.
-/

open Metric Set Real

namespace MathlibExt.Analysis.BergmanPlateaux

variable {R : ℝ} {z : ℂ}

private theorem max_modulus {g : ℂ → ℂ} {v : ℂ → ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hv : ContinuousOn v (closedBall 0 R))
    (he : ∀ x ∈ ball (0 : ℂ) R, v x = ‖g x‖) (hb : ∀ x ∈ sphere (0 : ℂ) R, v x ≤ 1)
    (hz : z ∈ ball (0 : ℂ) R) : v z ≤ 1 := by
  obtain ⟨w, hw, hm⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨z, ball_subset_closedBall hz⟩ hv
  refine (hm (ball_subset_closedBall hz)).trans ?_
  rcases (mem_closedBall.mp hw).eq_or_lt with h | h
  · exact hb w (mem_sphere.mpr h)
  have hw' := mem_ball.mpr h
  have hm' : IsMaxOn (norm ∘ g) (ball 0 R) w := by
    intro x hx
    change ‖g x‖ ≤ ‖g w‖
    rw [← he x hx, ← he w hw']
    exact hm (ball_subset_closedBall hx)
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball 0 R).isPreconnected isOpen_ball hg hw' hm'
  have heq : EqOn v (fun _ => v w) (ball 0 R) := by
    intro x hx
    rw [he x hx, he w hw', hc hx]
    rfl
  have hb' : (R : ℂ) ∈ sphere (0 : ℂ) R := by
    simp [abs_of_pos hR]
  exact (heq.of_subset_closure hv continuousOn_const ball_subset_closedBall
    (by rw [closure_ball _ hR.ne']) (sphere_subset_closedBall hb')).symm.trans_le (hb _ hb')

private theorem poisson_majorant {g : ℂ → ℂ} {u : ℂ → ℝ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (hu : Continuous u)
    (hb : ∀ x ∈ sphere (0 : ℂ) R, ‖g x‖ ≤ exp (u x)) (hz : z ∈ ball (0 : ℂ) R) :
    ‖g z‖ ≤ exp (Complex.poissonIntegral u 0 R z) := by
  have hi := hu.continuousOn.circleIntegrable (c := 0) hR.le
  have hs : ball (0 : ℂ) R ⊆ (sphere 0 |R|)ᶜ := by
    rw [abs_of_pos hR]
    exact fun x hx h => (mem_ball.mp hx).ne (mem_sphere.mp h)
  have hd := (Complex.analyticOnNhd_herglotzIntegral hi).differentiableOn.mono hs
  have hc := Complex.continuousOn_poissonExtension hR (hu.continuousOn (s := sphere 0 R))
  have hm := max_modulus (v := fun x => ‖g x‖ * exp (-Complex.poissonExtension u 0 R x))
    (g := fun x => g x * Complex.exp (-Complex.herglotzIntegral u 0 R x))
    hR (hg.differentiableOn.mul hd.neg.cexp)
    (hg.continuous.norm.continuousOn.mul (continuous_exp.comp_continuousOn hc.neg)) (by
      intro x hx
      rw [Complex.poissonExtension_eq_poissonIntegral_of_mem_ball hx,
        Complex.poissonIntegral_eq_re_herglotzIntegral hi (hs hx), norm_mul,
        Complex.norm_exp, Complex.neg_re]) (by
      intro x hx
      rw [Complex.poissonExtension_eq_of_mem_sphere hx, exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (exp_pos _)).mpr (hb x hx)) hz
  rwa [Complex.poissonExtension_eq_poissonIntegral_of_mem_ball hz,
    exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at hm

/-- For a polynomial and positive modulus cut-off, the truncated logarithm is continuous
on the plane. -/
public theorem continuous_capped (p : Polynomial ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (capped p δ) := by
  exact (continuous_const.max p.differentiable.continuous.norm).log fun z =>
    (hδ.trans_le (le_max_left _ _)).ne'

/-- For a polynomial and positive modulus cut-off, the truncated logarithm at any point
in the open disc centered at zero is bounded by its Poisson integral on the boundary. -/
public theorem capped_le_poisson (p : Polynomial ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hz : z ∈ ball (0 : ℂ) R) : capped p δ z ≤ Complex.poissonIntegral (capped p δ) 0 R z := by
  have hR := pos_of_mem_ball hz
  have h := continuous_capped p hδ
  have hx (x : ℂ) : exp (capped p δ x) = max δ ‖p.eval x‖ :=
    exp_log (lt_of_lt_of_le hδ (le_max_left _ _))
  apply (log_le_iff_le_exp (lt_of_lt_of_le hδ (le_max_left _ _))).mpr
  refine max_le ?_ (poisson_majorant hR p.differentiable h (fun x _ => ?_) hz)
  · have hc := poisson_majorant hR (differentiable_const (δ : ℂ)) h
      (fun x _ => by
        rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        exact le_max_left _ _) hz
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ] at hc
  · rw [hx]
    exact le_max_right _ _

end MathlibExt.Analysis.BergmanPlateaux
