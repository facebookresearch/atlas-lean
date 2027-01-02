/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Strip
public import MathlibExt.Analysis.Complex.ContinuousSubharmonic
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import Mathlib.Tactic.Linarith

/-!
# Comparison with circle averages

The planar maximum principle gives harmonic comparison. On a disk of radius
two the Poisson kernel is bounded by four for every point within distance
one of the center.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "lap" => Laplacian.laplacian

/-- A real C² function with nonnegative Laplacian on an open planar set
is continuous subharmonic there by the weak maximum principle
`exists_mem_frontier_isMaxOn_of_laplacian_nonneg`. -/
theorem subharmonic_of_laplacian {u : ℂ → ℝ} {S : Set ℂ} (ho : IsOpen S)
    (hu : ∀ z ∈ S, ContDiffAt ℝ 2 u z) (hl : ∀ z ∈ S, 0 ≤ lap u z) :
    Complex.IsContinuousSubharmonicOn u S := by
  have hc : ContinuousOn u S := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  refine ⟨ho, hc, ?_⟩
  intro c R h hr hs hh ch hle z hz
  have cont : ContinuousOn (u - h) (closure (Metric.ball c R)) := by
    rw [closure_ball c hr.ne']
    exact (hc.mono hs).sub ch
  have d (t) (ht : t ∈ Metric.ball c R) : ContDiffAt ℝ 2 (u - h) t :=
    (hu t (hs (Metric.ball_subset_closedBall ht))).sub (hh t ht).1
  have l (t) (ht : t ∈ Metric.ball c R) : 0 ≤ lap (u - h) t := by
    have ht' := hs (Metric.ball_subset_closedBall ht)
    rw [(hu t ht').laplacian_sub (hh t ht).1, (hh t ht).2.self_of_nhds, Pi.zero_apply, sub_zero]
    exact hl t ht'
  obtain ⟨t, ht, hm⟩ :=
    MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.exists_mem_frontier_isMaxOn_of_laplacian_nonneg
      Metric.isOpen_ball Metric.isBounded_ball ⟨z, hz⟩ cont d l
  rw [frontier_ball c hr.ne'] at ht
  exact sub_nonpos.mp ((show (u - h) z ≤ (u - h) t from hm (subset_closure hz)).trans
    (sub_nonpos.mpr (hle t ht)))

/-- On a circle of radius two, the Poisson kernel evaluated from within
distance one of the center is at most four. -/
theorem kernel_bound {c w ζ : ℂ} (hw : ‖w - c‖ ≤ 1) (hζ : ζ ∈ Metric.sphere c 2) :
    poissonKernel c w ζ ≤ 4 := by
  have hd : 1 ≤ ‖ζ - w‖ := by
    have ht := norm_sub_norm_le (ζ - c) (w - c)
    rw [sub_sub_sub_cancel_right, mem_sphere_iff_norm.mp hζ] at ht
    linarith
  rw [poissonKernel_eq_of_mem_sphere hζ, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w - c‖]

/-- Let `u` and `v` be continuous subharmonic on an open set containing
the closed disk of radius two. If `v ≤ -u` and `u ≤ 0` on the circle,
then `v(w) ≤ -4 u(c)` for `w` within distance one of the center `c`. -/
theorem poisson_comparison {u v : ℂ → ℝ} {S : Set ℂ}
    (hu : Complex.IsContinuousSubharmonicOn u S) (hv : Complex.IsContinuousSubharmonicOn v S)
    {c w : ℂ} (hs : Metric.closedBall c 2 ⊆ S)
    (hb : ∀ t ∈ Metric.sphere c 2, v t ≤ -u t ∧ u t ≤ 0)
    (hw : ‖w - c‖ ≤ 1) : v w ≤ -4 * u c := by
  have hr : (0 : ℝ) < 2 := by norm_num
  have hw' : w ∈ Metric.ball c 2 := mem_ball_iff_norm.mpr (by linarith)
  have hc := hu.continuousOn.mono (Metric.sphere_subset_closedBall.trans hs)
  have he := hv.le_poissonExtension_of_le_on_sphere hr hs hc.neg (fun t ht => (hb t ht).1) w hw'
  rw [Complex.poissonExtension_eq_poissonIntegral_of_mem_ball hw', Complex.poissonIntegral] at he
  have h₁ : CircleIntegrable (poissonKernel c w • -u) c 2 := by
    apply circleIntegrable_poissonKernel_smul
    · rw [abs_of_pos hr]; exact hc.neg
    · rw [abs_of_pos hr, mem_sphere_iff_norm]
      linarith
  have h₂ : CircleIntegrable ((-4 : ℝ) • u) c 2 :=
    (hc.const_smul _).circleIntegrable hr.le
  have h := Real.circleAverage_mono h₁ h₂ (by
    intro t ht
    rw [abs_of_pos hr] at ht
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_neg, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonpos_right (kernel_bound hw ht) (hb t ht).2))
  rw [Real.circleAverage_smul, smul_eq_mul] at h
  exact (he.trans h).trans (mul_le_mul_of_nonpos_left (hu.le_circleAverage hr hs) (by norm_num))

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
