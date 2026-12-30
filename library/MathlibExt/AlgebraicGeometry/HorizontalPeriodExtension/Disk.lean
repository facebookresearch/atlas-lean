/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Curvature
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Laplacian
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# An interior disk estimate for the horizontal energy

The square of the disk factor forces any positive maximum into the interior.
We use the logarithmic Laplacian only near that point.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "lap" => Laplacian.laplacian

/-- Suppose `R, K > 0` and `f` is real C² at every point of the closed disk of radius `R`. If
the Laplacian of `log f` is at least `4f/K` at every interior point with `f > 0`, then the
center value is at most `2K/R²`. -/
theorem disk_bound {f : ℂ → ℝ} {c : ℂ} {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hf : ∀ t ∈ Metric.closedBall c R, ContDiffAt ℝ 2 f t)
    (hl : ∀ t ∈ Metric.ball c R, 0 < f t →
      4 * f t / K ≤ lap (fun v => Real.log (f v)) t) :
    f c ≤ 2 * K / R ^ 2 := by
  by_cases h : 0 < f c
  · let d := fun t : ℂ => R ^ 2 - ‖t - c‖ ^ 2
    have dd (t) : ContDiffAt ℝ 2 d t :=
      contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℂ)
    let F := fun t => d t ^ 2 * f t
    have hc := Metric.mem_closedBall_self (x := c) hR.le
    have cf : ContinuousOn F (Metric.closedBall c R) :=
      fun t ht => (((dd t).continuousAt.pow 2).mul (hf t ht).continuousAt).continuousWithinAt
    obtain ⟨t, ht, hm⟩ := (isCompact_closedBall c R).exists_isMaxOn ⟨c, hc⟩ cf
    have hd : 0 ≤ d t := by
      rw [Metric.mem_closedBall, dist_eq_norm] at ht
      exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    have eq : F c = (R ^ 2) ^ 2 * f c := by simp [F, d]
    have hp : 0 < d t ^ 2 * f t := lt_of_lt_of_le (by rw [eq]; positivity) (hm hc)
    have hd' : 0 < d t := hd.lt_of_ne fun he => by rw [← he] at hp; simp at hp
    have hp' := pos_of_mul_pos_right hp (sq_nonneg _)
    have ht' : t ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hR.le (sub_pos.mp hd')
    let g := fun v => Real.log (d v)
    let u := fun v => Real.log (f v)
    have dg : ContDiffAt ℝ 2 g t := (dd t).log hd'.ne'
    have du : ContDiffAt ℝ 2 u t := (hf t ht).log hp'.ne'
    have mx : IsLocalMax ((2 : ℝ) • g + u) t := by
      have le := hm.isLocalMax (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ht')
        Metric.ball_subset_closedBall)
      have logF (v) (hdv : 0 < d v) (hfv : 0 < f v) :
          ((2 : ℝ) • g + u) v = Real.log (F v) := by
        unfold F g u
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.log_mul (by positivity) hfv.ne',
          Real.log_pow, Nat.cast_ofNat]
      filter_upwards [le, (dd t).continuousAt.eventually (lt_mem_nhds hd'),
        (hf t ht).continuousAt.eventually (lt_mem_nhds hp')] with v hv hvd hvf
      rw [logF v hvd hvf, logF t hd' hp']
      exact Real.log_le_log (mul_pos (pow_pos hvd 2) hvf) hv
    have ds : ContDiffAt ℝ 2 ((2 : ℝ) • g) t := contDiffAt_const.smul dg
    have hn := MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.laplacian_nonpos_of_isLocalMax
      (ds.add du) mx
    change lap ((2 : ℝ) • g + u) t ≤ 0 at hn
    have hdg : lap g t = -(4 * R ^ 2) / d t ^ 2 := laplacian_log_disk hd'
    rw [ds.laplacian_add du, InnerProductSpace.laplacian_smul _ dg, smul_eq_mul, hdg] at hn
    have hf' : 4 * f t / K ≤ 2 * (4 * R ^ 2) / d t ^ 2 := by
      rw [neg_div] at hn
      rw [mul_div_assoc 2]
      linarith only [hn, show 4 * f t / K ≤ lap u t from hl t ht' hp']
    field_simp at hf' ⊢
    have le : F c ≤ F t := hm hc
    rw [eq] at le
    apply le_of_mul_le_mul_left _ (pow_pos hR 2)
    change _ ≤ d t ^ 2 * f t at le
    linarith only [hf', le]
  · exact (le_of_not_gt h).trans (by positivity)
open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x y : EuclideanSpace ℂ (Fin r)}

/-- The horizontal density of a polarized variation at positive height `y`
is bounded by eight times the grading constant divided by `y²`. -/
theorem density_bound (hz : 0 < z.im) :
    (density H z).re ≤ 8 * gradingConstant H / z.im ^ 2 := by
  have hK := gradingConstant_pos H
  have pos (t) (ht : t ∈ Metric.closedBall z (z.im / 2)) : 0 < t.im := by
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    have h := (abs_le.mp ((Complex.abs_im_le_norm (t - z)).trans ht)).1
    rw [Complex.sub_im] at h
    linarith
  rw [show 8 * gradingConstant H / z.im ^ 2 = 2 * gradingConstant H / (z.im / 2) ^ 2 by ring]
  apply disk_bound (f := fun t => (density H t).re) (half_pos hz) hK
  · exact fun t ht => Complex.reCLM.contDiff.contDiffAt.comp t (density_smooth H (pos t ht))
  intro t ht hp
  have ht' := pos t (Metric.ball_subset_closedBall ht)
  have hr : ∀ᶠ v in nhds t, (density H v).im = 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds ht')]
      with v hv using (density_curvature H hv).1
  rw [laplacian_log_positive (density_smooth H ht') hr hp]
  field_simp
  linarith only [(density_curvature H ht').2.2]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
