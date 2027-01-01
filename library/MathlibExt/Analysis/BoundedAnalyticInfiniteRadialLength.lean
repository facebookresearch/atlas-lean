/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Basic
import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite radial variation of bounded analytic functions

`MathlibExt.Analysis.BoundedAnalyticInfiniteRadialLengthWanted.conjecture_refuted` proves
that every bounded holomorphic function on the open unit disc has a radius along which
the speed of its radial curve is integrable.

We divide each radius into intervals whose lengths decrease by a factor of four. Poisson
integrals of the norm of the derivative give harmonic upper bounds for the variation on
each interval. For every finite collection of initial intervals, a gradient estimate gives
a direction where the sum of these bounds is controlled by the uniform bound on the function.
Compactness of the unit circle then gives one direction that works for all partial sums.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-5075`, dataset id 2305075), CC BY 4.0, from ulamai/UnsolvedMath
(Research Problems in Function Theory, Problem 5.75; W. Rudin, communicated by
K. F. Barth): "Does there exist a bounded analytic function in 𝔻 such that the
image of every radius has infinite length?"
-/

@[expose] public section

namespace MathlibExt.Analysis.BoundedAnalyticInfiniteRadialLengthWanted

open MeasureTheory Metric

/-- The radial curve of `f` at angle `θ`: `r ↦ f(r e^{iθ})`. -/
noncomputable def radial (f : ℂ → ℂ) (θ : ℝ) : ℝ → ℂ :=
  fun r => f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- The speed `r ↦ ‖d/dr f(r e^{iθ})‖` of the radial curve at angle `θ` is not integrable on
`(0, 1)`. The derivative is total (`deriv` is `0` where the radial curve is not differentiable),
so for an arbitrary `f` this is a condition on that speed function, not the length of a possibly
nonsmooth path. For `f` holomorphic on the open unit disc the radial curve is smooth on `(0, 1)`
and the integral of its speed is its length, so the condition says that the image of the radius at
angle `θ` has infinite length. -/
def HasInfiniteRadialLength (f : ℂ → ℂ) (θ : ℝ) : Prop :=
  ¬IntegrableOn (fun r => ‖deriv (radial f θ) r‖) (Set.Ioo (0 : ℝ) 1) volume

/-- Rudin–Barth problem: there is a bounded function analytic in the disc
whose every radial image has infinite length. -/
def conjecture : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    (∃ M : ℝ, ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → ‖f z‖ ≤ M) ∧
    ∀ θ : ℝ, HasInfiniteRadialLength f θ

open Complex Set Filter InnerProductSpace
open scoped Topology ComplexConjugate

private lemma gradient {g : ℂ → ℂ} {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hg : ∀ w ∈ closedBall z s, DifferentiableAt ℂ g w ∧ 0 ≤ (g w).re) :
    s * ‖deriv g z‖ ≤ 2 * (g z).re := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hz := hg z (mem_closedBall_self hs.le)
  let d := fun w => g w + conj (g z) + (ε : ℂ)
  have hd (w) (hw : w ∈ closedBall z s) : d w ≠ 0 := by
    have : 0 < (d w).re := by
      simp only [d, add_re, conj_re, ofReal_re]
      linarith [(hg w hw).2, hz.2]
    exact ne_of_apply_ne Complex.re (by simpa using this.ne')
  let G := fun w => (g w - g z) / d w
  have hG : DifferentiableOn ℂ G (closedBall z s) := by
    intro w hw
    have h := (hg w hw).1
    exact ((h.sub_const _).div ((h.add_const _).add_const _) (hd w hw)).differentiableWithinAt
  have bound (w) (hw : w ∈ sphere z s) : ‖G w‖ ≤ 1 := by
    have hw' := sphere_subset_closedBall hw
    unfold G
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hd w hw')), one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [d, normSq_apply, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
      ofReal_re, ofReal_im]
    nlinarith [mul_nonneg (hg w hw').2 hz.2, mul_nonneg hε.le hz.2,
      mul_nonneg hε.le (hg w hw').2]
  have h := norm_deriv_le_of_forall_mem_sphere_norm_le hs
    (hG.mono closure_ball_subset_closedBall).diffContOnCl bound
  have hd' := hd z (mem_closedBall_self hs.le)
  have he : deriv G z = deriv g z / d z := by
    have hgz := hz.1.hasDerivAt
    have hh := (hgz.sub_const (g z)).div
      ((hgz.add_const (conj (g z))).add_const (ε : ℂ)) hd'
    change deriv ((fun w => g w - g z) / fun w => g w + conj (g z) + (ε : ℂ)) z = _
    rw [hh.deriv, sub_self, zero_mul, sub_zero]
    change deriv g z * d z / d z ^ 2 = _
    field_simp
  have hdz : ‖d z‖ = 2 * (g z).re + ε := by
    simp only [d, add_conj, ← ofReal_add, norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by linarith [hz.2])
  rw [he, norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hd') hs, one_mul, hdz, mul_comm] at h
  exact h

private lemma poisson_mono {R : ℝ} {u v : ℂ → ℝ} (hu : ContinuousOn u (sphere 0 R))
    (hv : ContinuousOn v (sphere 0 R)) (h : ∀ x ∈ sphere 0 R, u x ≤ v x)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    poissonIntegral u 0 R z ≤ poissonIntegral v 0 R z := by
  have ha := abs_of_pos (pos_of_mem_ball hz)
  have hn : z ∉ sphere 0 |R| := by
    rw [ha]
    exact fun h' => (mem_ball.mp hz).ne (mem_sphere.mp h')
  apply Real.circleAverage_mono (circleIntegrable_poissonKernel_smul (by rwa [ha]) hn)
    (circleIntegrable_poissonKernel_smul (by rwa [ha]) hn)
  intro x hx
  rw [ha] at hx
  exact mul_le_mul_of_nonneg_left (h x hx) (poissonKernel_nonneg hx hz)

private lemma reproduce {R : ℝ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    {z : ℂ} (hz : z ∈ ball 0 R) :
    poissonIntegral (fun w => (g w).re) 0 R z = (g z).re :=
  HarmonicOnNhd.circleAverage_poissonKernel_smul (fun w hw => (hg w hw).harmonicAt_re) hz

private lemma kernel_compare {R s : ℝ} (hs : 0 < s) {x y w : ℂ}
    (hx : ‖x‖ ≤ R - 2 * s) (hy : ‖y‖ ≤ R - 2 * s)
    (hd : ‖x - y‖ ≤ 16 * s) (hw : w ∈ sphere 0 R) :
    poissonKernel 0 x w ≤ 2000 * poissonKernel 0 y w := by
  have hw' : ‖w‖ = R := by simpa using mem_sphere.mp hw
  have hx' : 2 * s ≤ ‖w - x‖ := by linarith [norm_sub_norm_le w x]
  have hy' : 2 * s ≤ ‖w - y‖ := by linarith [norm_sub_norm_le w y]
  have h1 : R - ‖x‖ ≤ 9 * (R - ‖y‖) := by
    rw [norm_sub_rev] at hd
    linarith [norm_sub_norm_le y x]
  have h2 : R + ‖x‖ ≤ 2 * (R + ‖y‖) := by linarith [norm_nonneg y]
  have h3 : ‖w - y‖ ≤ 9 * ‖w - x‖ := by
    have h := norm_add_le (w - x) (x - y)
    rw [sub_add_sub_cancel] at h
    linarith
  have hn : R ^ 2 - ‖x‖ ^ 2 ≤ 18 * (R ^ 2 - ‖y‖ ^ 2) := by
    linarith [mul_le_mul h1 h2 (by linarith [norm_nonneg x]) (by linarith)]
  have hp : 0 ≤ R ^ 2 - ‖y‖ ^ 2 := by
    nlinarith [norm_nonneg y]
  have hd' : ‖w - y‖ ^ 2 ≤ 81 * ‖w - x‖ ^ 2 := by
    nlinarith [norm_nonneg (w - y)]
  rw [poissonKernel_eq_of_mem_sphere hw, poissonKernel_eq_of_mem_sphere hw,
    sub_zero, sub_zero, ← mul_div_assoc, div_le_div_iff₀
      (pow_pos (by linarith : 0 < ‖w - x‖) _) (pow_pos (by linarith : 0 < ‖w - y‖) _)]
  linarith [mul_le_mul hn hd' (sq_nonneg _) (by positivity),
    mul_nonneg hp (sq_nonneg ‖w - x‖)]

private lemma compare {R s : ℝ} (hs : 0 < s) {x y : ℂ}
    (hx : ‖x‖ ≤ R - 2 * s) (hy : ‖y‖ ≤ R - 2 * s)
    (hd : ‖x - y‖ ≤ 16 * s) {u : ℂ → ℝ} (hu : ContinuousOn u (sphere 0 R))
    (hu' : ∀ w, 0 ≤ u w) :
    poissonIntegral u 0 R x ≤ 2000 * poissonIntegral u 0 R y := by
  have ha : |R| = R := abs_of_pos (by linarith [norm_nonneg x])
  have hc (z : ℂ) (hz : ‖z‖ ≤ R - 2 * s) :
      ContinuousOn (poissonKernel 0 z • u) (sphere 0 |R|) := by
    have hn : z ∉ sphere 0 |R| := by
      rw [ha, mem_sphere, dist_zero_right]
      linarith
    exact (continuousOn_poissonKernel hn).mul (by rwa [ha])
  unfold poissonIntegral
  rw [← smul_eq_mul, ← Real.circleAverage_smul]
  apply Real.circleAverage_mono (hc x hx).circleIntegrable'
    (continuousOn_const.smul (hc y hy)).circleIntegrable'
  intro w hw
  rw [ha] at hw
  simp only [smul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernel_compare hs hx hy hd hw) (hu' w)

private lemma majorize {R : ℝ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖g z‖ ≤ poissonIntegral (fun w => ‖g w‖) 0 R z := by
  let a := conj (g z) / (‖g z‖ : ℂ)
  have ha : ‖a‖ ≤ 1 := by
    simp only [a, norm_div, norm_conj, norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self_le_one _
  have he : (a * g z).re = ‖g z‖ := by
    by_cases h : g z = 0
    · simp [h]
    unfold a
    rw [mul_comm, ← mul_div_assoc, mul_conj, ← ofReal_div,
      ofReal_re, normSq_eq_norm_sq, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]
  have hh : AnalyticOnNhd ℂ (fun w => a * g w) (closedBall 0 R) :=
    fun w hw => analyticAt_const.mul (hg w hw)
  rw [← he, ← reproduce hh hz]
  refine poisson_mono (continuous_re.comp_continuousOn
    (hh.continuousOn.mono sphere_subset_closedBall))
    (hg.continuousOn.norm.mono sphere_subset_closedBall) ?_ hz
  intro w _
  exact (re_le_norm _).trans ((norm_mul _ _).le.trans
    (mul_le_of_le_one_left (norm_nonneg _) ha))

-- A cost at scale s is a positive harmonic majorant, extended slightly past the unit
-- circle. Its values on the unit circle pay for one interval of radial variation.
private structure Cost (f : ℂ → ℂ) (s : ℝ) (C : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ C (closedBall 0 1)
  pos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ (C z).re
  grad : ∀ z ∈ closedBall (0 : ℂ) 1, s * ‖deriv C z‖ ≤ (C z).re
  inner : ∀ z : ℂ, ‖z‖ ≤ 1 - 4 * s →
    (C z).re ≤ 2000 * (s * poissonIntegral (fun w => ‖deriv f w‖) 0 (1 - 2 * s) z)
  outer : ∀ z ∈ sphere (0 : ℂ) 1, ∀ r ∈ Icc (1 - 16 * s) (1 - 4 * s),
    s * ‖deriv f ((r : ℂ) * z)‖ ≤ 2000 * (C z).re

private lemma scale_norm {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖(r : ℂ) * z‖ = r * ‖z‖ := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

private lemma makeCost {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 16) : ∃ C, Cost f s C := by
  let R := 1 - 2 * s
  let q := 1 - 6 * s
  have hR : 0 < R := by unfold R; linarith
  have hq : 0 < q := by unfold q; linarith
  let u := fun w => ‖deriv f w‖
  have ha : AnalyticOnNhd ℂ (deriv f) (closedBall 0 R) :=
    ((hf.deriv isOpen_ball).analyticOnNhd isOpen_ball).mono
      (closedBall_subset_ball (by unfold R; linarith))
  have hu : ContinuousOn u (sphere 0 R) :=
    ha.continuousOn.norm.mono sphere_subset_closedBall
  have hp (w) : 0 ≤ u w := norm_nonneg _
  let D := herglotzIntegral u 0 R
  let C := fun z : ℂ => (s : ℂ) * D ((q : ℂ) * z)
  have hmem (z : ℂ) (hz : ‖z‖ ≤ 1 + 2 * s) : (q : ℂ) * z ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, scale_norm hq.le]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz hq.le)
    unfold q R
    nlinarith
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1 + 2 * s) : (q : ℂ) * z ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR]
    exact fun h => (mem_ball.mp (hmem z hz)).ne (mem_sphere.mp h)
  have hc (z : ℂ) (hz : ‖z‖ ≤ 1 + 2 * s) : AnalyticAt ℂ C z := by
    have hD : AnalyticAt ℂ D ((q : ℂ) * z) :=
      analyticOnNhd_herglotzIntegral (hu.circleIntegrable hR.le) _ (hn z hz)
    exact analyticAt_const.mul (hD.comp (f := fun w => (q : ℂ) * w)
      (analyticAt_const.mul analyticAt_id))
  have he (z : ℂ) (hz : ‖z‖ ≤ 1 + 2 * s) :
      (C z).re = s * poissonIntegral u 0 R ((q : ℂ) * z) := by
    rw [poissonIntegral_eq_re_herglotzIntegral (hu.circleIntegrable hR.le) (hn z hz)]
    simp [C, D, mul_re]
  have hpos (z : ℂ) (hz : ‖z‖ ≤ 1 + 2 * s) : 0 ≤ (C z).re := by
    rw [he z hz]
    exact mul_nonneg hs.le ((norm_nonneg _).trans (majorize ha (hmem z hz)))
  have aux {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖z‖ ≤ 1 := by
    simpa using mem_closedBall.mp hz
  refine ⟨C, fun z hz => hc z (by linarith [aux hz]),
    fun z hz => hpos z (by linarith [aux hz]), ?_, ?_, ?_⟩
  · intro z hz
    have hg : 2 * s * ‖deriv C z‖ ≤ 2 * (C z).re := by
      apply gradient (by linarith)
      intro w hw
      have hw' : ‖w‖ ≤ 1 + 2 * s := by
        linarith [norm_sub_norm_le w z, mem_closedBall_iff_norm.mp hw, aux hz]
      exact ⟨(hc w hw').differentiableAt, hpos w hw'⟩
    linarith
  · intro z hz
    rw [he z (by linarith)]
    have hx : ‖(q : ℂ) * z‖ ≤ R - 2 * s := by
      rw [scale_norm hq.le]
      exact (mul_le_of_le_one_right hq.le (by linarith : ‖z‖ ≤ 1)).trans
        (by unfold q R; linarith)
    have hd : ‖(q : ℂ) * z - z‖ ≤ 16 * s := by
      rw [norm_sub_rev, ← one_sub_mul, ← ofReal_one, ← ofReal_sub,
        scale_norm (by unfold q; linarith)]
      unfold q
      nlinarith [norm_nonneg z]
    have h := compare hs hx (by unfold R; linarith) hd hu hp
    linarith [mul_le_mul_of_nonneg_left h hs.le]
  · intro z hz r hr
    have hz' : ‖z‖ = 1 := by simpa using mem_sphere.mp hz
    have hr' : 0 ≤ r := by linarith [hr.1]
    rw [he z (by linarith)]
    have hx : ‖(r : ℂ) * z‖ ≤ R - 2 * s := by
      rw [scale_norm hr', hz', mul_one]
      unfold R
      linarith [hr.2]
    have hy : ‖(q : ℂ) * z‖ ≤ R - 2 * s := by
      rw [scale_norm hq.le, hz', mul_one]
      unfold q R
      linarith
    have hd : ‖(r : ℂ) * z - (q : ℂ) * z‖ ≤ 16 * s := by
      rw [← sub_mul, ← ofReal_sub, norm_mul, hz', mul_one, norm_real, Real.norm_eq_abs]
      unfold q
      exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h := (majorize ha (z := (r : ℂ) * z)
      (by rw [mem_ball, dist_zero_right]; linarith)).trans (compare hs hx hy hd hu hp)
    linarith [mul_le_mul_of_nonneg_left h hs.le]

-- The auxiliary function B bounds the derivatives of accumulated costs. Halving B
-- at the next scale leaves room to add the new cost without increasing the bound F.
private structure Budget (F : ℂ → ℂ) (s : ℝ) (A B : ℂ → ℂ) : Prop where
  a : AnalyticOnNhd ℂ A (closedBall 0 1)
  b : AnalyticOnNhd ℂ B (closedBall 0 1)
  grad : ∀ z ∈ closedBall (0 : ℂ) 1,
    s * (‖deriv A z‖ + ‖deriv B z‖) ≤ (B z).re
  point : ∃ z : ℂ, ‖z‖ ≤ 1 - 4 * s ∧ (A z).re + (B z).re < (F z).re

private lemma lift_bound {s : ℝ} (hs : 0 < s) {f J : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hj : AnalyticOnNhd ℂ J (closedBall 0 (1 - 2 * s)))
    (hb : ∀ w ∈ sphere (0 : ℂ) (1 - 2 * s), 20000 * (s * ‖deriv f w‖) ≤ (J w).re)
    {z : ℂ} (hz : ‖z‖ ≤ 1 - 4 * s) :
    20000 * (s * poissonIntegral (fun w => ‖deriv f w‖) 0 (1 - 2 * s) z) ≤ (J z).re := by
  have hz' : z ∈ ball (0 : ℂ) (1 - 2 * s) := by rw [mem_ball, dist_zero_right]; linarith
  have hc : ContinuousOn (fun w => ‖deriv f w‖) (sphere (0 : ℂ) (1 - 2 * s)) :=
    (hf.deriv isOpen_ball).continuousOn.norm.mono
      (sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)))
  have h := poisson_mono (continuousOn_const.mul (continuousOn_const.mul hc))
    (continuous_re.comp_continuousOn (hj.continuousOn.mono sphere_subset_closedBall)) hb hz'
  have h := h.trans_eq (reproduce hj hz')
  refine le_trans (le_of_eq ?_) h
  unfold poissonIntegral
  rw [← smul_eq_mul s, ← Real.circleAverage_smul, ← smul_eq_mul,
    ← Real.circleAverage_smul]
  apply Real.circleAverage_congr_sphere
  intro w _
  change 20000 * (s * (poissonKernel 0 z w * ‖deriv f w‖)) =
    poissonKernel 0 z w * (20000 * (s * ‖deriv f w‖))
  ring

private lemma step_point {s : ℝ} (hs : 0 < s) {f F A B C : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hd : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv F w‖ = 20000 * ‖deriv f w‖)
    (h : Budget F s A B) (hc : Cost f s C) :
    ∃ z : ℂ, ‖z‖ ≤ 1 - s ∧
      (A z).re + (B z).re / 2 + 2 * (C z).re < (F z).re := by
  by_contra! hn
  let G := fun w => A w + B w / 2 + (C w + C w)
  let H := fun w => G w - F w
  let J := fun w => H w + H w + B w + (C w + C w)
  have hG : AnalyticOnNhd ℂ G (closedBall 0 1) := fun w hw =>
    ((h.a w hw).add ((h.b w hw).div_const)).add ((hc.analytic w hw).add (hc.analytic w hw))
  have hH : AnalyticOnNhd ℂ H (ball 0 1) :=
    fun w hw => (hG w (ball_subset_closedBall hw)).sub (hF w hw)
  have sub : closedBall (0 : ℂ) (1 - 2 * s) ⊆ ball 0 1 :=
    closedBall_subset_ball (by linarith)
  have hJ : AnalyticOnNhd ℂ J (closedBall 0 (1 - 2 * s)) := by
    intro w hw
    have hw' := ball_subset_closedBall (sub hw)
    have a := hH w (sub hw)
    have b := hc.analytic w hw'
    exact ((a.add a).add (h.b w hw')).add (b.add b)
  obtain ⟨z, hz, hlt⟩ := h.point
  suffices hb : ∀ w ∈ sphere (0 : ℂ) (1 - 2 * s), 20000 * (s * ‖deriv f w‖) ≤ (J w).re by
    have hj := lift_bound hs hf hJ hb hz
    have hp := hc.pos z (by rw [mem_closedBall, dist_zero_right]; linarith)
    simp [J, H, G, div_ofNat_re] at hj
    linarith [hc.inner z hz]
  intro w hw
  have hw1 := sub (sphere_subset_closedBall hw)
  have hw2 := ball_subset_closedBall hw1
  have hh : s * ‖deriv H w‖ ≤ 2 * (H w).re := by
    apply gradient hs
    intro v hv
    have hv' : ‖v‖ ≤ 1 - s := by
      have e : ‖w‖ = 1 - 2 * s := by simpa using mem_sphere.mp hw
      linarith [mem_closedBall_iff_norm.mp hv, norm_sub_norm_le v w]
    refine ⟨(hH v (by rw [mem_ball, dist_zero_right]; linarith)).differentiableAt, ?_⟩
    simp [H, G, div_ofNat_re]
    linarith [hn v hv']
  have hg : ‖deriv G w‖ ≤ ‖deriv A w‖ + ‖deriv B w‖ / 2 + 2 * ‖deriv C w‖ := by
    have a := (h.a w hw2).differentiableAt.hasDerivAt
    have b := (h.b w hw2).differentiableAt.hasDerivAt
    have c := (hc.analytic w hw2).differentiableAt.hasDerivAt
    have e : deriv G w = deriv A w + deriv B w / 2 + (deriv C w + deriv C w) :=
      ((a.add (b.div_const 2)).add (c.add c)).deriv
    rw [e]
    apply (norm_add_le _ _).trans
    have m := norm_add_le (deriv A w) (deriv B w / 2)
    rw [norm_div, norm_ofNat] at m
    linarith [norm_add_le (deriv C w) (deriv C w)]
  have tri : ‖deriv F w‖ ≤ ‖deriv G w‖ + ‖deriv H w‖ := by
    have e : deriv H w = deriv G w - deriv F w :=
      ((hG w hw2).differentiableAt.hasDerivAt.sub (hF w hw1).differentiableAt.hasDerivAt).deriv
    rw [e, norm_sub_rev]
    linarith [norm_sub_norm_le (deriv F w) (deriv G w)]
  rw [hd w hw1] at tri
  simp only [J, add_re]
  linarith [mul_le_mul_of_nonneg_left (tri.trans (add_le_add_left hg _)) hs.le,
    h.grad w hw2, hc.grad w hw2, mul_nonneg hs.le (norm_nonneg (deriv B w))]

private lemma advance {s : ℝ} (hs : 0 < s) {f F A B C : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hd : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv F w‖ = 20000 * ‖deriv f w‖)
    (h : Budget F s A B) (hc : Cost f s C) :
    Budget F (s / 4) (fun w => A w + C w) (fun w => B w / 2 + C w) := by
  refine ⟨fun w hw => (h.a w hw).add (hc.analytic w hw),
    fun w hw => ((h.b w hw).div_const).add (hc.analytic w hw), ?_, ?_⟩
  · intro w hw
    have a := (h.a w hw).differentiableAt.hasDerivAt
    have b := (h.b w hw).differentiableAt.hasDerivAt
    have c := (hc.analytic w hw).differentiableAt.hasDerivAt
    have e : deriv (fun w => A w + C w) w = deriv A w + deriv C w := (a.add c).deriv
    have e' : deriv (fun w => B w / 2 + C w) w = deriv B w / 2 + deriv C w :=
      ((b.div_const 2).add c).deriv
    rw [e, e']
    simp only [add_re, div_ofNat_re]
    have m := norm_add_le (deriv B w / 2) (deriv C w)
    rw [norm_div, norm_ofNat] at m
    linarith [mul_le_mul_of_nonneg_left m hs.le,
      mul_le_mul_of_nonneg_left (norm_add_le (deriv A w) (deriv C w)) hs.le,
      h.grad w hw, hc.grad w hw, mul_nonneg hs.le (norm_nonneg (deriv A w)),
      mul_nonneg hs.le (norm_nonneg (deriv B w)), hc.pos w hw]
  · obtain ⟨z, hz, he⟩ := step_point hs hf hF hd h hc
    refine ⟨z, by linarith, ?_⟩
    simp only [add_re, div_ofNat_re]
    linarith

private noncomputable def width (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n / 16

private lemma width_pos (n : ℕ) : 0 < width n := by
  unfold width
  positivity

private lemma width_le (n : ℕ) : width n ≤ 1 / 16 := by
  unfold width
  gcongr
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma width_succ (n : ℕ) : width (n + 1) = width n / 4 := by
  unfold width
  rw [pow_succ]
  ring

private lemma partial_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {C : ℕ → ℂ → ℂ} (hc : ∀ n, Cost f (width n) (C n))
    {M : ℝ} (hm : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (n : ℕ) :
    ∃ z ∈ sphere (0 : ℂ) 1, ∑ i ∈ Finset.range n, (C i z).re ≤ 40000 * M + 1 := by
  let F := fun z => 20000 * (f z - f 0) + 1
  have hF : AnalyticOnNhd ℂ F (ball 0 1) := by
    intro z hz
    exact (analyticAt_const.mul (((hf.analyticOnNhd isOpen_ball) z hz).sub
      analyticAt_const)).add analyticAt_const
  have hD (z) (hz : z ∈ ball (0 : ℂ) 1) : ‖deriv F z‖ = 20000 * ‖deriv f z‖ := by
    have d := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have e : deriv F z = 20000 * deriv f z :=
      (((d.sub_const (f 0)).const_mul 20000).add_const 1).deriv
    rw [e, norm_mul, norm_ofNat]
  have aux (k : ℕ) : ∃ A B, Budget F (width k) A B ∧
      ∀ z, (A z).re = ∑ i ∈ Finset.range k, (C i z).re := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0, fun _ => 0, ⟨fun _ _ => analyticAt_const,
        fun _ _ => analyticAt_const, ?_, 0, ?_, ?_⟩, ?_⟩
      · simp
      · norm_num [width]
      · simp [F]
      · simp
    | succ k ih =>
      obtain ⟨A, B, h, e⟩ := ih
      rw [width_succ]
      refine ⟨_, _, advance (width_pos k) hf hF hD h (hc k), ?_⟩
      intro z
      rw [Finset.sum_range_succ, add_re, e]
  obtain ⟨A, B, h, e⟩ := aux n
  obtain ⟨z, hz, hlt⟩ := h.point
  have hz' : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]
    linarith [width_pos n]
  have hb : 0 ≤ (B z).re :=
    (mul_nonneg (width_pos n).le (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (h.grad z (ball_subset_closedBall hz'))
  have hfz : (F z).re ≤ 40000 * M + 1 := by
    have h0 := hm 0 (mem_ball_self one_pos)
    have h1 := (re_le_norm (f z)).trans (hm z hz')
    have h2 := (neg_le_abs (f 0).re).trans ((abs_re_le_norm _).trans h0)
    norm_num [F, mul_re]
    linarith
  by_contra! hn
  have he := poisson_mono (continuousOn_const (c := 40000 * M + 1))
    (continuous_re.comp_continuousOn (h.a.continuousOn.mono sphere_subset_closedBall))
    (fun w hw => by simpa only [Function.comp_apply, e] using (hn w hw).le) hz'
  have hle := he.trans_eq (reproduce h.a hz')
  rw [poissonIntegral_const _ hz'] at hle
  linarith

private lemma select_direction {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {C : ℕ → ℂ → ℂ} (hc : ∀ n, Cost f (width n) (C n))
    {M : ℝ} (hm : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ∃ z ∈ sphere (0 : ℂ) 1, Summable fun n => (C n z).re := by
  let T (n : ℕ) := {z : ℂ | z ∈ sphere (0 : ℂ) 1 ∧
    ∑ i ∈ Finset.range n, (C i z).re ≤ 40000 * M + 1}
  have hcl (n : ℕ) : IsClosed (T n) := by
    apply isClosed_sphere.isClosed_le _ continuousOn_const
    exact continuousOn_finsetSum _ fun i _ => continuous_re.comp_continuousOn
      ((hc i).analytic.continuousOn.mono sphere_subset_closedBall)
  have hsub (n : ℕ) : T (n + 1) ⊆ T n := by
    rintro z ⟨hz, he⟩
    rw [Finset.sum_range_succ] at he
    exact ⟨hz, (le_add_of_nonneg_right ((hc n).pos z (sphere_subset_closedBall hz))).trans he⟩
  have hcp : IsCompact (T 0) :=
    (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset (hcl 0) (fun _ hz => hz.1)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hsub
    (fun n => partial_bound hf hc hm n) hcp hcl
  have he := mem_iInter.mp hz
  have hw := (he 0).1
  exact ⟨z, hw, summable_of_sum_range_le (fun n => (hc n).pos z (sphere_subset_closedBall hw))
    (fun n => (he n).2)⟩

private noncomputable def segmentAt (n : ℕ) : Set ℝ :=
  Icc (1 - 16 * width n) (1 - 4 * width n)

private lemma cover : Ioo (0 : ℝ) 1 ⊆ ⋃ n, segmentAt n := by
  intro r hr
  have ht : Tendsto width atTop (𝓝 0) := by
    unfold width
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 : ℝ) / 4 < 1)).div_const 16
  have hex : ∃ n, r ≤ 1 - 4 * width n := by
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds
      (show 0 < (1 - r) / 4 by linarith [hr.2]))).exists
    exact ⟨n, by linarith⟩
  have hl : ∀ n : ℕ, r ≤ 1 - 4 * width n → ∃ k, r ∈ segmentAt k := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact ⟨0, by norm_num [width]; exact hr.1.le, hn⟩
    | succ n ih =>
      intro hn
      by_cases h : r ≤ 1 - 4 * width n
      · exact ih h
      · exact ⟨n + 1, by rw [width_succ]; linarith, hn⟩
  obtain ⟨n, hn⟩ := hex
  exact mem_iUnion.mpr (hl n hn)

private lemma finite_speed {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {C : ℕ → ℂ → ℂ} (hc : ∀ n, Cost f (width n) (C n))
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hs : Summable fun n => (C n z).re) :
    IntegrableOn (fun r => ‖deriv (radial f z.arg) r‖) (Ioo (0 : ℝ) 1) volume := by
  have hn : ‖z‖ = 1 := by simpa using mem_sphere.mp hz
  let g := fun r : ℝ => deriv f ((r : ℂ) * z)
  have hmem (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, scale_norm h0, hn, mul_one]
    exact h1
  have hi (n : ℕ) : IntegrableOn g (segmentAt n) volume := by
    apply ContinuousOn.integrableOn_Icc
    refine (hf.deriv isOpen_ball).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
    intro r hr
    exact hmem r (by linarith [hr.1, width_le n]) (by linarith [hr.2, width_pos n])
  have bound (n : ℕ) :
      (∫ r in segmentAt n, ‖g r‖) ≤ 24000 * (C n z).re := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun r => ‖g r‖) (s := segmentAt n) (C := 2000 * (C n z).re / width n)
      measure_Icc_lt_top (fun r hr => by
        rw [Real.norm_of_nonneg (norm_nonneg _), le_div_iff₀ (width_pos n), mul_comm]
        exact (hc n).outer z hz r hr)
    refine (le_trans (le_abs_self _) h).trans ?_
    rw [segmentAt, Real.volume_real_Icc, max_eq_left (by linarith [width_pos n])]
    have hn' := (width_pos n).ne'
    apply le_of_eq
    field_simp
    ring
  have hsum : Summable fun n => ∫ r in segmentAt n, ‖g r‖ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) bound
      (hs.mul_left 24000)
  have hg := (integrableOn_iUnion_of_summable_integral_norm hi hsum).mono_set cover
  apply hg.norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have he : exp ((z.arg : ℂ) * I) = z := by
    simpa [hn] using norm_mul_exp_arg_mul_I z
  have h := (hf.differentiableAt (isOpen_ball.mem_nhds (hmem r hr.1.le hr.2))).hasDerivAt
  have d : HasDerivAt (fun w : ℂ => f (w * z)) (g r * (1 * z)) (r : ℂ) :=
    h.comp (r : ℂ) ((hasDerivAt_id' _).mul_const z)
  unfold radial
  rw [he, d.comp_ofReal.deriv, one_mul, norm_mul, hn, mul_one]

/--
Resolved false: Resolved false. Bourgain (On the radial variation of bounded analytic functions
on the disc, Duke Math. J. 69 (1993) 671-682, Theorem 1) proves that for every bounded analytic
function on the disc the set of directions with finite radial variation is nonempty (of
Hausdorff dimension 1), so no bounded analytic function has radial images of infinite length in
every direction. Source: J. Bourgain, On the radial variation of bounded analytic functions on
the disc, Duke Math. J. 69 (1993) 671-682, https://doi.org/10.1215/S0012-7094-93-06928-1. Moved
from `OpenConjectures/Analysis/BoundedAnalyticInfiniteRadialLength`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  rintro ⟨f, hf, ⟨M, hm⟩, hinf⟩
  choose C hc using fun n => makeCost hf (width_pos n) (width_le n)
  obtain ⟨z, hz, hs⟩ := select_direction hf hc hm
  exact hinf z.arg (finite_speed hf hc hz hs)

end MathlibExt.Analysis.BoundedAnalyticInfiniteRadialLengthWanted
