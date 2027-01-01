/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.PsiTransform
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Continuing the Chebyshev transform on disks

If a holomorphic function on a right half-plane has derivative agreeing on the overlap with a
holomorphic function on a disk, there exists a primitive on the disk agreeing with the
original function on the overlap. For `Re s > 1` apply the weighted identity to the Chebyshev
transform. If `errorTransform` is analytic on `Re s > c`, a second primitive gives
nonvanishing of the regularized zeta function there.
-/

namespace MetaMathlibExt.Robin

/-- If `f` is holomorphic on `Re s > c` and `g` is holomorphic on a disk and agrees with
the derivative of `f` throughout their intersection, there exists a holomorphic function on
the disk agreeing with `f` throughout the intersection. -/
public theorem continue_primitive {c : ℝ} {w : ℂ} {r : ℝ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {s | c < s.re}) (hg : AnalyticOnNhd ℂ g (Metric.ball w r))
    (he : Set.EqOn g (deriv f) (Metric.ball w r ∩ {s | c < s.re})) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball w r) ∧
      Set.EqOn F f (Metric.ball w r ∩ {s | c < s.re}) := by
  obtain ⟨G, hG⟩ := hg.differentiableOn.isExactOn_ball
  have hd : DifferentiableOn ℂ G (Metric.ball w r) :=
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  have ho : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨a, ha⟩ := (Metric.isOpen_ball.inter ho).exists_eq_add_of_deriv_eq
    ((convex_ball w r).inter (convex_halfSpace_re_gt c)).isPreconnected
    (hf.differentiableOn.mono Set.inter_subset_right) (hd.mono Set.inter_subset_left)
    (fun z hz => (he hz).symm.trans (hG z hz.1).deriv.symm)
  exact ⟨fun z => G z + a, fun z hz =>
    (hd.analyticOnNhd Metric.isOpen_ball z hz).add analyticAt_const, ha.symm⟩

private theorem continue_cutPsi {w : ℂ} {r : ℝ}
    (h : AnalyticOnNhd ℂ errorTransform (Metric.ball w r)) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (Metric.ball w r) ∧
      Set.EqOn Q (tailMellin cutPsi) (Metric.ball w r ∩ {s | 1 < s.re}) := by
  have hq := analytic_tail measurable_cutPsi (fun _ => integrable_cutPsi)
  let f := fun s : ℂ => Complex.exp (-s) * tailMellin cutPsi s
  let g := fun s : ℂ => -Complex.exp (-s) * deriv (deriv errorTransform) s
  have hf : AnalyticOnNhd ℂ f {s | 1 < s.re} :=
    fun s hs => (analyticAt_id.neg.cexp).mul (hq s hs)
  have hg : AnalyticOnNhd ℂ g (Metric.ball w r) :=
    fun s hs => (analyticAt_id.neg.cexp.neg).mul (h s hs).deriv.deriv
  obtain ⟨F, hF, he⟩ := continue_primitive hf hg (by
    intro s hs
    have hd := ((hasDerivAt_id' s).neg.cexp).mul (hq s hs.2).differentiableAt.hasDerivAt
    change g s = deriv f s
    rw [show deriv f s = _ from hd.deriv]
    unfold g
    rw [errorTransform_second hs.2, Pi.neg_apply]
    ring)
  refine ⟨fun s => Complex.exp s * F s, fun s hs => analyticAt_id.cexp.mul (hF s hs), ?_⟩
  intro s hs
  simp [he hs, f, ← mul_assoc, ← Complex.exp_add]

private theorem nonzero_on_disk {w : ℂ} {r : ℝ} (hw : 1 < w.re) (hr : 0 < r)
    (h : AnalyticOnNhd ℂ errorTransform (Metric.ball w r)) :
    ∀ s ∈ Metric.ball w r, riemannZeta₁ s ≠ 0 := by
  obtain ⟨Q, hQ, he⟩ := continue_cutPsi h
  let g := fun s => s * Q s + psiCorrection s
  have hg : AnalyticOnNhd ℂ g (Metric.ball w r) :=
    fun s hs => (analyticAt_id.mul (hQ s hs)).add (analytic_psiCorrection s)
  obtain ⟨G, hG⟩ := hg.differentiableOn.isExactOn_ball
  let F := fun s => Complex.exp (G s) * riemannZeta₁ s
  have hd (s : ℂ) (hs : s ∈ Metric.ball w r) :=
    (hG s hs).cexp.mul (differentiable_riemannZeta₁ s).hasDerivAt
  have hF : DifferentiableOn ℂ F (Metric.ball w r) :=
    fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hw' := Metric.mem_ball_self (x := w) hr
  have hz : Set.EqOn (deriv F) 0 (Metric.ball w r) := by
    refine (hF.analyticOnNhd Metric.isOpen_ball).deriv.eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) (convex_ball w r).isPreconnected hw' ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hw',
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hw)] with z hz hz'
    have hn := Nat.Primes.riemannZeta₁_ne_zero_of_one_le_re hz'.le
    have heq : g z = -logDeriv riemannZeta₁ z := by
      rw [cutPsi_formula hz', ← he ⟨hz, hz'⟩]
    rw [show deriv F z = _ from (hd z hz).deriv, heq, logDeriv_apply, Pi.zero_apply]
    field_simp
    ring
  intro s hs hzero
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w r).isPreconnected
    hF hz hw' hs
  exact mul_ne_zero (Complex.exp_ne_zero _) (Nat.Primes.riemannZeta₁_ne_zero_of_one_le_re hw.le)
    (show F w = 0 by rw [hconst]; simp [F, hzero])

/-- If `errorTransform` is analytic on `Re s > c`, the regularized zeta function
does not vanish anywhere in that half-plane. -/
public theorem nonzero_of_analytic {c : ℝ}
    (h : AnalyticOnNhd ℂ errorTransform {s | c < s.re}) {s : ℂ} (hs : c < s.re) :
    riemannZeta₁ s ≠ 0 := by
  let d := |s.re| + 2
  let w := s + (d : ℂ)
  have hd : 0 < d := by unfold d; positivity
  have hw : w.re = s.re + d := by simp [w]
  have hw' : 1 < w.re := by rw [hw]; unfold d; linarith [neg_le_abs s.re]
  refine nonzero_on_disk hw' (show 0 < w.re - c by linarith) (h.mono ?_) s ?_
  · intro z hz
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
    have hb := Complex.re_le_norm (w - z)
    rw [Complex.sub_re] at hb
    change c < z.re
    linarith
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm, show w - s = (d : ℂ) by unfold w; ring,
      Complex.norm_real, Real.norm_of_nonneg hd.le]
    linarith

end MetaMathlibExt.Robin
