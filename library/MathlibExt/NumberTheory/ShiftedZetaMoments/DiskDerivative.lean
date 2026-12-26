/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.DiskFactors
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Complex.LogOnBall

/-!
# Logarithmic derivative estimates on concentric disks

For a nonvanishing holomorphic function on an open disk, a uniform bound on its growth
relative to its center value gives a bound for its logarithmic derivative on smaller
concentric disks. For a function nonzero at the center with a known boundary bound,
we also estimate the relative growth of an analytic quotient after removing linear
factors from a smaller disk. The quotient must be analytic near the larger closed disk.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Metric Set Complex
open scoped Topology

variable {c s : ℂ} {r R M d : ℝ} {f g : ℂ → ℂ}

/-- If `g` is holomorphic and nonzero on the open disk of radius `r > 0` about `c`, and
`‖g z‖ ≤ exp M * ‖g c‖` there with `M > 0`, then at distance at most `r - 2 * d` from `c`
with `d > 0`, its logarithmic derivative has norm at most `2 * M * r / d / d`. We apply
`Complex.borelCaratheodory_zero` to a normalized holomorphic logarithm and then
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`. -/
theorem norm_logDeriv_le_of_growth (hr : 0 < r) (hM : 0 < M) (hd : 0 < d)
    (hg : DifferentiableOn ℂ g (ball c r)) (hne : ∀ z ∈ ball c r, g z ≠ 0)
    (hb : ∀ z ∈ ball c r, ‖g z‖ ≤ Real.exp M * ‖g c‖)
    (hs : s ∈ closedBall c (r - 2 * d)) :
    ‖logDeriv g s‖ ≤ 2 * M * r / d / d := by
  have hc := mem_ball_self (x := c) hr
  obtain ⟨L, hL, _, hexp⟩ :=
    MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball c r g hg hne _
      (exp_log (hne _ hc)) hc
  let H := fun z => L z - L c
  have hH : DifferentiableOn ℂ H (ball c r) := hL.sub_const _
  have hre (z) (hz : z ∈ ball c r) : (H z).re ≤ M := by
    rw [← Real.exp_le_exp, ← norm_exp, show H z = L z - L c from rfl, Complex.exp_sub,
      hexp _ hz, hexp _ hc, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne _ hc))]
    exact hb _ hz
  have hmap : MapsTo (fun w : ℂ => c + w) (ball 0 r) (ball c r) := by
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have hcomp := hH.comp ((differentiable_const c).add differentiable_id).differentiableOn hmap
  have hb' : MapsTo (fun w => H (c + w)) (ball 0 r) {z | z.re ≤ M} :=
    fun _ hw => hre _ (hmap hw)
  have hdist {z} (hz : z ∈ closedBall s d) : ‖z - c‖ ≤ r - d := by
    rw [← dist_eq_norm]
    linarith [mem_closedBall.mp hz, mem_closedBall.mp hs, dist_triangle z s c]
  have hsub : closedBall s d ⊆ ball c r := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    linarith [hdist hz]
  have hcl : DiffContOnCl ℂ H (ball s d) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hd.ne']
    exact hH.mono hsub
  have hbound (z) (hz : z ∈ sphere s d) : ‖H z‖ ≤ 2 * M * r / d := by
    have hz' := hdist (sphere_subset_closedBall hz)
    have hzc : z - c ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
    have h := borelCaratheodory_zero hM hcomp hb' hr hzc (by simp [H])
    simp at h
    refine h.trans ?_
    gcongr <;> linarith
  have hder := norm_deriv_le_of_forall_mem_sphere_norm_le hd hcl hbound
  have hs' := hsub (mem_closedBall_self hd.le)
  have he : g =ᶠ[𝓝 s] fun z => Complex.exp (L z) :=
    (isOpen_ball.eventually_mem hs').mono fun z hz => (hexp z hz).symm
  have hl := hL.hasDerivAt (isOpen_ball.mem_nhds hs')
  rw [logDeriv_apply, he.deriv_eq, hl.cexp.deriv, hexp _ hs',
    mul_div_cancel_left₀ _ (hne _ hs'), ← (hl.sub_const (L c)).deriv]
  exact hder

/-- Suppose `f` is the product of an analytic quotient `g` and linear powers centered in the
closed disk of radius `0 < r < R`. If `g` is analytic near the larger closed disk, `f c ≠ 0`,
and `‖f‖ ≤ M` on its boundary, each removed factor costs at most `r / (R - r)` in the growth
bound for `g` on the larger closed disk relative to its center value. -/
theorem norm_quotient_le_of_factors {Z : Finset ℂ} {n : ℂ → ℕ}
    (hr : 0 < r) (hrR : r < R) (hc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (hZ : ∀ a ∈ Z, a ∈ closedBall c r)
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (he : ∀ z, f z = (∏ a ∈ Z, (z - a) ^ n a) * g z)
    (hs : s ∈ closedBall c R) :
    ‖g s‖ ≤ M / ‖f c‖ * (r / (R - r)) ^ (∑ a ∈ Z, n a) * ‖g c‖ := by
  have hR := hr.trans hrR
  have hcl : DiffContOnCl ℂ g (ball c R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hR.ne']
    exact hg.differentiableOn
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl
  · rw [frontier_ball _ hR.ne']
    intro z hz
    let q := r / (R - r)
    have hq : 0 < q := div_pos hr (sub_pos.mpr hrR)
    have h (a) (ha : a ∈ Z) : ‖c - a‖ ≤ q * ‖z - a‖ := by
      have ha' : dist c a ≤ r := by rw [dist_comm]; exact mem_closedBall.mp (hZ a ha)
      rw [← dist_eq_norm, ← dist_eq_norm]
      refine ha'.trans ?_
      calc r = q * (R - r) := (div_mul_cancel₀ _ (sub_pos.mpr hrR).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [mem_sphere.mp hz, dist_triangle_right z c a]) hq.le
    have hp : ‖∏ a ∈ Z, (c - a) ^ n a‖ ≤
        q ^ (∑ a ∈ Z, n a) * ‖∏ a ∈ Z, (z - a) ^ n a‖ := by
      rw [norm_prod, norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a ha => ?_
      rw [norm_pow, norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h a ha) _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hc)]
    calc
      _ = ‖g z‖ * (‖∏ a ∈ Z, (c - a) ^ n a‖ * ‖g c‖) := by rw [he c, norm_mul]
      _ ≤ ‖g z‖ * ((q ^ (∑ a ∈ Z, n a) * ‖∏ a ∈ Z, (z - a) ^ n a‖) * ‖g c‖) := by
        gcongr
      _ = ‖f z‖ * q ^ (∑ a ∈ Z, n a) * ‖g c‖ := by rw [he z, norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hb z hz) (pow_nonneg hq.le _)) (norm_nonneg _)
  · rwa [closure_ball _ hR.ne']

end MathlibExt.NumberTheory.ShiftedZetaMoments
