/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.SpecialFunctions.ArsinhBounds

/-!
# Descent from the Coulomb kernel to the planar logarithmic kernel

The axial primitive at radius $r$ is a constant multiple of $\operatorname{arsinh}(z/r)$.
Subtracting the primitive at radius one cancels its logarithmic growth.
-/

open Filter Real Topology

namespace MathlibExt.Analysis.PotentialTheory

/-- **Coulomb descent with reference radius one.** For a planar radius $r>0$ and axial
coordinate $z\in\mathbb R$, put $K(r,z)=-1/(4\pi\sqrt{r^2+z^2})$. As the real cutoff
$N$ tends to $+\infty$, the integral of $K(r,z)$ over $[-N,N]$ tends to $-\infty$, but

$$\lim_{N\to+\infty}\int_{-N}^N (K(r,z)-K(1,z))\,dz=\frac{\log r}{2\pi}.$$

In particular, the limit is zero at $r=1$.

Source: [V. Ivrii, *Partial Differential Equations* (Problems to Chapter 7, Problem 7,
(4)–(5) and hint, p. 265)][ivrii2021pde] (not read; unverified). Both limits are derived here. -/
public lemma tendsto_coulomb_integral_sub_reference {r : ℝ} (hr : 0 < r) :
    let K (a z : ℝ) := -1 / (4 * π * √(a ^ 2 + z ^ 2))
    Tendsto (fun N : ℝ ↦ ∫ z in -N..N, K r z) atTop atBot ∧
      Tendsto (fun N : ℝ ↦ ∫ z in -N..N, K r z - K 1 z) atTop (𝓝 (log r / (2 * π))) := by
  intro K
  have hcont (a : ℝ) (ha : 0 < a) : Continuous (K a) := by
    unfold K
    exact continuous_const.div (by fun_prop) fun z ↦ by positivity
  have heval (a : ℝ) (ha : 0 < a) (N : ℝ) :
      (∫ z in -N..N, K a z) = -arsinh (N / a) / (2 * π) := by
    have hd (z : ℝ) : HasDerivAt (fun x ↦ -arsinh (x / a) / (4 * π)) (K a z) z := by
      have h := ((hasDerivAt_id' z).div_const a).arsinh.neg.div_const (4 * π)
      rw [show 1 + (z / a) ^ 2 = (a ^ 2 + z ^ 2) / a ^ 2 by field_simp,
        sqrt_div (by positivity), sqrt_sq ha.le, smul_eq_mul] at h
      convert h using 1
      unfold K
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hd z)
      ((hcont a ha).intervalIntegrable ..)]
    simp only [neg_div, arsinh_neg]
    ring
  have hscale : Tendsto (fun N : ℝ ↦ N / r) atTop atTop := tendsto_id.atTop_div_const hr
  constructor
  · simp_rw [heval r hr]
    have hasinh : Tendsto arsinh atTop atTop := sinhOrderIso.symm.tendsto_atTop
    exact (tendsto_neg_atTop_atBot.comp (hasinh.comp hscale)).atBot_div_const (by positivity)
  -- The same constant term occurs in both primitives, so only the scale factor remains.
  have hlim : Tendsto (fun x : ℝ ↦ arsinh x - log x) atTop (𝓝 (log 2)) := by
    have hu : Tendsto (fun x : ℝ ↦ 2 + x⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_inv_atTop_zero.const_add (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hu.log (by norm_num)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [le_sub_iff_add_le, ← log_mul (by norm_num) hx.ne']
      exact log_two_mul_le_arsinh hx
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [sub_le_iff_le_add, ← log_mul (by positivity) hx.ne', add_mul, inv_mul_cancel₀ hx.ne']
      exact arsinh_le_log_two_mul_add_one hx.le
  have h := ((hlim.sub (hlim.comp hscale)).add_const (log r)).div_const (2 * π)
  rw [sub_self, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [intervalIntegral.integral_sub ((hcont r hr).intervalIntegrable ..)
    ((hcont 1 one_pos).intervalIntegrable ..), heval r hr, heval 1 one_pos, div_one,
    Function.comp_apply, log_div hN.ne' hr.ne']
  ring

end MathlibExt.Analysis.PotentialTheory
