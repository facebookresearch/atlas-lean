/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.PDE.LocalColeHopf
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.NormNum

/-!
# Calculus of jointly smooth space-time fields

For a field `u : ℝ → ℝ → ℝ` of time and space whose uncurried form is jointly `C^n` on `ℝ × ℝ`,
this file gives the derivatives of its time and space slices, the joint regularity of its partial
derivatives, and the time derivative of its integral over a fixed spatial interval. It also
integrates the logarithmic derivative of a positive `C¹` function over an interval.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology Interval

namespace MathlibExt.Analysis.PDE.SpaceTimeCalculus

/-- If `u` is jointly `C^n` on `ℝ × ℝ` with `n ≠ 0`, then every time slice `u t` has the
derivative `deriv (u t) x` at every point `x`. This is `ColeHopf.OnInterval.space_derivative`
with both open sets equal to `Set.univ`. -/
theorem hasDerivAt_slice_x {u : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hn : n ≠ 0) (t x : ℝ) :
    HasDerivAt (u t) (deriv (u t) x) x :=
  ColeHopf.OnInterval.space_derivative isOpen_univ isOpen_univ hu.contDiffOn hn t x
    (mem_univ t) (mem_univ x)

/-- If `u` is jointly `C^n` on `ℝ × ℝ` with `n ≠ 0`, then every space slice `s ↦ u s x` has the
derivative `deriv (fun s => u s x) t` at every time `t`. This is
`ColeHopf.OnInterval.time_derivative` with both open sets equal to `Set.univ`. -/
theorem hasDerivAt_slice_t {u : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hn : n ≠ 0) (t x : ℝ) :
    HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t :=
  ColeHopf.OnInterval.time_derivative isOpen_univ isOpen_univ hu.contDiffOn hn t x
    (mem_univ t) (mem_univ x)

/-- If `u` is jointly `C^n` on `ℝ × ℝ`, `n ≠ 0` and `m + 1 ≤ n`, then the spatial partial
derivative `(t, x) ↦ deriv (u t) x` is jointly `C^m`. This is
`ColeHopf.OnInterval.contDiffOn_spaceDeriv` with both open sets equal to `Set.univ`. -/
theorem contDiff_dx {u : ℝ → ℝ → ℝ} {m n : ℕ∞ω}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hn : n ≠ 0) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (fun t x => deriv (u t) x)) := by
  simpa only [univ_prod_univ, contDiffOn_univ] using
    ColeHopf.OnInterval.contDiffOn_spaceDeriv isOpen_univ isOpen_univ hu.contDiffOn hn hm

/-- If `u` is jointly `C^n` on `ℝ × ℝ`, `n ≠ 0` and `m + 1 ≤ n`, then the time partial
derivative `(t, x) ↦ deriv (fun s => u s x) t` is jointly `C^m`. This is
`ColeHopf.OnInterval.contDiffOn_timeDeriv` with both open sets equal to `Set.univ`. -/
theorem contDiff_dt {u : ℝ → ℝ → ℝ} {m n : ℕ∞ω}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hn : n ≠ 0) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (fun t x => deriv (fun s => u s x) t)) := by
  simpa only [univ_prod_univ, contDiffOn_univ] using
    ColeHopf.OnInterval.contDiffOn_timeDeriv isOpen_univ isOpen_univ hu.contDiffOn hn hm

/-- **Differentiation under the integral sign in time.** If `u` is jointly `C²` on `ℝ × ℝ`, then
`s ↦ ∫ y in a..b, u s y` has the derivative `∫ y in a..b, deriv (fun s => u s y) t` at every
time `t`. This is the one-variable form of Mathlib's
`intervalIntegral.hasFDerivAt_integral_of_contDiffOn`, applied to the neighborhood `Set.univ`
of `t`. -/
theorem hasDerivAt_integral_time {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (a b t : ℝ) :
    HasDerivAt (fun s => ∫ y in a..b, u s y)
      (∫ y in a..b, deriv (fun s => u s y) t) t := by
  have hc : Continuous fun y => fderiv ℝ (fun s => u s y) t := by
    have heq : (fun y => fderiv ℝ (fun s => u s y) t) = fun y =>
        (fderiv ℝ (Function.uncurry u) (t, y)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      funext y
      have h1 : HasFDerivAt (fun s : ℝ => (s, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        hasFDerivAt_prodMk_left t y
      exact ((hu.differentiable (by norm_num) (t, y)).hasFDerivAt.comp t h1).fderiv
    rw [heq]
    exact ((hu.continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := t)
    Filter.univ_mem ((hu.of_le (by norm_num)).contDiffOn (s := univ ×ˢ uIcc a b))).hasDerivAt
  rwa [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable (μ := volume) a b)] at h

/-- For a positive `C¹` function `f`, the oriented interval integral of the logarithmic derivative
`deriv f / f` from `a` to `b` is `log (f b) - log (f a)`. -/
theorem integral_logarithmic_derivative (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hp : ∀ x, 0 < f x) (a b : ℝ) :
    (∫ y in a..b, deriv f y / f y) = Real.log (f b) - Real.log (f a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y _
    exact (hf.differentiable (by norm_num) y).hasDerivAt.log (ne_of_gt (hp y))
  · exact ((hf.continuous_deriv (by norm_num)).div hf.continuous
      (fun y => ne_of_gt (hp y))).intervalIntegrable a b
end MathlibExt.Analysis.PDE.SpaceTimeCalculus
