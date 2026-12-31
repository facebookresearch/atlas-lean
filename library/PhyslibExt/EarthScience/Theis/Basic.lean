/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Theis well function and the radial diffusion equation

The radius and elapsed time enter the drawdown through a single positive variable.

## i. Overview

An ideal line well pumps at a constant rate from a uniform confined aquifer. The
drawdown is a multiple of the tail integral of `exp (-y) / y`. For a positive lower
limit the integrand is smooth and is bounded above on the tail by an integrable
exponential. Subtracting two tails gives the derivative by the fundamental theorem
of calculus. All derivatives below concern the positive domain.

## ii. Key results

- `hasDerivAt_wellFunction` differentiates the lower limit.
- `contDiffAt_wellFunction` gives smoothness on the positive axis.
- `tendsto_wellFunction_atTop` supplies the initial and far-field limits.

## iii. Table of contents

- A. Radial flow at a constant pumping rate
- B. The positive real exponential integral

## iv. References

- [C. V. Theis, *The relation between the lowering of the piezometric surface and the
  rate and duration of discharge of a well using ground-water storage*
  (USGS 1952 reprint, pp. 3–4, (2)–(5))][theis1935relation]
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace PhyslibExt.EarthScience.Theis

noncomputable section

/-! ## A. Radial flow at a constant pumping rate -/

/-- The well function at positive similarity variable $u$ is the tail integral
of $e^{-y}/y$ above $u$ with respect to Lebesgue measure.

Source: [C. V. Theis, *The relation between the lowering of the piezometric surface
and the rate and duration of discharge of a well using ground-water storage*
(USGS 1952 reprint, p. 3, (2)–(4))][theis1935relation]. -/
@[expose] public def wellFunction (u : ℝ) : ℝ :=
  ∫ y in Ioi u, Real.exp (-y) / y

/-- The similarity variable $u = r^2 S/(4 T t)$ uses storativity $S$, transmissivity $T$,
radius $r$ and time $t$.

Source: [C. V. Theis, *The relation between the lowering of the piezometric surface
and the rate and duration of discharge of a well using ground-water storage*
(USGS 1952 reprint, p. 3, (4))][theis1935relation]. -/
@[expose] public def theisVariable (S T r t : ℝ) : ℝ :=
  r ^ 2 * S / (4 * T * t)

/-- The Theis drawdown at radius $r$ and time $t$ is $Q W(r^2 S/(4 T t))/(4\pi T)$
for a well discharging at constant rate $Q$, where $W$ is the well function.

Source: [C. V. Theis, *The relation between the lowering of the piezometric surface
and the rate and duration of discharge of a well using ground-water storage*
(USGS 1952 reprint, p. 3, (4))][theis1935relation]. -/
@[expose] public def theisDrawdown (Q S T r t : ℝ) : ℝ :=
  Q / (4 * Real.pi * T) * wellFunction (theisVariable S T r t)

/-- Radial derivative of a drawdown field at fixed time. -/
@[expose] public def radialDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ρ => s ρ t) r

/-- Second radial derivative of a drawdown field at fixed time. -/
@[expose] public def radialDeriv2 (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ρ => deriv (fun ρ' => s ρ' t) ρ) r

/-- Time derivative of a drawdown field at fixed radius. -/
@[expose] public def timeDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun τ => s r τ) t

/-- The radial equation $S s_t = T (s_{rr} + s_r/r)$ at positive radius and time.
The predicate records the equation alone. Smoothness is a separate conclusion. -/
@[expose] public def IsRadialAquiferSolution (S T : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ r t : ℝ, 0 < r → 0 < t →
    S * timeDeriv s r t = T * (radialDeriv2 s r t + (1 / r) * radialDeriv s r t)

/-! ## B. The positive real exponential integral -/

private lemma integrable_kernel {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun y : ℝ => Real.exp (-y) / y) (Ioi u) := by
  have h := (integrableOn_exp_neg_Ioi u).div_const u
  refine Integrable.mono_nonneg h ?_ ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).measurable.div
      measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact div_nonneg (Real.exp_pos _).le (hu.trans hy).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hu hy.le

/-- On the positive axis, the derivative of the well function is the negative
of its integrand at the lower limit. -/
public lemma hasDerivAt_wellFunction {u : ℝ} (hu : 0 < u) :
    HasDerivAt wellFunction (-(Real.exp (-u) / u)) u := by
  let f (y : ℝ) := Real.exp (-y) / y
  have hcont : ContinuousAt f u :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id hu.ne'
  have hm : StronglyMeasurable f :=
    ((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).stronglyMeasurable
  have h : HasDerivAt (fun v => ∫ y in u..v, f y) (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (by simp) hm.stronglyMeasurableAtFilter hcont
  have hd : HasDerivAt (fun v => wellFunction u - ∫ y in u..v, f y) (-f u) u := by
    simpa only [zero_sub] using h.const_sub (wellFunction u)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  have he := intervalIntegral.integral_Ioi_sub_Ioi' (integrable_kernel hu)
    (integrable_kernel hv)
  change wellFunction u - wellFunction v = ∫ y in u..v, f y at he
  rw [← he, sub_sub_cancel]

/-- The well function is smooth at each positive argument. -/
public lemma contDiffAt_wellFunction {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ ∞ wellFunction u := by
  have hd : ContDiffOn ℝ ∞ wellFunction (Ioi 0) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun v hv => (hasDerivAt_wellFunction hv).differentiableAt.differentiableWithinAt, ?_⟩
    have he : ContDiffOn ℝ ∞ (fun v : ℝ => -(Real.exp (-v) / v)) (Ioi 0) :=
      ((contDiffOn_id.neg.exp).div contDiffOn_id (fun _ hv => ne_of_gt hv)).neg
    exact he.congr fun v hv => (hasDerivAt_wellFunction hv).deriv
  exact hd.contDiffAt (Ioi_mem_nhds hu)

/-- The well function tends to zero as its argument tends to infinity. -/
public lemma tendsto_wellFunction_atTop : Tendsto wellFunction atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero (f := fun y : ℝ => Real.exp (-y) / y) (μ := volume) tendsto_id

end

end PhyslibExt.EarthScience.Theis
