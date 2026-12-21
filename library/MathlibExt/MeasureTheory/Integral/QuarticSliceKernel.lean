/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A separately continuous function with a discontinuous slice integral

The sections parallel to either axis are continuous. The diagonal detects the failure
of joint continuity, and a primitive in the first variable gives the jump of the integral.
-/

public section

open Set Filter Topology MeasureTheory

namespace Real

/-- **A separately continuous rational kernel on the plane.**
The kernel $K$ on the real plane takes the value $2xy/(x^4+y^2)$ at each point other
than the origin and has value zero at the origin.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.17, p. 295,
https://www.jirka.org/ra/, specifies this kernel and its value at the origin. -/
@[expose] noncomputable def quarticSliceKernel (z : ℝ × ℝ) : ℝ :=
  2 * z.1 * z.2 / (z.1 ^ 4 + z.2 ^ 2)

/-- **Continuity and Riemann integrability of the horizontal sections.**
For every real $y$, the function $x\mapsto K(x,y)$ is continuous on the real line
and is Riemann integrable on each bounded nondegenerate interval.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.5, Exercise 7.5.17(a), p. 295, https://www.jirka.org/ra/. -/
theorem quarticSliceKernel_horizontal (y : ℝ) :
    Continuous (fun x : ℝ ↦ quarticSliceKernel (x, y)) ∧
      ∀ I : BoxIntegral.Box (Fin 1), BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann
        (fun t ↦ quarticSliceKernel (t 0, y))
        (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul := by
  have hc : Continuous (fun x : ℝ ↦ quarticSliceKernel (x, y)) := by
    by_cases hy : y = 0
    · simp [hy, quarticSliceKernel, continuous_const]
    · apply Continuous.div (by fun_prop : Continuous (fun x : ℝ ↦ 2 * x * y)) (by fun_prop)
      intro x
      positivity
  refine ⟨hc, fun I ↦ ?_⟩
  have ht : Continuous (fun t : Fin 1 → ℝ ↦ quarticSliceKernel (t 0, y)) :=
    hc.comp (continuous_apply 0)
  exact BoxIntegral.integrable_of_continuousOn (I := I) BoxIntegral.IntegrationParams.Riemann
    ht.continuousOn (volume : Measure (Fin 1 → ℝ))

/-- **Continuity of the vertical sections.**
For each real $x$, the function $y\mapsto K(x,y)$ is continuous on the entire real line.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.5, Exercise 7.5.17(b), p. 295, https://www.jirka.org/ra/. -/
theorem quarticSliceKernel_vertical (x : ℝ) :
    Continuous (fun y : ℝ ↦ quarticSliceKernel (x, y)) := by
  by_cases hx : x = 0
  · simp [hx, quarticSliceKernel, continuous_const]
  · apply Continuous.div (by fun_prop : Continuous (fun y : ℝ ↦ 2 * x * y)) (by fun_prop)
    intro y
    positivity

/-- **Failure of joint continuity at the origin.**
The plane function $K$ is not continuous at $(0,0)$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.5, Exercise 7.5.17(c), p. 295, https://www.jirka.org/ra/. -/
theorem not_continuousAt_quarticSliceKernel_origin : ¬ ContinuousAt quarticSliceKernel (0, 0) := by
  intro hc
  have hd := hc.tendsto.comp
    ((continuous_id.prodMk continuous_id).continuousAt (x := (0 : ℝ))).tendsto
  have hdiag : Tendsto (fun t : ℝ ↦ quarticSliceKernel (t, t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, quarticSliceKernel, mul_zero, zero_mul, zero_div] using
      hd.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hrat : ContinuousAt (fun t : ℝ ↦ 2 / (t ^ 2 + 1)) 0 := by
    apply ContinuousAt.div (f := fun _ ↦ (2 : ℝ)) (g := fun t : ℝ ↦ t ^ 2 + 1) continuousAt_const
    · fun_prop
    · norm_num
  have hl : Tendsto (fun t : ℝ ↦ quarticSliceKernel (t, t)) (𝓝[>] 0) (𝓝 2) := by
    apply (show Tendsto (fun t : ℝ ↦ 2 / (t ^ 2 + 1)) (𝓝[>] 0) (𝓝 2) by
      simpa using hrat.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [quarticSliceKernel]
    have h₁ : t ^ 4 + t ^ 2 ≠ 0 := by positivity
    have h₂ : t ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  have bad := tendsto_nhds_unique hdiag hl
  norm_num at bad

/-- **Arctangent formula for the unit-interval slice integral.**
For each real $y\ne 0$, the integral of $K(x,y)$ in $x$ from $0$ to $1$ is
$\arctan(1/y)$. At $y=0$ the integral is zero, with the reciprocal at zero taken to be zero.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.5, Exercise 7.5.17(d), p. 295, https://www.jirka.org/ra/. The exercise asks for discontinuity
and suggests arctangent; the value at each parameter is derived here. -/
theorem integral_quarticSliceKernel (y : ℝ) :
    (∫ x in (0 : ℝ)..1, quarticSliceKernel (x, y)) = arctan y⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, quarticSliceKernel]
  have hD (x : ℝ) : HasDerivAt (fun t : ℝ ↦ arctan (t ^ 2 / y)) (quarticSliceKernel (x, y)) x := by
    have d : HasDerivAt (fun t : ℝ ↦ arctan (t ^ 2 / y))
        (1 / (1 + (x ^ 2 / y) ^ 2) * ((2 * x) / y)) x := by
      simpa using (((hasDerivAt_id x).pow 2).div_const y).arctan
    apply d.congr_deriv
    dsimp [quarticSliceKernel]
    have hn : x ^ 4 + y ^ 2 ≠ 0 := by positivity
    have hp : y ^ 2 + (x ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun x _ ↦ hD x) ((quarticSliceKernel_horizontal y).1.intervalIntegrable 0 1)

/-- **One-sided limits of the quartic kernel's slice integral.**
The unit-interval slice integral tends to $\pi/2$ as $y$ decreases to zero from the right,
and to $-\pi/2$ as $y$ increases to zero from the left.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.5, Exercise 7.5.17(d), p. 295, https://www.jirka.org/ra/. The two one-sided values are
derived here. -/
theorem integral_quarticSliceKernel_oneSidedLimits :
    Tendsto (fun y : ℝ ↦ ∫ x in (0 : ℝ)..1, quarticSliceKernel (x, y)) (𝓝[>] 0) (𝓝 (π / 2)) ∧
      Tendsto (fun y : ℝ ↦ ∫ x in (0 : ℝ)..1, quarticSliceKernel (x, y)) (𝓝[<] 0)
        (𝓝 (-(π / 2))) := by
  simp_rw [integral_quarticSliceKernel]
  exact ⟨(tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsGT_zero,
    (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsLT_zero⟩

/-- **Discontinuity of the parameter integral at zero.**
The function $y\mapsto\int_0^1 K(x,y)\,dx$ is not continuous at zero.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.5, Exercise 7.5.17(d), p. 295, https://www.jirka.org/ra/. -/
theorem not_continuousAt_integral_quarticSliceKernel :
    ¬ ContinuousAt (fun y : ℝ ↦ ∫ x in (0 : ℝ)..1, quarticSliceKernel (x, y)) 0 := by
  intro hc
  have h := tendsto_nhds_unique integral_quarticSliceKernel_oneSidedLimits.1
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  rw [integral_quarticSliceKernel] at h
  simp at h

end Real
