/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A continuous parameter kernel whose derivative has a divergent improper integral

The spatial coordinate damps an oscillating sine at the origin. Differentiating in the other
coordinate removes that control: on the positive horizontal axis the derivative is a reciprocal.
-/

@[expose] public section

open Set Filter MeasureTheory BoxIntegral Real
open scoped Topology

namespace DivergentParameterDerivative

local notation "B₁" => (Box.mk (ι := Fin 1) 0 1 (fun _ => zero_lt_one))

/-- **Sine kernel with a singular phase.**
For $(x,y)\ne(0,0)$ put $F(x,y)=x\sin(y/(x^2+y^2))$ and set $F(0,0)=0$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.7, p. 69, where the function and its value at the origin are specified. -/
noncomputable def oscillatingKernel (x y : ℝ) : ℝ := x * sin (y / (x ^ 2 + y ^ 2))

/-- **Joint continuity and Riemann integrability of every section.**
The function $F(x,y)=x\sin(y/(x^2+y^2))$, with value zero at the origin, is continuous on the
plane. For every real $y$, its section in $x$ is tagged Riemann integrable on the unit interval.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.7(a), p. 69. The tagged Riemann formulation is derived here. -/
theorem continuous_and_integrable_sections : Continuous (Function.uncurry oscillatingKernel) ∧
    ∀ y : ℝ, BoxIntegral.Integrable B₁ IntegrationParams.Riemann
      (fun x => oscillatingKernel (x 0) y) BoxAdditiveMap.volume := by
  have hc : Continuous (Function.uncurry oscillatingKernel) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x, y⟩
    rcases eq_or_ne x 0 with rfl | hx
    · apply Metric.continuousAt_iff.mpr
      intro ε hε
      refine ⟨ε, hε, fun z hz => ?_⟩
      change dist (oscillatingKernel z.1 z.2) (oscillatingKernel 0 y) < ε
      rw [show oscillatingKernel 0 y = 0 by simp [oscillatingKernel], Real.dist_eq, sub_zero]
      have hb : |oscillatingKernel z.1 z.2| ≤ |z.1| := by
        unfold oscillatingKernel; rw [abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg z.1)
      rw [Prod.dist_eq, Real.dist_eq, sub_zero] at hz
      exact hb.trans_lt ((le_max_left _ _).trans_lt hz)
    · have hn : x ^ 2 + y ^ 2 ≠ 0 := by positivity
      unfold Function.uncurry oscillatingKernel; fun_prop (disch := simp_all)
  refine ⟨hc, fun y => ?_⟩
  have hcont : Continuous (fun x : Fin 1 → ℝ => oscillatingKernel (x 0) y) := by
    change Continuous (Function.uncurry oscillatingKernel ∘ (fun x : Fin 1 → ℝ => (x 0, y)))
    exact hc.comp ((continuous_apply 0).prodMk continuous_const)
  unfold BoxAdditiveMap.volume
  exact BoxIntegral.integrable_of_continuousOn IntegrationParams.Riemann hcont.continuousOn volume

/-- **Parameter derivative of the oscillating sine kernel.**
Every section $y\mapsto F(x,y)$ has a derivative at every $y$. Its value is
$x\cos(y/(x^2+y^2))(x^2-y^2)/(x^2+y^2)^2$ off the origin and zero at the origin.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.7(b), p. 69. The exercise asks for existence; the formula is derived here. -/
theorem hasDerivAt_parameter (x y : ℝ) : HasDerivAt (oscillatingKernel x)
    (x * cos (y / (x ^ 2 + y ^ 2)) * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y := by
  rcases eq_or_ne x 0 with rfl | hx
  · change HasDerivAt (fun t => oscillatingKernel 0 t) _ y
    simpa [oscillatingKernel] using hasDerivAt_const y (0 : ℝ)
  have hn : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h := ((Real.hasDerivAt_sin _).comp y
    ((hasDerivAt_id y).fun_div ((hasDerivAt_pow 2 y).const_add (x ^ 2)) hn)).const_mul x
  convert h using 1
  · rfl
  · dsimp; field_simp; ring

private theorem derivative_on_axis (x : ℝ) : deriv (oscillatingKernel x) 0 = x⁻¹ := by
  rw [(hasDerivAt_parameter x 0).deriv]
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  · simp; field_simp

/-- **Discontinuity of the parameter derivative at the origin.**
For $F(x,y)=x\sin(y/(x^2+y^2))$ extended by zero at the origin, the map
$(x,y)\mapsto\partial_y F(x,y)$ is not continuous at $(0,0)$. Its values at $(x,0)$ tend to
positive infinity as $x$ tends to zero from above.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.7(b), p. 69. The source asks for discontinuity; the specific one-sided
divergence is derived here. -/
theorem parameter_derivative_discontinuous :
    (¬ContinuousAt (fun p : ℝ × ℝ => deriv (oscillatingKernel p.1) p.2) (0, 0)) ∧
      Tendsto (fun x : ℝ => deriv (oscillatingKernel x) 0) (𝓝[>] 0) atTop := by
  have hd : Tendsto (fun x : ℝ => deriv (oscillatingKernel x) 0) (𝓝[>] 0) atTop := by
    simp only [derivative_on_axis]; exact tendsto_inv_nhdsGT_zero
  refine ⟨fun h => ?_, hd⟩
  have hc := h.comp (f := fun t : ℝ => (t, (0 : ℝ))) (x := 0)
    ((continuous_id.prodMk continuous_const).continuousAt)
  exact not_tendsto_nhds_of_tendsto_atTop hd _ hc.continuousWithinAt.tendsto

/-- **Divergent improper integral of the parameter derivative.**
For every $a>0$, the integral of $\partial_y F(x,0)$ in $x$ from $a$ to one is $-\log a$.
As $a$ decreases to zero this integral tends to positive infinity; it has no finite real limit.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.7(c), p. 69. The source asks for nonexistence of the improper integral;
the exact cutoff value and divergence to positive infinity are derived here. -/
theorem improper_integral_diverges :
    (∀ a : ℝ, 0 < a → (∫ x in a..1, deriv (oscillatingKernel x) 0) = -log a) ∧
    Tendsto (fun a : ℝ => ∫ x in a..1, deriv (oscillatingKernel x) 0) (𝓝[>] 0) atTop ∧
    ¬∃ L : ℝ, Tendsto (fun a : ℝ => ∫ x in a..1, deriv (oscillatingKernel x) 0) (𝓝[>] 0) (𝓝 L) := by
  have H (a : ℝ) (ha : 0 < a) : (∫ x in a..1, deriv (oscillatingKernel x) 0) = -log a := by
    simp only [derivative_on_axis]
    have hz : (0 : ℝ) ∉ uIcc a 1 := by
      intro h; exact (lt_min ha zero_lt_one).not_ge h.1
    rw [integral_inv hz, one_div, Real.log_inv]
  have T : Tendsto (fun a : ℝ => ∫ x in a..1, deriv (oscillatingKernel x) 0) (𝓝[>] 0) atTop := by
    have hlog := (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
    apply hlog.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Function.comp_apply, Real.log_inv] using (H t ht).symm
  exact ⟨H, T, fun ⟨L, hL⟩ => not_tendsto_nhds_of_tendsto_atTop T L hL⟩

end DivergentParameterDerivative
