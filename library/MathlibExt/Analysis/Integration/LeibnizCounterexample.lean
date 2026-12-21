/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A failure of differentiation under the Riemann integral

The parameter-dependent integrand vanishes on both axes. Its average has a nonzero derivative
at zero, although the parameter derivative vanishes along the entire section there.
-/

@[expose] public section

open BoxIntegral MeasureTheory Set

namespace LeibnizCounterexample

local notation "B₁" => (Box.mk (ι := Fin 1) 0 1 (fun _ => zero_lt_one))

/-- **Cubic-parameter kernel with a singular corner.**
For real $x,y$ set $F(x,y)=xy^3/(x^2+y^2)^2$ off the origin, and put $F(0,0)=0$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.6, p. 69, where this function and its value at the origin are specified. -/
noncomputable def cubicParameterKernel (x y : ℝ) : ℝ := x * y ^ 3 / (x ^ 2 + y ^ 2) ^ 2

private theorem continuous_section (y : ℝ) : Continuous (fun x => cubicParameterKernel x y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [cubicParameterKernel] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · have hn (x : ℝ) : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    unfold cubicParameterKernel; fun_prop (disch := simp [hn])

private theorem riemann_section {h : ℝ → ℝ} (hc : Continuous h) :
    HasIntegral B₁ IntegrationParams.Riemann (fun x => h (x 0)) BoxAdditiveMap.volume
      (∫ x in (0 : ℝ)..1, h x) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : e ⁻¹' Ioc (0 : ℝ) 1 = (B₁ : Set (Fin 1 → ℝ)) := by
    ext x
    change x 0 ∈ Ioc (0 : ℝ) 1 ↔ ∀ i : Fin 1, x i ∈ Ioc (0 : ℝ) 1
    exact ⟨fun h i => Subsingleton.elim i 0 ▸ h, fun h => h 0⟩
  have H := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding h (Ioc 0 1)
  change (∫ x in e ⁻¹' Ioc 0 1, h (x 0)) = _ at H
  rw [he] at H
  rw [intervalIntegral.integral_of_le zero_le_one, ← H]
  have hcomp : ContinuousOn (fun x : Fin 1 → ℝ => h (x 0)) (Box.Icc B₁) :=
    (hc.comp (continuous_apply 0)).continuousOn
  unfold BoxAdditiveMap.volume
  exact hcomp.hasBoxIntegral (volume : Measure (Fin 1 → ℝ)) IntegrationParams.Riemann

private theorem integral_section (y : ℝ) :
    (∫ x in (0 : ℝ)..1, cubicParameterKernel x y) = y / (2 * (y ^ 2 + 1)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [cubicParameterKernel]
  have hn (x : ℝ) : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hD (x : ℝ) : HasDerivAt (fun t : ℝ => y / 2 * (t ^ 2 / (t ^ 2 + y ^ 2)))
      (cubicParameterKernel x y) x := by
    have h := ((hasDerivAt_pow 2 x).fun_div ((hasDerivAt_pow 2 x).add_const (y ^ 2))
      (hn x)).const_mul (y / 2)
    convert h using 1; simp [cubicParameterKernel]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    ((continuous_section y).intervalIntegrable _ _)]
  simp [div_eq_mul_inv, mul_inv_rev, add_comm (1 : ℝ) (y ^ 2)]; ring

/-- **Riemann integral of each spatial section.**
For each real parameter $y$, the tagged Riemann integral of $F(x,y)$ in $x$ over the unit
interval exists and equals $y/(2(y^2+1))$. Here $F(x,y)=xy^3/(x^2+y^2)^2$ with value zero
at the origin, and the tags are taken in the closed subintervals with ordinary length weights.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.6(a), p. 69, which gives the integral value. The tagged Riemann formulation
is derived here. -/
theorem hasIntegral_section (y : ℝ) :
    HasIntegral B₁ IntegrationParams.Riemann (fun x => cubicParameterKernel (x 0) y)
      BoxAdditiveMap.volume (y / (2 * (y ^ 2 + 1))) := by
  rw [← integral_section y]; exact riemann_section (continuous_section y)

local notation "G" => (fun y : ℝ => BoxIntegral.integral B₁ IntegrationParams.Riemann
  (fun x => cubicParameterKernel (x 0) y) BoxAdditiveMap.volume)

/-- **Continuous derivative of the integrated sections.**
Write $G(y)=\int_0^1 F(x,y)\,dx$ for the Riemann integral of the cubic-parameter kernel. Then
$G$ has a continuous derivative on the real line, and $G'(y)=(1-y^2)/(2(y^2+1)^2)$ at every $y$.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.6(a), p. 69, which gives the derivative formula and states its continuity.
The version for the tagged Riemann integral is derived here. -/
theorem derivative_of_integrated_sections : Continuous (deriv G) ∧
    ∀ y : ℝ, HasDerivAt G ((1 - y ^ 2) / (2 * (y ^ 2 + 1) ^ 2)) y := by
  have he : G = fun y : ℝ => y / (2 * (y ^ 2 + 1)) :=
    funext fun y => (hasIntegral_section y).integral_eq
  have hd (y : ℝ) : HasDerivAt G ((1 - y ^ 2) / (2 * (y ^ 2 + 1) ^ 2)) y := by
    rw [he]
    have h := (hasDerivAt_id y).fun_div (((hasDerivAt_pow 2 y).add_const 1).const_mul 2)
      (by dsimp; positivity)
    apply h.congr_deriv
    dsimp; field_simp; ring
  refine ⟨?_, hd⟩
  rw [show deriv G = _ from funext (fun y => (hd y).deriv)]
  have hn : ∀ y : ℝ, 2 * (y ^ 2 + 1) ^ 2 ≠ 0 := fun y => by positivity
  exact (continuous_const.sub (continuous_id.pow 2)).div
    (continuous_const.mul (((continuous_id.pow 2).add continuous_const).pow 2)) hn

/-- **Every parameter section has a derivative.**
For all real $x,y$, differentiating $F(x,y)=xy^3/(x^2+y^2)^2$ in $y$ gives
$xy^2(3x^2-y^2)/(x^2+y^2)^3$. The integrand and this formula both take the value zero at the
origin; the derivative there is an actual derivative of the constant zero parameter section.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.6(b), p. 69. Existence and computation of the parameter derivative are
requested there; the explicit formula is derived here. -/
theorem hasDerivAt_parameter (x y : ℝ) : HasDerivAt (cubicParameterKernel x)
    (x * y ^ 2 * (3 * x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 3) y := by
  rcases eq_or_ne x 0 with rfl | hx
  · change HasDerivAt (fun t => cubicParameterKernel 0 t) _ y
    simpa [cubicParameterKernel] using hasDerivAt_const y (0 : ℝ)
  have hn : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_pow 3 y).const_mul x).fun_div
    (((hasDerivAt_pow 2 y).const_add (x ^ 2)).pow 2) (pow_ne_zero _ hn)
  convert h using 1
  · rfl
  · dsimp; field_simp; ring

/-- **An integrable parameter derivative that cannot be passed through the integral.**
For each real $y$, the function $x\mapsto\partial_y F(x,y)$ is Riemann integrable on the
unit interval. Nevertheless, the derivative at zero of $G(y)=\int_0^1 F(x,y)\,dx$ is $1/2$,
while $\int_0^1 \partial_y F(x,0)\,dx=0$. In particular these two quantities differ.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.6(c), p. 69, which asks for integrability and inequality at zero. The exact
values on both sides and the tagged Riemann formulation are derived here. -/
theorem failure_at_zero :
    (∀ y : ℝ, BoxIntegral.Integrable B₁ IntegrationParams.Riemann
      (fun x => deriv (cubicParameterKernel (x 0)) y) BoxAdditiveMap.volume) ∧
    let J := BoxIntegral.integral B₁ IntegrationParams.Riemann
      (fun x => deriv (cubicParameterKernel (x 0)) 0) BoxAdditiveMap.volume
    deriv G 0 = 1 / 2 ∧ J = 0 ∧ deriv G 0 ≠ J := by
  constructor
  · intro y
    apply HasIntegral.integrable
      (riemann_section (h := fun x => deriv (cubicParameterKernel x) y) ?_)
    simp_rw [(hasDerivAt_parameter _ _).deriv]
    rcases eq_or_ne y 0 with rfl | hy
    · simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · have hn (x : ℝ) : x ^ 2 + y ^ 2 ≠ 0 := by positivity
      fun_prop (disch := simp [hn])
  · have hG := (derivative_of_integrated_sections.2 0).deriv
    norm_num at hG
    dsimp only
    rw [hG]; simp_rw [(hasDerivAt_parameter _ _).deriv]
    norm_num [BoxIntegral.integral_zero]

end LeibnizCounterexample
