/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Steady-state equations of the ZIP transporter model

The four components, indexed from zero, are the transporter level, internal zinc, activator
and inhibitor. At a positive activator level the steady-state equations are equivalent to a
quartic equation in that level and three explicit recovery equations.
-/

public section

namespace Domains.Biology.Dynamics.ZipTransporter

/-- **ZIP transporter vector field.** Write $u=(a,z,x,v)$ for the transporter level, internal
zinc, activator and inhibitor. For real $\kappa,K,\gamma_1,\gamma_2,\gamma_3,\mu$ put
$f=\mu/(\mu+K)$, with division by zero giving zero. The four rates are

$$\big(\kappa x^2(1-a)-a,\; af-z,\; 1-\gamma_1 xv-x,\;
\gamma_2 z-\gamma_3 xv-(1+\gamma_2 z)v\big).$$

Source: [J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, *Global Hopf Bifurcation
in the ZIP regulatory system* (§2) (not read; unverified)][claus2014zip]. -/
noncomputable def field (κ K γ₁ γ₂ γ₃ μ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![κ * u 2 ^ 2 * (1 - u 0) - u 0, u 0 * (μ / (μ + K)) - u 1,
    1 - γ₁ * u 2 * u 3 - u 2, γ₂ * u 1 - γ₃ * u 2 * u 3 - (1 + γ₂ * u 1) * u 3]

/-- **ZIP equilibrium quartic.** For real $\kappa,K,\gamma_1,\gamma_2,\gamma_3,\mu,x$ let
$f=\mu/(\mu+K)$, with division by zero giving zero. The scalar expression is

$$\gamma_3\kappa x^4+(f\gamma_2(1+\gamma_1)+1-\gamma_3)\kappa x^3
 +(\gamma_3-\kappa-f\gamma_2\kappa)x^2+(1-\gamma_3)x-1.$$

Source: [J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, *Global Hopf Bifurcation
in the ZIP regulatory system* (§2 and Appendix B, Lemmas B.1–B.2)
(not read; unverified)][claus2014zip]. -/
noncomputable def quartic (κ K γ₁ γ₂ γ₃ μ x : ℝ) : ℝ :=
  let f := μ / (μ + K)
  γ₃ * κ * x ^ 4 + (f * γ₂ * (1 + γ₁) + 1 - γ₃) * κ * x ^ 3 +
    (γ₃ - κ - f * γ₂ * κ) * x ^ 2 + (1 - γ₃) * x - 1

/-- **Reduction of the ZIP steady-state equations.** For $\kappa,\gamma_1>0$ and arbitrary
real $K,\gamma_2,\gamma_3,\mu$, a state $(a,z,x,v)\in\mathbb R^4$ with $x>0$ is stationary
if and only if $x$ is a zero of the ZIP equilibrium quartic and

$$a=\frac{\kappa x^2}{1+\kappa x^2},\qquad z=a\frac{\mu}{\mu+K},\qquad
v=\frac{1-x}{\gamma_1x}.$$

Division by zero gives zero. The equivalence with these parameter ranges is derived here.

Source: [J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, *Global Hopf Bifurcation
in the ZIP regulatory system* (§2 and Appendix B, Lemmas B.1–B.2)
(not read; unverified)][claus2014zip]. -/
theorem field_eq_zero_iff {κ K γ₁ γ₂ γ₃ μ : ℝ} {u : Fin 4 → ℝ} (hκ : 0 < κ) (hγ : 0 < γ₁)
    (hx : 0 < u 2) :
    field κ K γ₁ γ₂ γ₃ μ u = 0 ↔
      u 0 = κ * u 2 ^ 2 / (1 + κ * u 2 ^ 2) ∧ u 1 = u 0 * (μ / (μ + K)) ∧
      u 3 = (1 - u 2) / (γ₁ * u 2) ∧ quartic κ K γ₁ γ₂ γ₃ μ (u 2) = 0 := by
  let F := field κ K γ₁ γ₂ γ₃ μ u
  have h₁ : F 0 = 0 ↔ u 0 = κ * u 2 ^ 2 / (1 + κ * u 2 ^ 2) := by
    rw [eq_div_iff (by positivity)]
    change κ * u 2 ^ 2 * (1 - u 0) - u 0 = 0 ↔ _
    constructor <;> intro h <;> linear_combination -h
  have h₂ : F 1 = 0 ↔ u 1 = u 0 * (μ / (μ + K)) := sub_eq_zero.trans eq_comm
  have h₃ : F 2 = 0 ↔ u 3 = (1 - u 2) / (γ₁ * u 2) := by
    rw [eq_div_iff (by positivity)]
    change 1 - γ₁ * u 2 * u 3 - u 2 = 0 ↔ _
    constructor <;> intro h <;> linear_combination -h
  -- The factor multiplying the inhibitor rate is nonzero even at zero zinc influx.
  have elim (ha : F 0 = 0) (hz : F 1 = 0) (hx' : F 2 = 0) :
      quartic κ K γ₁ γ₂ γ₃ μ (u 2) = (1 + κ * u 2 ^ 2) * (γ₁ * u 2) * F 3 := by
    change κ * u 2 ^ 2 * (1 - u 0) - u 0 = 0 at ha
    change u 0 * (μ / (μ + K)) - u 1 = 0 at hz
    change 1 - γ₁ * u 2 * u 3 - u 2 = 0 at hx'
    change _ = _ * (γ₂ * u 1 - γ₃ * u 2 * u 3 - (1 + γ₂ * u 1) * u 3)
    unfold quartic
    linear_combination
      γ₂ * ((1 + γ₁) * u 2 - 1) * ((μ / (μ + K)) * ha + (1 + κ * u 2 ^ 2) * hz) -
        (1 + κ * u 2 ^ 2) * (γ₂ * u 1 + 1 + γ₃ * u 2) * hx'
  rw [← h₁, ← h₂, ← h₃]
  constructor
  · intro h
    have he (i : Fin 4) : F i = 0 := congrFun h i
    exact ⟨he 0, he 1, he 2, by rw [elim (he 0) (he 1) (he 2), he 3, mul_zero]⟩
  · rintro ⟨ha, hz, hx', hq⟩
    rw [elim ha hz hx'] at hq
    have hv := (mul_eq_zero.mp hq).resolve_left (by positivity)
    funext i
    fin_cases i
    · exact ha
    · exact hz
    · exact hx'
    · exact hv

/-- **Equilibrium without external zinc.** For $\kappa,\gamma_3>0$, arbitrary real
$K,\gamma_1,\gamma_2$ and $\mu=0$, a state $(a,z,x,v)$ with $x\geq 0$ is stationary exactly
when it equals $(\kappa/(1+\kappa),0,1,0)$. This boundary case is derived here from the
ZIP equations, with $0/0$ read as zero.

Source: [J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, *Global Hopf Bifurcation
in the ZIP regulatory system* (§2) (not read; unverified)][claus2014zip]. -/
theorem field_zero_zinc_eq_zero_iff {κ K γ₁ γ₂ γ₃ : ℝ} {u : Fin 4 → ℝ} (hκ : 0 < κ)
    (hγ : 0 < γ₃) (hx : 0 ≤ u 2) :
    field κ K γ₁ γ₂ γ₃ 0 u = 0 ↔ u = ![κ / (1 + κ), 0, 1, 0] := by
  have hd : 1 + κ ≠ 0 := by positivity
  constructor
  · intro h
    have hz : u 0 * (0 / (0 + K)) - u 1 = 0 := congrFun h 1
    have hv : γ₂ * u 1 - γ₃ * u 2 * u 3 - (1 + γ₂ * u 1) * u 3 = 0 := congrFun h 3
    have he : 1 - γ₁ * u 2 * u 3 - u 2 = 0 := congrFun h 2
    have ha : κ * u 2 ^ 2 * (1 - u 0) - u 0 = 0 := congrFun h 0
    simp only [zero_div, mul_zero, zero_sub, neg_eq_zero] at hz
    have hv' : u 3 = 0 := by
      apply (mul_eq_zero.mp (show (1 + γ₃ * u 2) * u 3 = 0 from ?_)).resolve_left (by positivity)
      rw [hz] at hv
      linear_combination -hv
    have he' : u 2 = 1 := by rw [hv'] at he; linear_combination -he
    have ha' : u 0 = κ / (1 + κ) := by
      rw [eq_div_iff hd]
      rw [he'] at ha
      linear_combination -ha
    funext i
    fin_cases i
    · exact ha'
    · exact hz
    · exact he'
    · exact hv'
  · rintro rfl
    funext i
    fin_cases i
    · change κ * 1 ^ 2 * (1 - κ / (1 + κ)) - κ / (1 + κ) = 0
      linear_combination -(div_mul_cancel₀ κ hd)
    · change κ / (1 + κ) * (0 / (0 + K)) - 0 = 0
      simp
    · change 1 - γ₁ * 1 * 0 - 1 = 0
      simp
    · change γ₂ * 0 - γ₃ * 1 * 0 - (1 + γ₂ * 0) * 0 = 0
      simp

end Domains.Biology.Dynamics.ZipTransporter
