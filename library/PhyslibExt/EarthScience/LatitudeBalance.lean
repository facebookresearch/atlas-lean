/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# One-dimensional diffusive Budyko–Sellers energy balance

The temperature depends on sine latitude and time, with zero limiting flux at each pole.

## i. Overview

Meridional diffusion couples the radiative balances at different latitudes. The equator is
an interior point. Its temperature gradient vanishes on a symmetric time slice, not by a
boundary condition imposed on every solution.

## ii. Key results

- `LatitudeBalance.solves` gives the interior equation and the two one-sided flux limits.
- `LatitudeBalance.rules` gives the equatorial derivative and characterizes any ice line
  on a symmetric slice.

## iii. Table of contents

- A. Insolation and albedo
- B. The temperature equation and ice line
- C. Symmetric temperature profiles

## iv. References

The model references are given with `LatitudeBalance.solves`. The consequences for symmetric
profiles are derived here.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace LatitudeBalance

/-! ## A. Insolation and albedo -/

/-- Parameters for a diffusive Budyko–Sellers model on sine latitudes $-1\le x\le 1$.
Heat capacity $C$, diffusivity $D$, mean insolation $Q$ and the outgoing radiation
coefficients $A,B$ are positive. The insolation profile $s$ is continuous, even and positive
on $[-1,1]$, with $\int_0^1 s(x)\,dx=1$. The coalbedo $1-\alpha(x,u)$ lies in $(0,1]$.
It is either smooth in temperature at each latitude or takes constant values $a_f>a_i$
strictly above and strictly below the ice temperature, respectively. In the step case
only the range restricts the value at the threshold. -/
structure Model where
  /-- Heat capacity. -/
  C : ℝ
  /-- Meridional heat diffusivity. -/
  D : ℝ
  /-- Global mean insolation. -/
  Q : ℝ
  /-- Intercept of the outgoing longwave flux. -/
  A : ℝ
  /-- Temperature slope of the outgoing longwave flux. -/
  B : ℝ
  /-- Ice-edge temperature. -/
  ice : ℝ
  /-- All five physical coefficients are positive. -/
  positive : 0 < C ∧ 0 < D ∧ 0 < Q ∧ 0 < A ∧ 0 < B
  /-- Insolation as a function of sine latitude. -/
  sun : ℝ → ℝ
  /-- Insolation varies continuously between the poles. -/
  cont : ContinuousOn sun (Icc (-1) 1)
  /-- Insolation agrees at reflected latitudes. -/
  evenSun : ∀ x ∈ Icc (-1 : ℝ) 1, sun (-x) = sun x
  /-- Insolation is positive throughout the latitude interval. -/
  lit : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < sun x
  /-- The profile integrates to one from the equator to the north pole. -/
  norm : (∫ x in (0 : ℝ)..1, sun x) = 1
  /-- Albedo as a function of sine latitude and temperature, in that order. -/
  albedo : ℝ → ℝ → ℝ
  /-- The absorbed fraction is positive and at most one. -/
  range : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ u, 1 - albedo x u ∈ Ioc (0 : ℝ) 1
  /-- Smooth albedo in temperature, equivalently smooth coalbedo, or two strictly ordered
  coalbedo levels away from the threshold. -/
  law : (∀ x ∈ Icc (-1 : ℝ) 1, ContDiff ℝ ∞ (albedo x)) ∨
    ∃ af ai : ℝ, af > ai ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ u,
      (ice < u → 1 - albedo x u = af) ∧ (u < ice → 1 - albedo x u = ai)

/-! ## B. The temperature equation and ice line -/

/-- For temperature $T(x,t)$, the meridional flux factor before multiplication by the
constant diffusivity is $F(t,x)=(1-x^2)\partial_x T(x,t)$. -/
noncomputable def flux (T : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 - x ^ 2) * deriv (fun y ↦ T y t) x

/-- **One-dimensional diffusive Budyko–Sellers energy-balance model.** For a `Model` with
insolation profile $s$ and albedo $\alpha$, let $x=\sin\varphi$ denote sine latitude and
$T(x,t)$ the zonal mean temperature. At each $t>0$ the flux factor $F=(1-x^2)\partial_x T$
tends to zero as $x\to-1^+$ and as $x\to 1^-$. For $x\in(-1,1)$ the partial derivatives of
$T$ in space and time and the spatial derivative of $F$ exist, and

$$C\partial_t T=\partial_x(D F)+Q s(x)(1-\alpha(x,T))-(A+B T).$$

Source: G. R. North, *Theory of energy-balance climate models*, J. Atmos. Sci. 32(11) (1975),
2033–2043, [DOI](https://doi.org/10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2)
(not read; unverified).

Source: G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017),
Sections 5.5 and 7.1, [DOI](https://doi.org/10.1002/9783527698844) (not read; unverified). -/
def solves (m : Model) (T : ℝ → ℝ → ℝ) : Prop := ∀ t > 0,
  Tendsto (flux T t) (𝓝[>] (-1)) (𝓝 0) ∧ Tendsto (flux T t) (𝓝[<] 1) (𝓝 0) ∧
  ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (fun y ↦ T y t) x ∧
    DifferentiableAt ℝ (T x) t ∧ DifferentiableAt ℝ (flux T t) x ∧
    m.C * deriv (T x) t = deriv (fun y ↦ m.D * flux T t y) x +
      m.Q * m.sun x * (1 - m.albedo x (T x t)) - (m.A + m.B * T x t)

/-- An ice line of a profile $u$ occurs at $0<s<1$ with $u(s)$ equal to the ice temperature.
On $[-1,1]$ the profile is strictly warmer for $|x|<s$ and strictly colder for $|x|>s$. -/
def iceLine (m : Model) (u : ℝ → ℝ) (s : ℝ) : Prop :=
  s ∈ Ioo (0 : ℝ) 1 ∧ u s = m.ice ∧
    ∀ x ∈ Icc (-1 : ℝ) 1, (|x| < s → m.ice < u x) ∧ (s < |x| → u x < m.ice)

/-! ## C. Symmetric temperature profiles -/

/-- At any positive time a solution has zero one-sided polar flux limits and the interior
balance with diffusion term $D\partial_x F$. If that time slice is even on $[-1,1]$, its
equatorial derivative vanishes and every ice line $s$ is unique with $T(-s,t)$ also equal
to the ice temperature. Existence of an ice line is not assumed.

Source: [The Mathlib Community, *Mathlib* (deriv_const_mul, Filter.EventuallyEq.deriv_eq
and deriv_comp_neg)][mathlib-v4-36-0]. -/
lemma rules (m : Model) (T : ℝ → ℝ → ℝ) (h : solves m T) (t : ℝ) (ht : 0 < t) :
    Tendsto (flux T t) (𝓝[>] (-1)) (𝓝 0) ∧ Tendsto (flux T t) (𝓝[<] 1) (𝓝 0) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, m.C * deriv (T x) t = m.D * deriv (flux T t) x +
      m.Q * m.sun x * (1 - m.albedo x (T x t)) - (m.A + m.B * T x t)) ∧
    ((∀ x ∈ Icc (-1 : ℝ) 1, T (-x) t = T x t) → deriv (fun y ↦ T y t) 0 = 0 ∧
      ∀ s, iceLine m (fun y ↦ T y t) s → T (-s) t = m.ice ∧
        ∀ r, iceLine m (fun y ↦ T y t) r → r = s) := by
  obtain ⟨hsouth, hnorth, interior⟩ := h t ht
  refine ⟨hsouth, hnorth, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, _, hf, heq⟩ := interior x hx
    rw [heq, deriv_const_mul _ hf]
  intro heven
  have localEq : (fun x ↦ T (-x) t) =ᶠ[𝓝 (0 : ℝ)] (fun x ↦ T x t) := by
    filter_upwards [Icc_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0) zero_lt_one] with x hx
    exact heven x hx
  refine ⟨eq_zero_of_neg_eq ?_, ?_⟩
  · simpa only [neg_zero] using
      (deriv_comp_neg (fun y ↦ T y t) 0).symm.trans localEq.deriv_eq
  intro s hs
  have bounds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : r ∈ Icc (-1 : ℝ) 1 :=
    ⟨(neg_one_lt_zero.trans hr.1).le, hr.2.le⟩
  refine ⟨(heven s (bounds hs.1)).trans hs.2.1, ?_⟩
  intro r hr
  have hside := hs.2.2 r (bounds hr.1)
  rw [abs_of_pos hr.1.1, hr.2.1] at hside
  exact le_antisymm (le_of_not_gt fun hlt ↦ lt_irrefl _ (hside.2 hlt))
    (le_of_not_gt fun hlt ↦ lt_irrefl _ (hside.1 hlt))

end LatitudeBalance
