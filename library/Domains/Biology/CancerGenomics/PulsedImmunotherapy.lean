/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.ImpulsiveLinear

/-!
# Tumour–immune model with pulsed CTL infusion

Cytotoxic T lymphocytes (CTLs), at concentration `x` at the tumour site, attack a tumour of `y`
cells. Between treatments

  `x' = s + ρ x y / (α + y) - c₁ x y - d₁ x`, `y' = r y (1 - b y) - c₂ x y`,

and at every treatment time `n τ` a dose `μ₁` of CTLs is infused: `x(nτ⁺) = x(nτ) + μ₁` and
`y(nτ⁺) = y(nτ)`. Without tumour cells the CTL level solves `x' = s - d₁ x` with the same doses.
This file gives the periodic solution of that subsystem and proves that it attracts every solution.

## Main definitions

* `Params`: the parameters of the model, all positive.
* `Params.IsSolution`, `Params.IsTumourFreeSolution`: solutions of the model and of its tumour-free
  subsystem.
* `Params.tumourFreeCTL`: the periodic CTL level `x*` without tumour cells.

## Main results

* `Params.tumourFreeCTL_globally_attracting`: `x*` is a positive `τ`-periodic solution of the
  subsystem, every solution `x` of the subsystem satisfies `x(t) - x*(t) → 0` as `t → ∞`, and
  `(x*, 0)` is a solution of the model.

## Implementation notes

* A solution is a function on `ℝ` of which only the values on `[0, ∞)` matter. Its value at a
  treatment time is the one just before the dose.
* The treatment times are `n τ` for every natural number `n`, zero included. A CTL level that starts
  from `x₀` with no dose at time `0` agrees for `t > 0` with the solution that has `x 0 = x₀ - μ₁`.
* `toIocMod p.τ_pos 0 t` is the time since the last multiple of `τ` before `t`: the number in
  `(0, τ]` that differs from `t` by a multiple of `τ`.

## References

* L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment Regimens
  with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in Medicine
  (2016) 6260474, Section 2.1, systems (2)–(3), Eqs. (4)–(6), Lemma 1,
  <https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848.
-/

@[expose] public section

open Filter Set Topology
open MathlibExt.Analysis.ODE

namespace Domains.Biology.CancerGenomics.PulsedImmunotherapy

/-- **Parameters of the tumour–immune model with pulsed CTL infusion.** Ten positive real numbers:
the normal rate $s$ of flow of cytotoxic T lymphocytes (CTLs) into the tumour site, the maximum CTL
recruitment rate $\rho$, the steepness coefficient $\alpha$ of recruitment, the CTL death rate $c_1$
due to interaction with tumour cells, the natural death rate $d_1$ of CTLs, the tumour growth rate
$r$, the reciprocal $b$ of the tumour carrying capacity, the rate $c_2$ at which CTLs kill tumour
cells, the dose $\mu_1$ of CTLs infused at each treatment and the treatment period $\tau$.

Source: L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment
Regimens with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in
Medicine (2016) 6260474, Section 2.1, systems (2)–(3), Eqs. (4)–(6), Lemma 1,
<https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848. -/
structure Params where
  /-- The normal rate of flow of CTLs into the tumour site. -/
  s : ℝ
  /-- The maximum CTL recruitment rate. -/
  ρ : ℝ
  /-- The steepness coefficient of CTL recruitment. -/
  α : ℝ
  /-- The CTL death rate due to interaction with tumour cells. -/
  c₁ : ℝ
  /-- The natural death rate of CTLs. -/
  d₁ : ℝ
  /-- The tumour growth rate. -/
  r : ℝ
  /-- The reciprocal of the tumour carrying capacity. -/
  b : ℝ
  /-- The rate at which CTLs kill tumour cells. -/
  c₂ : ℝ
  /-- The dose of CTLs infused at each treatment. -/
  μ₁ : ℝ
  /-- The treatment period. -/
  τ : ℝ
  /-- The rate of flow of CTLs is positive. -/
  s_pos : 0 < s
  /-- The recruitment rate is positive. -/
  ρ_pos : 0 < ρ
  /-- The steepness coefficient is positive. -/
  α_pos : 0 < α
  /-- The CTL death rate due to tumour cells is positive. -/
  c₁_pos : 0 < c₁
  /-- The natural death rate of CTLs is positive. -/
  d₁_pos : 0 < d₁
  /-- The tumour growth rate is positive. -/
  r_pos : 0 < r
  /-- The reciprocal of the carrying capacity is positive. -/
  b_pos : 0 < b
  /-- The kill rate is positive. -/
  c₂_pos : 0 < c₂
  /-- The dose is positive. -/
  μ₁_pos : 0 < μ₁
  /-- The treatment period is positive. -/
  τ_pos : 0 < τ

namespace Params

/-- **Solution of the tumour–immune model with pulsed CTL infusion.** Let $s$, $\rho$, $\alpha$,
$c_1$, $d_1$, $r$, $b$, $c_2$, $\mu_1$ and $\tau$ be positive real numbers, in this order: the
normal rate of flow of cytotoxic T lymphocytes (CTLs) into the tumour site, the maximum CTL
recruitment rate, the steepness coefficient of recruitment, the CTL death rate due to interaction
with tumour cells, the natural death rate of CTLs, the tumour growth rate, the reciprocal of the
tumour carrying capacity, the rate at which CTLs kill tumour cells, the dose of CTLs infused at each
treatment and the treatment period. Functions $x, y : \mathbb{R} \to \mathbb{R}$, the concentration
of CTLs at the tumour site and the number of tumour cells, solve the model on $[0, \infty)$ when,
for every natural number $n$, zero included:

* for $n\tau < t < (n + 1)\tau$,

    $$x'(t) = s + \frac{\rho x(t) y(t)}{\alpha + y(t)} - c_1 x(t) y(t) - d_1 x(t),$$

    $$y'(t) = r y(t) (1 - b y(t)) - c_2 x(t) y(t);$$

* at the treatment time $n\tau$ the right limits of $x$ and $y$ are
  $x(n\tau^+) = x(n\tau) + \mu_1$ and $y(n\tau^+) = y(n\tau)$;
* $x$ and $y$ are left-continuous at $(n + 1)\tau$.

So $x(n\tau)$ and $y(n\tau)$ are the values just before the dose. The signs of $x$ and $y$ are not
restricted, and the quotient is $0$ where $\alpha + y(t) = 0$.

Source: L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment
Regimens with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in
Medicine (2016) 6260474, Section 2.1, systems (2)–(3), Eqs. (4)–(6), Lemma 1,
<https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848. -/
structure IsSolution (p : Params) (x y : ℝ → ℝ) : Prop where
  /-- The CTL equation between treatments. -/
  hasDerivAt_ctl : ∀ n : ℕ, ∀ t ∈ Ioo (n * p.τ) ((n + 1) * p.τ),
    HasDerivAt x (p.s + p.ρ * x t * y t / (p.α + y t) - p.c₁ * x t * y t - p.d₁ * x t) t
  /-- The tumour equation between treatments. -/
  hasDerivAt_tumour : ∀ n : ℕ, ∀ t ∈ Ioo (n * p.τ) ((n + 1) * p.τ),
    HasDerivAt y (p.r * y t * (1 - p.b * y t) - p.c₂ * x t * y t) t
  /-- Each treatment raises the CTL level by the dose. -/
  tendsto_ctl : ∀ n : ℕ, Tendsto x (𝓝[>] (n * p.τ)) (𝓝 (x (n * p.τ) + p.μ₁))
  /-- A treatment leaves the number of tumour cells unchanged. -/
  tendsto_tumour : ∀ n : ℕ, Tendsto y (𝓝[>] (n * p.τ)) (𝓝 (y (n * p.τ)))
  /-- The CTL level is left-continuous at the treatment times after time zero. -/
  leftContinuous_ctl : ∀ n : ℕ, ContinuousWithinAt x (Iic ((n + 1) * p.τ)) ((n + 1) * p.τ)
  /-- The number of tumour cells is left-continuous at the treatment times after time zero. -/
  leftContinuous_tumour : ∀ n : ℕ, ContinuousWithinAt y (Iic ((n + 1) * p.τ)) ((n + 1) * p.τ)

/-- **Solution of the tumour-free subsystem.** In the tumour–immune model with pulsed CTL infusion,
let $s > 0$ be the normal rate of flow of cytotoxic T lymphocytes (CTLs) into the tumour site,
$d_1 > 0$ the natural death rate of CTLs, $\mu_1 > 0$ the dose of CTLs infused at each treatment and
$\tau > 0$ the treatment period. A function $x : \mathbb{R} \to \mathbb{R}$, the concentration of
CTLs when there are no tumour cells, solves the subsystem on $[0, \infty)$ when, for every natural
number $n$, zero included:

* $x'(t) = s - d_1 x(t)$ for $n\tau < t < (n + 1)\tau$;
* the right limit of $x$ at the treatment time $n\tau$ is $x(n\tau^+) = x(n\tau) + \mu_1$;
* $x$ is left-continuous at $(n + 1)\tau$.

So $x(n\tau)$ is the level just before the dose. The sign of $x$ is not restricted.

Source: L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment
Regimens with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in
Medicine (2016) 6260474, Section 2.1, systems (2)–(3), Eqs. (4)–(6), Lemma 1,
<https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848. -/
structure IsTumourFreeSolution (p : Params) (x : ℝ → ℝ) : Prop where
  /-- The CTL equation between treatments, without tumour cells. -/
  hasDerivAt : ∀ n : ℕ, ∀ t ∈ Ioo (n * p.τ) ((n + 1) * p.τ), HasDerivAt x (p.s - p.d₁ * x t) t
  /-- Each treatment raises the CTL level by the dose. -/
  tendsto : ∀ n : ℕ, Tendsto x (𝓝[>] (n * p.τ)) (𝓝 (x (n * p.τ) + p.μ₁))
  /-- The CTL level is left-continuous at the treatment times after time zero. -/
  leftContinuous : ∀ n : ℕ, ContinuousWithinAt x (Iic ((n + 1) * p.τ)) ((n + 1) * p.τ)

/-- **Tumour-free periodic CTL level.** In the tumour–immune model with pulsed CTL infusion, let
$s > 0$ be the normal rate of flow of cytotoxic T lymphocytes (CTLs) into the tumour site, $d_1 > 0$
the natural death rate of CTLs, $\mu_1 > 0$ the dose of CTLs infused at each treatment and
$\tau > 0$ the treatment period. For every real $t$, with $n$ the integer such that
$n\tau < t \le (n + 1)\tau$,

$$x^*(t) = \frac{s}{d_1} + \frac{\mu_1}{1 - e^{-d_1\tau}}\, e^{-d_1 (t - n\tau)}.$$

Source: L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment
Regimens with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in
Medicine (2016) 6260474, Section 2.1, systems (2)–(3), Eqs. (4)–(6), Lemma 1,
<https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848. -/
noncomputable def tumourFreeCTL (p : Params) (t : ℝ) : ℝ :=
  p.s / p.d₁ + p.μ₁ / (1 - Real.exp (-p.d₁ * p.τ)) * Real.exp (-p.d₁ * toIocMod p.τ_pos 0 t)

variable {p : Params}

private theorem one_sub_exp_pos : 0 < 1 - Real.exp (-p.d₁ * p.τ) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith [mul_pos p.d₁_pos p.τ_pos]))

private theorem tumourFreeCTL_eq {k : ℤ} {t : ℝ} (ht : t ∈ Ioc (k * p.τ) ((k + 1) * p.τ)) :
    p.tumourFreeCTL t = p.s / p.d₁ +
      p.μ₁ / (1 - Real.exp (-p.d₁ * p.τ)) * Real.exp (-p.d₁ * (t - k * p.τ)) := by
  have h : toIocMod p.τ_pos 0 t = t - k * p.τ :=
    (toIocMod_eq_iff p.τ_pos).2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, k, by simp⟩
  rw [tumourFreeCTL, h]

-- The dose makes up for the decay over one period.
private theorem tumourFreeCTL_add_dose (k : ℤ) : p.tumourFreeCTL (k * p.τ) + p.μ₁ =
    p.s / p.d₁ + p.μ₁ / (1 - Real.exp (-p.d₁ * p.τ)) := by
  have h := div_mul_cancel₀ p.μ₁ (one_sub_exp_pos (p := p)).ne'
  have hk : (k : ℝ) * p.τ - (k - 1 : ℤ) * p.τ = p.τ := by push_cast; ring
  rw [tumourFreeCTL_eq (k := k - 1) (by push_cast; constructor <;> linarith [p.τ_pos]), hk]
  linarith

private theorem isTumourFreeSolution_tumourFreeCTL :
    p.IsTumourFreeSolution p.tumourFreeCTL := by
  set K := p.μ₁ / (1 - Real.exp (-p.d₁ * p.τ)) with hK
  let F (n : ℕ) (t : ℝ) : ℝ := p.s / p.d₁ + K * Real.exp (-p.d₁ * (t - n * p.τ))
  have hF (n : ℕ) : Continuous (F n) := by fun_prop
  have heq (n : ℕ) : EqOn p.tumourFreeCTL (F n) (Ioc (n * p.τ) ((n + 1) * p.τ)) := fun t ht =>
    tumourFreeCTL_eq (k := n) (by exact_mod_cast ht)
  have hlt (n : ℕ) : (n : ℝ) * p.τ < (n + 1) * p.τ := by linarith [p.τ_pos]
  refine ⟨fun n t ht => ?_, fun n => ?_, fun n => ?_⟩
  · have hd : HasDerivAt (F n) (K * (Real.exp (-p.d₁ * (t - n * p.τ)) * (-p.d₁ * 1))) t :=
      (((((hasDerivAt_id t).sub_const _).const_mul _).exp).const_mul K).const_add _
    refine (hd.congr_of_eventuallyEq
      ((heq n).eventuallyEq_of_mem (Ioc_mem_nhds ht.1 ht.2))).congr_deriv ?_
    rw [heq n ⟨ht.1, ht.2.le⟩, mul_add, mul_div_cancel₀ _ p.d₁_pos.ne']
    ring
  · have h : p.tumourFreeCTL (n * p.τ) + p.μ₁ = F n (n * p.τ) := by
      simpa [F, hK] using tumourFreeCTL_add_dose (p := p) n
    rw [h]
    refine (((hF n).tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (hlt n)] with t ht using (heq n ht).symm
  · refine (hF n).continuousWithinAt.congr_of_eventuallyEq ?_ (heq n ⟨hlt n, le_rfl⟩)
    filter_upwards [Ioc_mem_nhdsLE (hlt n)] with t ht using heq n ht

-- The doses cancel in the difference of two solutions, which solves `e' = -d₁ e` without jumps.
private theorem IsTumourFreeSolution.tendsto_sub {x z : ℝ → ℝ} (hx : p.IsTumourFreeSolution x)
    (hz : p.IsTumourFreeSolution z) : Tendsto (fun t => x t - z t) atTop (𝓝 0) := by
  have h : ImpulsiveLinear.IsSolution 0 p.d₁ 0 p.τ (fun t => x t - z t) :=
    { pulsed :=
        { left := fun k => (hx.leftContinuous k).sub (hz.leftContinuous k)
          jump := fun k => by simpa using (hx.tendsto k).sub (hz.tendsto k) }
      hasDerivAt := fun k t ht =>
        ((hx.hasDerivAt k t ht).sub (hz.hasDerivAt k t ht)).congr_deriv (by ring) }
  simpa [ImpulsiveLinear.periodicSolution, ImpulsiveLinear.fixedPoint] using
    ImpulsiveLinear.tendsto_sub_periodicSolution p.d₁_pos p.τ_pos le_rfl zero_le_one h

private theorem IsTumourFreeSolution.isSolution_zero {x : ℝ → ℝ} (hx : p.IsTumourFreeSolution x) :
    p.IsSolution x 0 where
  hasDerivAt_ctl n t ht := by simpa using hx.hasDerivAt n t ht
  hasDerivAt_tumour n t _ := by simp
  tendsto_ctl := hx.tendsto
  tendsto_tumour _ := tendsto_const_nhds
  leftContinuous_ctl := hx.leftContinuous
  leftContinuous_tumour _ := continuousWithinAt_const

/-- **Attracting tumour-free periodic CTL solution.** In the tumour–immune model with pulsed CTL
infusion, let $s$ be the normal rate of flow of cytotoxic T lymphocytes (CTLs) into the tumour site,
$d_1$ the natural death rate of CTLs, $\mu_1$ the dose of CTLs infused at every treatment time
$n\tau$, $n \in \mathbb{N}$, and $\tau$ the treatment period; all parameters of the model are
positive. Put $x^*(0^+) = \frac{s}{d_1} + \frac{\mu_1}{1 - e^{-d_1\tau}}$, and let $x^*$ be the
$\tau$-periodic function given, for $n \in \mathbb{N}$ and $n\tau < t \le (n + 1)\tau$, by

$$x^*(t) = \frac{s}{d_1} + \left(x^*(0^+) - \frac{s}{d_1}\right) e^{-d_1 (t - n\tau)}.$$

Its right limit at $0$ is $x^*(0^+)$. It is positive, and it solves the tumour-free subsystem
$x' = s - d_1 x$, $x(n\tau^+) = x(n\tau) + \mu_1$. It is globally attracting: every solution $x$ of
the subsystem, whatever its initial value, satisfies $x(t) - x^*(t) \to 0$ as $t \to \infty$. The
full model has the solution $(x^*, 0)$, which is periodic and has no tumour cells.

Source: L. Pang, L. Shen, Z. Zhao, "Mathematical Modelling and Analysis of the Tumor Treatment
Regimens with Pulsed Immunotherapy and Chemotherapy", Computational and Mathematical Methods in
Medicine (2016) 6260474, Section 2.1, systems (2)–(3), Eqs. (4)–(6), Lemma 1,
<https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848. -/
theorem tumourFreeCTL_globally_attracting (p : Params) :
    let x₀ := p.s / p.d₁ + p.μ₁ / (1 - Real.exp (-p.d₁ * p.τ))
    (∀ n : ℕ, ∀ t ∈ Ioc (n * p.τ) ((n + 1) * p.τ), p.tumourFreeCTL t =
        p.s / p.d₁ + (x₀ - p.s / p.d₁) * Real.exp (-p.d₁ * (t - n * p.τ))) ∧
      Tendsto p.tumourFreeCTL (𝓝[>] 0) (𝓝 x₀) ∧
      (∀ t, 0 < p.tumourFreeCTL t) ∧
      Function.Periodic p.tumourFreeCTL p.τ ∧
      p.IsTumourFreeSolution p.tumourFreeCTL ∧
      (∀ x, p.IsTumourFreeSolution x → Tendsto (fun t => x t - p.tumourFreeCTL t) atTop (𝓝 0)) ∧
      p.IsSolution p.tumourFreeCTL 0 := by
  intro x₀
  have hsol := isTumourFreeSolution_tumourFreeCTL (p := p)
  refine ⟨fun n t ht => ?_, ?_, fun t => ?_, fun t => ?_, hsol, fun x hx => hx.tendsto_sub hsol,
    hsol.isSolution_zero⟩
  · rw [tumourFreeCTL_eq (k := n) (by exact_mod_cast ht), add_sub_cancel_left, Int.cast_natCast]
  · have h : p.tumourFreeCTL 0 + p.μ₁ = x₀ := by
      simpa [x₀] using tumourFreeCTL_add_dose (p := p) 0
    simpa [h] using hsol.tendsto 0
  · have := p.s_pos
    have := p.d₁_pos
    have := p.μ₁_pos
    have := one_sub_exp_pos (p := p)
    unfold tumourFreeCTL
    positivity
  · rw [tumourFreeCTL, tumourFreeCTL, toIocMod_add_right]

end Params

end Domains.Biology.CancerGenomics.PulsedImmunotherapy
