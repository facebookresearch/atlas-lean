/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The Michaelis–Menten Selkov system

The Michaelis–Menten Selkov system of glycolysis, for parameters $\gamma > 1$, $\alpha, \beta > 0$
and $0 < \nu < 1$: its steady state, the stability of the steady state, and the escape of its
solutions to large substrate and small product concentrations.

## Main results

* The unique steady state with positive coordinates is
  $\big(\frac{1 + \beta\nu}{1 - \nu}, 1\big)$.
* If $\gamma \le \frac{1 + \beta\nu}{1 - \nu}$, or if $\gamma > \frac{1 + \beta\nu}{1 - \nu}$ and
  $\alpha < \alpha_0 = \frac{(1 - \nu)^2}{\gamma(1 - \nu) - (1 + \beta\nu)}$, the Jacobian at the
  steady state is Hurwitz and the solutions on $[0, \infty)$ starting near the steady state
  converge to it exponentially; if $\gamma > \frac{1 + \beta\nu}{1 - \nu}$ and $\alpha > \alpha_0$,
  the Jacobian has an eigenvalue with positive real part.
* There is $\varepsilon > 0$, depending only on $\alpha$ and $\gamma$, such that every solution on
  $[0, \infty)$ with $x(0) > \varepsilon^{-1}$, $y(0) > 0$ and
  $x(0)\, y(0)^{\gamma - 1} < \varepsilon$ satisfies $x(\tau) = \tau(1 + o(1))$ and
  $y(\tau) = y_1 e^{-\alpha\tau}(1 + o(1))$ for some $y_1 > 0$.
-/

public section

open Filter Topology Set Matrix
open MathlibExt.Analysis.ODE (IsForwardSolution)

namespace Domains.Biology.Dynamics.MichaelisMentenSelkov

-- The basic Selkov system, the limit `ν → 0`, has its field and solution notions in
-- `WantedExt.Biology.SelkovUnboundedOscillationsWanted`, a `WantedExt` module, which a `Domains`
-- module may not import; the field here also differs from it by the saturation term. Solutions are
-- main's forward solutions, `MathlibExt.Analysis.ODE.IsForwardSolution`.

/-- **Parameters of the Michaelis–Menten Selkov system.** The parameters are real numbers
$\gamma > 1$, $\alpha > 0$, $\beta > 0$ and $\nu$ with $0 < \nu < 1$.

Building their ranges into the type is introduced here.

Source: as defined on the repository page
[Late-time asymptotics of the Michaelis–Menten Selkov system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/enzyme-kinetics/selkov-glycolytic-oscillator/late-time-asymptotics-of-the-michaelis-menten-selkov-system.md),
which credits [P. Brechmann and A. D. Rendall, *Unbounded solutions of models for glycolysis*
(Eqs. (7)–(8), Theorem 3, Lemmas 5–9 and Theorem 4)][brechmann2021unbounded] (not read;
unverified). -/
structure Parameters where
  /-- The exponent $\gamma$. -/
  γ : ℝ
  /-- The rate $\alpha$. -/
  α : ℝ
  /-- The constant $\beta$. -/
  β : ℝ
  /-- The constant $\nu$. -/
  ν : ℝ
  /-- The exponent exceeds $1$. -/
  one_lt_γ : 1 < γ
  /-- The rate is positive. -/
  α_pos : 0 < α
  /-- The constant $\beta$ is positive. -/
  β_pos : 0 < β
  /-- The constant $\nu$ is positive. -/
  ν_pos : 0 < ν
  /-- The constant $\nu$ is below $1$. -/
  ν_lt_one : ν < 1

namespace Parameters

variable (p : Parameters)

-- The reaction term `x y^γ / (1 + ν y^γ (β + x))`.
@[nolint docBlame]
noncomputable def rate (x y : ℝ) : ℝ := x * y ^ p.γ / (1 + p.ν * y ^ p.γ * (p.β + x))

/-- **Vector field of the Michaelis–Menten Selkov system.** For parameters $\gamma > 1$,
$\alpha, \beta > 0$ and $0 < \nu < 1$, the field at a state $(x, y)$ is

$$\Big(1 - \frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)},\
\alpha\Big[\frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)} - y\Big]\Big).$$

Taking states as vectors of $\mathbb R^2$ with coordinates $x$ and $y$, $y^{\gamma}$ as the real
power, and the quotient as $0$ where its denominator vanishes, which happens only outside the
positive quadrant, is introduced here.

Source: as defined on the repository page
[Late-time asymptotics of the Michaelis–Menten Selkov system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/enzyme-kinetics/selkov-glycolytic-oscillator/late-time-asymptotics-of-the-michaelis-menten-selkov-system.md),
which credits [P. Brechmann and A. D. Rendall, *Unbounded solutions of models for glycolysis*
(Eqs. (7)–(8), Theorem 3, Lemmas 5–9 and Theorem 4)][brechmann2021unbounded] (not read;
unverified). -/
noncomputable def field (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 - p.rate (z 0) (z 1), p.α * (p.rate (z 0) (z 1) - z 1)]

-- The substrate coordinate `(1 + β ν) / (1 - ν)` of the steady state.
@[nolint docBlame]
noncomputable def steadyX : ℝ := (1 + p.β * p.ν) / (1 - p.ν)

-- The steady state `((1 + β ν) / (1 - ν), 1)`.
@[nolint docBlame]
noncomputable def steadyState : Fin 2 → ℝ := ![p.steadyX, 1]

-- The Jacobian matrix of the field at the steady state.
@[nolint docBlame]
noncomputable def jacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-((1 - p.ν) / p.steadyX), -(p.γ / p.steadyX);
    p.α * ((1 - p.ν) / p.steadyX), p.α * (p.γ / p.steadyX - 1)]

theorem rate_def (x y : ℝ) : p.rate x y = x * y ^ p.γ / (1 + p.ν * y ^ p.γ * (p.β + x)) := by
  rw [rate]

theorem field_def (z : Fin 2 → ℝ) :
    p.field z = ![1 - p.rate (z 0) (z 1), p.α * (p.rate (z 0) (z 1) - z 1)] := by
  rw [field]

theorem steadyX_def : p.steadyX = (1 + p.β * p.ν) / (1 - p.ν) := by
  rw [steadyX]

theorem steadyState_def : p.steadyState = ![p.steadyX, 1] := by
  rw [steadyState]

theorem jacobian_def :
    p.jacobian = !![-((1 - p.ν) / p.steadyX), -(p.γ / p.steadyX);
      p.α * ((1 - p.ν) / p.steadyX), p.α * (p.γ / p.steadyX - 1)] := by
  rw [jacobian]

@[simp]
theorem field_zero (z : Fin 2 → ℝ) : p.field z 0 = 1 - p.rate (z 0) (z 1) := by
  simp [field_def]

@[simp]
theorem field_one (z : Fin 2 → ℝ) : p.field z 1 = p.α * (p.rate (z 0) (z 1) - z 1) := by
  simp [field_def]

theorem steadyX_pos : 0 < p.steadyX := by
  rw [steadyX_def]
  have := p.β_pos
  have := p.ν_pos
  have : 0 < 1 - p.ν := by linarith [p.ν_lt_one]
  positivity

-- The steady state solves `x = 1 + ν (β + x)`.
theorem one_add_mul_steadyX : 1 + p.ν * (p.β + p.steadyX) = p.steadyX := by
  have h : 1 - p.ν ≠ 0 := by linarith [p.ν_lt_one]
  rw [steadyX_def]
  field_simp
  ring

/-! ### The steady state -/

/-- **Steady state of the Michaelis–Menten Selkov system.** For parameters $\gamma > 1$,
$\alpha, \beta > 0$ and $0 < \nu < 1$, the unique steady state with positive coordinates of the
field

$$\Big(1 - \frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)},\
\alpha\Big[\frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)} - y\Big]\Big)$$

is $\big(\frac{1 + \beta\nu}{1 - \nu}, 1\big)$: a state $(x, y)$ with $x, y > 0$ is a zero of the
field exactly when $x = \frac{1 + \beta\nu}{1 - \nu}$ and $y = 1$.

Source: as stated on the repository page
[Late-time asymptotics of the Michaelis–Menten Selkov system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/enzyme-kinetics/selkov-glycolytic-oscillator/late-time-asymptotics-of-the-michaelis-menten-selkov-system.md),
which credits [P. Brechmann and A. D. Rendall, *Unbounded solutions of models for glycolysis*
(Eqs. (7)–(8), Theorem 3, Lemmas 5–9 and Theorem 4)][brechmann2021unbounded] (not read;
unverified). -/
theorem field_eq_zero_iff (z : Fin 2 → ℝ) (hx : 0 < z 0) (hy : 0 < z 1) :
    p.field z = 0 ↔ z = ![(1 + p.β * p.ν) / (1 - p.ν), 1] := by
  have hν1 : 1 - p.ν ≠ 0 := by linarith [p.ν_lt_one]
  have hβ := p.β_pos
  have hν := p.ν_pos
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [field_zero, field_one, Pi.zero_apply] at h0 h1
    have hr : p.rate (z 0) (z 1) = 1 := by linarith
    have hz1 : z 1 = 1 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h p.α_pos.ne'
      · linarith
    rw [rate_def, hz1, Real.one_rpow, mul_one, mul_one] at hr
    have hD : 0 < 1 + p.ν * (p.β + z 0) := by positivity
    rw [div_eq_one_iff_eq hD.ne'] at hr
    have hz0 : z 0 = (1 + p.β * p.ν) / (1 - p.ν) := by
      rw [eq_div_iff hν1]
      linarith
    funext i
    fin_cases i
    · simpa using hz0
    · simpa using hz1
  · rintro rfl
    have hD : 1 + p.ν * (p.β + (1 + p.β * p.ν) / (1 - p.ν)) = (1 + p.β * p.ν) / (1 - p.ν) := by
      field_simp
      ring
    have hpos : 0 < (1 + p.β * p.ν) / (1 - p.ν) := by
      have : 0 < 1 - p.ν := by linarith [p.ν_lt_one]
      positivity
    have hr : p.rate ((1 + p.β * p.ν) / (1 - p.ν)) 1 = 1 := by
      rw [rate_def, Real.one_rpow, mul_one, mul_one, hD, div_self hpos.ne']
    funext i
    fin_cases i
    · simp [hr]
    · simp [hr]

/-! ### The Jacobian at the steady state -/

theorem field_steadyState : p.field p.steadyState = 0 := by
  have h := (p.field_eq_zero_iff ![(1 + p.β * p.ν) / (1 - p.ν), 1]
    (by simpa [← steadyX_def] using p.steadyX_pos) (by simp)).2 rfl
  rwa [← steadyX_def, ← steadyState_def] at h

theorem hasFDerivAt_field :
    HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin' p.jacobian))
      p.steadyState := by
  set s := p.steadyState with hs
  have hs0 : s 0 = p.steadyX := by simp [hs, steadyState_def]
  have hs1 : s 1 = 1 := by simp [hs, steadyState_def]
  have hX : HasFDerivAt (fun z : Fin 2 → ℝ => z 0) (ContinuousLinearMap.proj 0) s :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 s
  have hY : HasFDerivAt (fun z : Fin 2 → ℝ => z 1) (ContinuousLinearMap.proj 1) s :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 s
  have hYg := hY.rpow_const (p := p.γ) (Or.inl (by rw [hs1]; exact one_ne_zero))
  have hN := hX.mul hYg
  have hD := ((hYg.const_mul p.ν).mul (hX.const_add p.β)).const_add 1
  have hDs : 1 + p.ν * s 1 ^ p.γ * (p.β + s 0) = p.steadyX := by
    rw [hs1, hs0, Real.one_rpow, mul_one, p.one_add_mul_steadyX]
  have hxs := p.steadyX_pos
  have hInv := (hasDerivAt_inv (x := 1 + p.ν * s 1 ^ p.γ * (p.β + s 0))
    (by rw [hDs]; exact hxs.ne')).comp_hasFDerivAt s hD
  have hR := (hN.mul hInv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
    simp only [rate_def, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv] :
    (fun z : Fin 2 → ℝ => p.rate (z 0) (z 1)) =ᶠ[𝓝 s] _)
  -- The derivative of the reaction term at the steady state.
  have hR' : HasFDerivAt (fun z : Fin 2 → ℝ => p.rate (z 0) (z 1))
      (((1 - p.ν) / p.steadyX) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        (p.γ / p.steadyX) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) s := by
    refine hR.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hs0, hs1, p.one_add_mul_steadyX]
    field_simp
    linear_combination (-(p.γ * v 1)) * p.one_add_mul_steadyX
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((hR'.const_sub 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    · simp
    · simp [jacobian_def, dotProduct, Fin.sum_univ_two]
      ring
  · refine (((hR'.sub hY).const_mul p.α).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    · simp
    · simp [jacobian_def, dotProduct, Fin.sum_univ_two]
      ring

theorem trace_jacobian :
    p.jacobian.trace = -((1 - p.ν) / p.steadyX) + p.α * (p.γ / p.steadyX - 1) := by
  rw [jacobian_def, Matrix.trace_fin_two]
  simp

theorem det_jacobian : p.jacobian.det = p.α * ((1 - p.ν) / p.steadyX) := by
  have := p.steadyX_pos.ne'
  rw [jacobian_def, Matrix.det_fin_two]
  simp
  field_simp
  ring

/-! ### Stability of the steady state -/

/-- **Stability of the steady state of the Michaelis–Menten Selkov system.** For parameters
$\gamma > 1$, $\alpha, \beta > 0$ and $0 < \nu < 1$, let $x^\ast = \frac{1 + \beta\nu}{1 - \nu}$, so
that $(x^\ast, 1)$ is the steady state of the field

$$\Big(1 - \frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)},\
\alpha\Big[\frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)} - y\Big]\Big),$$

and let $J$ be the Jacobian matrix of the field at $(x^\ast, 1)$. If $\gamma \le x^\ast$, or if
$\gamma > x^\ast$ and

$$\alpha < \alpha_0 = \frac{(1 - \nu)^2}{\gamma(1 - \nu) - (1 + \beta\nu)},$$

the steady state is stable: both eigenvalues of $J$ have negative real part, and there are
$\delta, C, a > 0$ such that every solution $z$ on $[0, \infty)$ with
$\|z(0) - (x^\ast, 1)\| < \delta$ satisfies
$\|z(\tau) - (x^\ast, 1)\| \le C e^{-a\tau} \|z(0) - (x^\ast, 1)\|$ for every $\tau \ge 0$, in the
maximum norm. If $\gamma > x^\ast$ and $\alpha > \alpha_0$, the steady state is unstable: $J$ has an
eigenvalue with positive real part.

Reading stability as this conclusion of the linearization and instability as an eigenvalue of $J$
with positive real part is introduced here.

Source: as stated on the repository page
[Late-time asymptotics of the Michaelis–Menten Selkov system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/enzyme-kinetics/selkov-glycolytic-oscillator/late-time-asymptotics-of-the-michaelis-menten-selkov-system.md),
which credits [P. Brechmann and A. D. Rendall, *Unbounded solutions of models for glycolysis*
(Eqs. (7)–(8), Theorem 3, Lemmas 5–9 and Theorem 4)][brechmann2021unbounded] (not read;
unverified). -/
theorem steadyState_stability :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) p.steadyState ∧
      ((p.γ ≤ (1 + p.β * p.ν) / (1 - p.ν) ∨ ((1 + p.β * p.ν) / (1 - p.ν) < p.γ ∧
          p.α < (1 - p.ν) ^ 2 / (p.γ * (1 - p.ν) - (1 + p.β * p.ν)))) →
        J.IsHurwitz ∧ ∃ δ C a : ℝ, 0 < δ ∧ 0 < C ∧ 0 < a ∧ ∀ z : ℝ → Fin 2 → ℝ,
          IsForwardSolution p.field z → ‖z 0 - p.steadyState‖ < δ → ∀ t, 0 ≤ t →
            ‖z t - p.steadyState‖ ≤ C * Real.exp (-(a * t)) * ‖z 0 - p.steadyState‖) ∧
      ((1 + p.β * p.ν) / (1 - p.ν) < p.γ →
        (1 - p.ν) ^ 2 / (p.γ * (1 - p.ν) - (1 + p.β * p.ν)) < p.α →
          ∃ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), 0 < μ.re) := by
  have hxs := p.steadyX_pos
  have hν1 : 0 < 1 - p.ν := by linarith [p.ν_lt_one]
  have hα := p.α_pos
  have hdet : 0 < p.jacobian.det := by
    rw [det_jacobian]
    positivity
  -- `α₀ = (1 - ν) / (γ - x*)` when `γ > x*`.
  have hα0 : ∀ h : p.steadyX < p.γ, (1 - p.ν) ^ 2 / (p.γ * (1 - p.ν) - (1 + p.β * p.ν)) =
      (1 - p.ν) / (p.γ - p.steadyX) := fun h => by
    have h1 : p.γ * (1 - p.ν) - (1 + p.β * p.ν) = (1 - p.ν) * (p.γ - p.steadyX) := by
      rw [steadyX_def]
      field_simp
    rw [h1]
    have : 0 < p.γ - p.steadyX := by linarith
    field_simp
  refine ⟨p.jacobian, p.hasFDerivAt_field, fun hstab => ?_, fun hγ hα' => ?_⟩
  · have htr : p.jacobian.trace < 0 := by
      rw [trace_jacobian]
      rw [← steadyX_def] at hstab
      rcases hstab with h | ⟨h, hlt⟩
      · have : p.γ / p.steadyX - 1 ≤ 0 := by
          rw [div_sub_one hxs.ne', div_nonpos_iff]
          right
          exact ⟨by linarith, hxs.le⟩
        have : 0 < (1 - p.ν) / p.steadyX := by positivity
        nlinarith
      · rw [hα0 h] at hlt
        have hg : 0 < p.γ - p.steadyX := by linarith
        rw [lt_div_iff₀ hg] at hlt
        have e : p.α * (p.γ / p.steadyX - 1) = p.α * (p.γ - p.steadyX) / p.steadyX := by
          field_simp
        rw [e, neg_add_lt_iff_lt_add, add_zero, div_lt_div_iff_of_pos_right hxs]
        exact hlt
    have hH : p.jacobian.IsHurwitz :=
      (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos _).2
        ⟨htr, hdet⟩
    refine ⟨hH, ?_⟩
    obtain ⟨δ, C, a, hδ, hC, ha, hdecay⟩ :=
      MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
        p.field_steadyState p.hasFDerivAt_field hH
    exact ⟨δ, C, a, hδ, hC, ha, fun z hz => hdecay z hz⟩
  · rw [← steadyX_def] at hγ
    rw [hα0 hγ] at hα'
    have hg : 0 < p.γ - p.steadyX := by linarith
    rw [div_lt_iff₀ hg] at hα'
    refine (MathlibExt.Biology.Dynamics.PlanarStability.exists_spectrum_re_pos_iff _).2
      (Or.inl ?_)
    rw [trace_jacobian]
    have e : p.α * (p.γ / p.steadyX - 1) = p.α * (p.γ - p.steadyX) / p.steadyX := by
      field_simp
    rw [e, lt_neg_add_iff_add_lt, add_zero, div_lt_div_iff_of_pos_right hxs]
    linarith

/-! ### Escape to large substrate and small product concentrations -/

variable {p}

-- At a state with `x, y > 0` the reaction term is nonnegative and at most `x y^(γ - 1) y`, since
-- its denominator `1 + ν y^γ (β + x)` is at least `1`.
private theorem rate_nonneg_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ p.rate x y ∧ p.rate x y ≤ x * y ^ (p.γ - 1) * y := by
  have hyg : 0 < y ^ p.γ := Real.rpow_pos_of_pos hy _
  have hβ := p.β_pos
  have hν := p.ν_pos
  have hD : 1 ≤ 1 + p.ν * y ^ p.γ * (p.β + x) := by
    have : 0 ≤ p.ν * y ^ p.γ * (p.β + x) := by positivity
    linarith
  have hsplit : x * y ^ (p.γ - 1) * y = x * y ^ p.γ := by
    rw [Real.rpow_sub_one hy.ne']
    field_simp
  rw [rate_def, hsplit]
  exact ⟨by positivity, div_le_self (by positivity) hD⟩

-- On the region `x > 1 / ε`, `y > 0`, `x y^(γ - 1) < ε`, with `ε ≤ 1 / 2` and
-- `ε (1 + (γ - 1) α) ≤ (γ - 1) α / 2`: `y < 1`, the reaction term lies in `[0, x y^(γ - 1) y]`,
-- and the derivative of `u = x y^(γ - 1)` along the system is at most `-(γ - 1) α u / 2`.
private theorem region_bounds {ε x y : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hεκ : ε * (1 + (p.γ - 1) * p.α) ≤ (p.γ - 1) * p.α / 2) (hx : 1 / ε < x) (hy : 0 < y)
    (hu : x * y ^ (p.γ - 1) < ε) :
    y < 1 ∧ 0 ≤ p.rate x y ∧ p.rate x y ≤ x * y ^ (p.γ - 1) * y ∧
      (1 - p.rate x y) * y ^ (p.γ - 1) +
          x * (p.α * (p.rate x y - y) * (p.γ - 1) * y ^ (p.γ - 1 - 1)) ≤
        -((p.γ - 1) * p.α / 2) * (x * y ^ (p.γ - 1)) := by
  have hγ1 : 0 < p.γ - 1 := by linarith [p.one_lt_γ]
  have hα := p.α_pos
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have hεx : 1 < ε * x := by rwa [div_lt_iff₀ hε, mul_comm] at hx
  have hY : 0 < y ^ (p.γ - 1) := Real.rpow_pos_of_pos hy _
  obtain ⟨hr0, hr1⟩ := p.rate_nonneg_le hx0 hy
  have hy1 : y < 1 := by
    by_contra hge
    have h1 : 1 ≤ y ^ (p.γ - 1) := Real.one_le_rpow (not_lt.1 hge) hγ1.le
    nlinarith
  refine ⟨hy1, hr0, hr1, ?_⟩
  set Y := y ^ (p.γ - 1) with hYdef
  set r := p.rate x y
  have hYy : y ^ (p.γ - 1 - 1) = Y / y := Real.rpow_sub_one hy.ne' _
  rw [hYy]
  have h1 : (1 - r) * Y ≤ Y := by nlinarith
  have h2 : Y < ε * (x * Y) := by nlinarith
  have hm : 0 ≤ x * p.α * (p.γ - 1) * (Y / y) := by positivity
  have h3 : x * (p.α * (r - y) * (p.γ - 1) * (Y / y)) ≤
      (p.γ - 1) * p.α * (x * Y) * (x * Y - 1) := by
    have e1 : x * (p.α * (r - y) * (p.γ - 1) * (Y / y)) =
        x * p.α * (p.γ - 1) * (Y / y) * (r - y) := by ring
    have e2 : (p.γ - 1) * p.α * (x * Y) * (x * Y - 1) =
        x * p.α * (p.γ - 1) * (Y / y) * (y * (x * Y - 1)) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hm
  have h4 : (p.γ - 1) * p.α * (x * Y) * (x * Y - 1) ≤ (p.γ - 1) * p.α * (x * Y) * (ε - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

-- The escape, along given coordinate paths `x` and `y`.
private theorem escape_of_hasDerivAt {x y : ℝ → ℝ}
    (hxd : ∀ t, 0 ≤ t → HasDerivAt x (1 - p.rate (x t) (y t)) t)
    (hyd : ∀ t, 0 ≤ t → HasDerivAt y (p.α * (p.rate (x t) (y t) - y t)) t)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hεκ : ε * (1 + (p.γ - 1) * p.α) ≤ (p.γ - 1) * p.α / 2)
    (hx0 : 1 / ε < x 0) (hy0 : 0 < y 0) (hu0 : x 0 * y 0 ^ (p.γ - 1) < ε) :
    Tendsto (fun t => x t / t) atTop (𝓝 1) ∧
      ∃ y₁ > 0, Tendsto (fun t => y t / (y₁ * Real.exp (-(p.α * t)))) atTop (𝓝 1) := by
  have hγ1 : 0 < p.γ - 1 := by linarith [p.one_lt_γ]
  have hα := p.α_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (p.γ - 1) * p.α / 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  set u0 := x 0 * y 0 ^ (p.γ - 1) with hu0def
  have hu0pos : 0 < u0 := mul_pos (lt_trans (by positivity) hx0) (Real.rpow_pos_of_pos hy0 _)
  have hcx : ContinuousOn x (Ici 0) := fun t ht => (hxd t ht).continuousAt.continuousWithinAt
  have hcy : ContinuousOn y (Ici 0) := fun t ht => (hyd t ht).continuousAt.continuousWithinAt
  have hcu : ContinuousOn (fun t => x t * y t ^ (p.γ - 1)) (Ici 0) :=
    hcx.mul (hcy.rpow_const fun t _ => Or.inr hγ1.le)
  -- The good region and the barriers that keep a solution in it.
  let G : ℝ → Prop := fun t => 1 / ε < x t ∧ 0 < y t ∧ x t * y t ^ (p.γ - 1) < ε
  have hexp : ∀ k t : ℝ, HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * t) * (k * 1)) t :=
    fun k t => ((hasDerivAt_id' t).const_mul k).exp
  have barrier : ∀ T, 0 ≤ T → (∀ s, 0 ≤ s → s < T → G s) →
      x 0 ≤ x T ∧ y 0 ≤ y T * Real.exp (p.α * T) ∧
        x T * y T ^ (p.γ - 1) * Real.exp (c * T) ≤ u0 := by
    intro T hT hG
    have hint : ∀ s ∈ interior (Icc (0 : ℝ) T), 0 ≤ s ∧ G s := fun s hs => by
      rw [interior_Icc] at hs
      exact ⟨hs.1.le, hG s hs.1.le hs.2⟩
    have hmem : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
    have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    refine ⟨?_, ?_, ?_⟩
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => 1 - p.rate (x s) (y s))
        (convex_Icc 0 T) (hcx.mono Icc_subset_Ici_self)
        (fun s hs => (hxd s (hint s hs).1).hasDerivWithinAt) (fun s hs => ?_) hmem0 hmem hT
      obtain ⟨-, hGx, hGy, hGu⟩ := hint s hs
      have := p.region_bounds hε hε1 hεκ hGx hGy hGu
      have : p.rate (x s) (y s) ≤ 1 := by nlinarith [this.2.2.1]
      linarith
    · have h := monotoneOn_of_hasDerivWithinAt_nonneg
        (f := fun s => y s * Real.exp (p.α * s))
        (f' := fun s => p.α * (p.rate (x s) (y s) - y s) * Real.exp (p.α * s) +
          y s * (Real.exp (p.α * s) * (p.α * 1)))
        (convex_Icc 0 T) ((hcy.mono Icc_subset_Ici_self).mul (by fun_prop))
        (fun s hs => ((hyd s (hint s hs).1).mul (hexp p.α s)).hasDerivWithinAt)
        (fun s hs => by
          obtain ⟨-, hGx, hGy, hGu⟩ := hint s hs
          have hr := (p.region_bounds hε hε1 hεκ hGx hGy hGu).2.1
          have : 0 < Real.exp (p.α * s) := Real.exp_pos _
          have e : p.α * (p.rate (x s) (y s) - y s) * Real.exp (p.α * s) +
              y s * (Real.exp (p.α * s) * (p.α * 1)) =
              p.α * p.rate (x s) (y s) * Real.exp (p.α * s) := by ring
          rw [e]
          exact mul_nonneg (mul_nonneg hα.le hr) this.le) hmem0 hmem hT
      simpa using h
    · have h := antitoneOn_of_hasDerivWithinAt_nonpos
        (f := fun s => x s * y s ^ (p.γ - 1) * Real.exp (c * s))
        (f' := fun s => ((1 - p.rate (x s) (y s)) * y s ^ (p.γ - 1) +
            x s * (p.α * (p.rate (x s) (y s) - y s) * (p.γ - 1) * y s ^ (p.γ - 1 - 1))) *
              Real.exp (c * s) + x s * y s ^ (p.γ - 1) * (Real.exp (c * s) * (c * 1)))
        (convex_Icc 0 T) ((hcu.mono Icc_subset_Ici_self).mul (by fun_prop))
        (fun s hs => by
          obtain ⟨hs0, -, hGy, -⟩ := hint s hs
          exact (((hxd s hs0).mul ((hyd s hs0).rpow_const (Or.inl hGy.ne'))).mul
            (hexp c s)).hasDerivWithinAt)
        (fun s hs => by
          obtain ⟨-, hGx, hGy, hGu⟩ := hint s hs
          have hb := (p.region_bounds hε hε1 hεκ hGx hGy hGu).2.2.2
          rw [← hc] at hb
          have : 0 < Real.exp (c * s) := Real.exp_pos _
          nlinarith [mul_le_mul_of_nonneg_left hb this.le]) hmem0 hmem hT
      simpa using h
  -- A solution starting in the good region stays in it.
  have hG : ∀ t, 0 ≤ t → G t := by
    by_contra hcon
    simp only [not_forall] at hcon
    obtain ⟨t₀, ht₀, hnt₀⟩ := hcon
    set A := {t : ℝ | 0 ≤ t ∧ ¬ G t} with hA
    have hAne : A.Nonempty := ⟨t₀, ht₀, hnt₀⟩
    have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1⟩
    set T := sInf A with hT
    have hT0 : 0 ≤ T := le_csInf hAne fun t ht => ht.1
    have hbefore : ∀ s, 0 ≤ s → s < T → G s := fun s hs hsT => by
      by_contra hns
      exact absurd (csInf_le hAbdd ⟨hs, hns⟩) (not_le.2 hsT)
    obtain ⟨hbx, hby, hbu⟩ := barrier T hT0 hbefore
    have hGT : G T := by
      refine ⟨lt_of_lt_of_le hx0 hbx, ?_, ?_⟩
      · by_contra hle
        have : y T * Real.exp (p.α * T) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (Real.exp_pos _).le
        linarith
      · have h1 : 1 ≤ Real.exp (c * T) := Real.one_le_exp (by positivity)
        by_contra hle
        have : ε ≤ x T * y T ^ (p.γ - 1) := not_lt.1 hle
        nlinarith
    -- The good region is open around `T`.
    have hev : ∀ᶠ s in 𝓝 T, G s := by
      have hxT := ((hxd T hT0).continuousAt)
      have hyT := ((hyd T hT0).continuousAt)
      have huT : ContinuousAt (fun t => x t * y t ^ (p.γ - 1)) T :=
        hxT.mul (hyT.rpow_const (Or.inr hγ1.le))
      exact (continuousAt_const.eventually_lt hxT hGT.1).and
        ((continuousAt_const.eventually_lt hyT hGT.2.1).and
          (huT.eventually_lt continuousAt_const hGT.2.2))
    obtain ⟨δ, hδ, hδG⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨t, htA, htlt⟩ := exists_lt_of_csInf_lt hAne (lt_add_of_pos_right T hδ)
    have hTt : T ≤ t := csInf_le hAbdd htA
    exact htA.2 (hδG (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
  -- Consequences on `[0, ∞)`.
  have hreg : ∀ t, 0 ≤ t → y t < 1 ∧ 0 ≤ p.rate (x t) (y t) ∧
      p.rate (x t) (y t) ≤ x t * y t ^ (p.γ - 1) * y t := fun t ht => by
    obtain ⟨hGx, hGy, hGu⟩ := hG t ht
    obtain ⟨h1, h2, h3, -⟩ := p.region_bounds hε hε1 hεκ hGx hGy hGu
    exact ⟨h1, h2, h3⟩
  have hpos : ∀ t, 0 ≤ t → 0 < x t ∧ 0 < y t := fun t ht =>
    ⟨lt_trans (by positivity) (hG t ht).1, (hG t ht).2.1⟩
  have hdecay : ∀ t, 0 ≤ t → x t * y t ^ (p.γ - 1) ≤ u0 * Real.exp (-(c * t)) := fun t ht => by
    have hb := (barrier t ht fun s hs _ => hG s hs).2.2
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hb
  -- The reaction term decays exponentially.
  have hrate : ∀ t, 0 ≤ t → p.rate (x t) (y t) ≤ u0 * Real.exp (-(c * t)) := fun t ht => by
    obtain ⟨hy1, -, hr⟩ := hreg t ht
    have hu : 0 ≤ x t * y t ^ (p.γ - 1) :=
      mul_nonneg (hpos t ht).1.le (Real.rpow_pos_of_pos (hpos t ht).2 _).le
    nlinarith [hdecay t ht, hpos t ht]
  refine ⟨?_, ?_⟩
  · -- `x(t) - t` is nonincreasing, and `x(t) - t + (u0 / c) (1 - e^{-c t})` nondecreasing.
    have hup : AntitoneOn (fun t => x t - t) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => 1 - p.rate (x t) (y t) - 1)
        (convex_Ici 0) ((hcx.sub continuousOn_id)) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Ici] at ht ⊢
        exact ((hxd t (le_of_lt ht)).sub (hasDerivAt_id' t)).hasDerivWithinAt
      · rw [interior_Ici] at ht
        linarith [(hreg t (le_of_lt ht)).2.1]
    have hlow : MonotoneOn (fun t => x t - t + u0 / c * (1 - Real.exp (-c * t))) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t => 1 - p.rate (x t) (y t) - 1 + u0 / c * -(Real.exp (-c * t) * (-c * 1)))
        (convex_Ici 0) ((hcx.sub continuousOn_id).add (by fun_prop)) (fun t ht => ?_)
        (fun t ht => ?_)
      · rw [interior_Ici] at ht ⊢
        exact (((hxd t (le_of_lt ht)).sub (hasDerivAt_id' t)).add
          (((hexp (-c) t).const_sub 1).const_mul (u0 / c))).hasDerivWithinAt
      · rw [interior_Ici] at ht
        have h := hrate t (le_of_lt ht)
        have e : u0 / c * -(Real.exp (-c * t) * (-c * 1)) = u0 * Real.exp (-(c * t)) := by
          rw [neg_mul]
          field_simp
        rw [e]
        linarith
    have hbounds : ∀ t, 0 < t → x 0 - u0 / c + t ≤ x t ∧ x t ≤ x 0 + t := fun t ht => by
      have h1 := hup (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht.le
      have h2 := hlow (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht.le
      simp only [mul_zero, Real.exp_zero, sub_self, add_zero, sub_zero] at h1 h2
      have h3 : 0 ≤ u0 / c * Real.exp (-c * t) := by positivity
      constructor <;> nlinarith
    have hlim : ∀ a : ℝ, Tendsto (fun t => (a + t) / t) atTop (𝓝 1) := fun a => by
      have h := (tendsto_const_nhds (x := a)).div_atTop tendsto_id
      have h' : Tendsto (fun t : ℝ => a / t + 1) atTop (𝓝 (0 + 1)) := h.add_const 1
      rw [zero_add] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (x 0 - u0 / c)) (hlim (x 0)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right (hbounds t ht).1 ht.le
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right (hbounds t ht).2 ht.le
  · -- `w(t) = y(t) e^{α t}` is nondecreasing and bounded, hence convergent.
    have hw : MonotoneOn (fun t => y t * Real.exp (p.α * t)) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => p.α * (p.rate (x s) (y s) - y s) * Real.exp (p.α * s) +
          y s * (Real.exp (p.α * s) * (p.α * 1)))
        (convex_Ici 0) (hcy.mul (by fun_prop)) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Ici] at ht ⊢
        exact ((hyd t (le_of_lt ht)).mul (hexp p.α t)).hasDerivWithinAt
      · rw [interior_Ici] at ht
        have hr := (hreg t (le_of_lt ht)).2.1
        have : 0 < Real.exp (p.α * t) := Real.exp_pos _
        have e : p.α * (p.rate (x t) (y t) - y t) * Real.exp (p.α * t) +
            y t * (Real.exp (p.α * t) * (p.α * 1)) =
            p.α * p.rate (x t) (y t) * Real.exp (p.α * t) := by ring
        rw [e]
        exact mul_nonneg (mul_nonneg hα.le hr) this.le
    set K := u0 * p.α / c with hK
    have hwb : AntitoneOn
        (fun t => y t * Real.exp (p.α * t) * Real.exp (K * Real.exp (-c * t))) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s => (p.α * (p.rate (x s) (y s) - y s) * Real.exp (p.α * s) +
            y s * (Real.exp (p.α * s) * (p.α * 1))) * Real.exp (K * Real.exp (-c * s)) +
          y s * Real.exp (p.α * s) *
            (Real.exp (K * Real.exp (-c * s)) * (K * (Real.exp (-c * s) * (-c * 1)))))
        (convex_Ici 0) ((hcy.mul (by fun_prop)).mul (by fun_prop)) (fun t ht => ?_)
        (fun t ht => ?_)
      · rw [interior_Ici] at ht ⊢
        exact (((hyd t (le_of_lt ht)).mul (hexp p.α t)).mul
          ((hexp (-c) t).const_mul K).exp).hasDerivWithinAt
      · rw [interior_Ici] at ht
        have hr := hrate t (le_of_lt ht)
        have hyt := (hpos t (le_of_lt ht)).2
        have hr2 := (hreg t (le_of_lt ht)).2.2
        have hdec := hdecay t (le_of_lt ht)
        have hE1 : 0 < Real.exp (p.α * t) := Real.exp_pos _
        have hE2 : 0 < Real.exp (K * Real.exp (-c * t)) := Real.exp_pos _
        have hE3 : Real.exp (-c * t) = Real.exp (-(c * t)) := by ring_nf
        -- the reaction term is at most `u0 e^{-c t} y`
        have hry : p.rate (x t) (y t) ≤ u0 * Real.exp (-c * t) * y t := by
          rw [hE3]
          nlinarith
        have hKc : K * (-c * 1) = -(u0 * p.α) := by
          rw [hK]
          field_simp
        have e : (p.α * (p.rate (x t) (y t) - y t) * Real.exp (p.α * t) +
              y t * (Real.exp (p.α * t) * (p.α * 1))) * Real.exp (K * Real.exp (-c * t)) +
            y t * Real.exp (p.α * t) *
              (Real.exp (K * Real.exp (-c * t)) * (K * (Real.exp (-c * t) * (-c * 1)))) =
            p.α * Real.exp (p.α * t) * Real.exp (K * Real.exp (-c * t)) *
              (p.rate (x t) (y t) - u0 * Real.exp (-c * t) * y t) := by
          have : K * (Real.exp (-c * t) * (-c * 1)) = -(u0 * p.α) * Real.exp (-c * t) := by
            rw [← hKc]
            ring
          rw [this]
          ring
        rw [e]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hbdd : ∀ t, 0 ≤ t → y t * Real.exp (p.α * t) ≤ y 0 * Real.exp K := fun t ht => by
      have h := hwb (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      simp only [mul_zero, Real.exp_zero, mul_one] at h
      have hE : 1 ≤ Real.exp (K * Real.exp (-c * t)) := Real.one_le_exp (by positivity)
      have hw0 : 0 ≤ y t * Real.exp (p.α * t) :=
        mul_nonneg (hpos t ht).2.le (Real.exp_pos _).le
      nlinarith
    set w : Ici (0 : ℝ) → ℝ := fun t => y t * Real.exp (p.α * t) with hwdef
    have hwmono : Monotone w := fun s t hst => hw s.2 t.2 hst
    have hwbdd : BddAbove (range w) := ⟨y 0 * Real.exp K, by
      rintro _ ⟨t, rfl⟩
      exact hbdd t t.2⟩
    have hlimw : Tendsto (fun t => y t * Real.exp (p.α * t)) atTop (𝓝 (⨆ t, w t)) :=
      tendsto_comp_val_Ici_atTop.1 (tendsto_atTop_ciSup hwmono hwbdd)
    have hy1pos : 0 < ⨆ t, w t := by
      have h0 : w ⟨0, le_rfl⟩ ≤ ⨆ t, w t := le_ciSup hwbdd ⟨0, le_rfl⟩
      have : w ⟨0, le_rfl⟩ = y 0 := by simp [hwdef]
      linarith
    refine ⟨⨆ t, w t, hy1pos, ?_⟩
    have h := hlimw.div_const (⨆ t, w t)
    rw [div_self hy1pos.ne'] at h
    refine h.congr fun t => ?_
    rw [Real.exp_neg]
    field_simp

end Parameters

/-- **Escape asymptotics of the Michaelis–Menten Selkov system.** Let $\alpha > 0$ and $\gamma > 1$.
There is $\varepsilon > 0$, depending only on $\alpha$ and $\gamma$, such that for all parameters
$\beta > 0$ and $0 < \nu < 1$, every solution $\tau \mapsto (x(\tau), y(\tau))$ on $[0, \infty)$ of

$$\frac{dx}{d\tau} = 1 - \frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)}, \qquad
\frac{dy}{d\tau} = \alpha\Big[\frac{x y^{\gamma}}{1 + \nu y^{\gamma}(\beta + x)} - y\Big]$$

with $x(0) > \varepsilon^{-1}$, $y(0) > 0$ and $x(0)\, y(0)^{\gamma - 1} < \varepsilon$ satisfies,
for some constant $y_1 > 0$,

$$x(\tau) = \tau\,(1 + o(1)), \qquad y(\tau) = y_1 e^{-\alpha\tau}(1 + o(1))
\quad (\tau \to \infty).$$

Requiring the smallness of $x(0)\, y(0)^{\gamma - 1}$, where the page writes $x(0)\, y(0)^{\gamma}$,
and $y(0) > 0$ are introduced here.

Source: derived here from the repository page
[Late-time asymptotics of the Michaelis–Menten Selkov system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/enzyme-kinetics/selkov-glycolytic-oscillator/late-time-asymptotics-of-the-michaelis-menten-selkov-system.md),
which credits [P. Brechmann and A. D. Rendall, *Unbounded solutions of models for glycolysis*
(Eqs. (7)–(8), Theorem 3, Lemmas 5–9 and Theorem 4)][brechmann2021unbounded] (not read;
unverified). -/
theorem escape_asymptotics {α γ : ℝ} (hα : 0 < α) (hγ : 1 < γ) :
    ∃ ε > 0, ∀ p : Parameters, p.α = α → p.γ = γ → ∀ z : ℝ → Fin 2 → ℝ,
      IsForwardSolution p.field z →
      1 / ε < z 0 0 → 0 < z 0 1 → z 0 0 * z 0 1 ^ (γ - 1) < ε →
        Tendsto (fun t => z t 0 / t) atTop (𝓝 1) ∧
          ∃ y₁ > 0, Tendsto (fun t => z t 1 / (y₁ * Real.exp (-(α * t)))) atTop (𝓝 1) := by
  set κ := (γ - 1) * α with hκ
  have hκpos : 0 < κ := mul_pos (by linarith) hα
  refine ⟨κ / (2 * (1 + κ)), by positivity, fun p hpα hpγ z hz hx0 hy0 hu0 => ?_⟩
  subst hpα hpγ
  have hd : ∀ t, 0 ≤ t → HasDerivAt z (p.field (z t)) t := hz
  have hεκ : κ / (2 * (1 + κ)) * (1 + (p.γ - 1) * p.α) ≤ (p.γ - 1) * p.α / 2 := by
    rw [← hκ]
    field_simp
    rfl
  have hε1 : κ / (2 * (1 + κ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact Parameters.escape_of_hasDerivAt (p := p) (x := fun t => z t 0) (y := fun t => z t 1)
    (fun t ht => by simpa using (hasDerivAt_pi.1 (hd t ht)) 0)
    (fun t ht => by simpa using (hasDerivAt_pi.1 (hd t ht)) 1)
    (by positivity) hε1 hεκ hx0 hy0 hu0

end Domains.Biology.Dynamics.MichaelisMentenSelkov
