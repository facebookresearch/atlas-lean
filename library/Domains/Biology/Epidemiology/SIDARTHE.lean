/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# The SIDARTHE model of diagnosed and undiagnosed infection

* `Domains.Biology.Epidemiology.SIDARTHE.field`: the SIDARTHE vector field on the eight
  compartments $S, I, D, A, R, T, H, E$.
* `Domains.Biology.Epidemiology.SIDARTHE.sum_field` and
  `Domains.Biology.Epidemiology.SIDARTHE.sum_eq_one`: the field sums to zero, so the total of a
  solution started at total $1$ stays $1$.
* `Domains.Biology.Epidemiology.SIDARTHE.nonneg`: solutions with non-negative initial data stay
  non-negative for $t \ge 0$.
* `Domains.Biology.Epidemiology.SIDARTHE.eq_zero_of_field_eq_zero`: every zero of the field has
  $I = D = A = R = T = 0$, and $S + H + E = 1$ when its entries sum to $1$.
-/

public section

namespace Domains.Biology.Epidemiology.SIDARTHE

open Set

/-- **Parameters of the SIDARTHE model.** Sixteen strictly positive rates: the transmission rates
$\alpha, \beta, \gamma, \delta$ from the infected and undetected, diagnosed, ailing and
recognized classes; the detection rates $\varepsilon$ and $\theta$; the rates $\zeta$ and $\eta$
of developing symptoms; the rates $\mu$ and $\nu$ of becoming life-threatened; the mortality rate
$\tau$; and the recovery rates $\lambda, \kappa, \xi, \rho, \sigma$. In Lean the rate $\lambda$
is the field lam.

Source: as defined on the repository page [SIDARTHE model of diagnosed and undiagnosed
infection](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/transmission-models-with-super-spreaders-and-asymptomatics/sidarthe-model-of-diagnosed-and-undiagnosed-infection/sidarthe-system.md),
which credits [G. Giordano et al., *Modelling the COVID-19 epidemic and implementation of
population-wide interventions in Italy* (Methods, equations (1)-(8))][giordano2020modelling] (not
read; unverified) -/
structure Params where
  /-- The transmission rate $\alpha$ from the infected and undetected class $I$. -/
  α : ℝ
  /-- The transmission rate $\beta$ from the diagnosed class $D$. -/
  β : ℝ
  /-- The transmission rate $\gamma$ from the ailing class $A$. -/
  γ : ℝ
  /-- The transmission rate $\delta$ from the recognized class $R$. -/
  δ : ℝ
  /-- The detection rate $\varepsilon$ of the infected and undetected. -/
  ε : ℝ
  /-- The detection rate $\theta$ of the ailing. -/
  θ : ℝ
  /-- The rate $\zeta$ at which the infected and undetected develop symptoms. -/
  ζ : ℝ
  /-- The rate $\eta$ at which the diagnosed develop symptoms. -/
  η : ℝ
  /-- The rate $\mu$ at which the ailing become life-threatened. -/
  μ : ℝ
  /-- The rate $\nu$ at which the recognized become life-threatened. -/
  ν : ℝ
  /-- The mortality rate $\tau$ of the life-threatened. -/
  τ : ℝ
  /-- The recovery rate $\lambda$ of the infected and undetected. -/
  lam : ℝ
  /-- The recovery rate $\kappa$ of the ailing. -/
  κ : ℝ
  /-- The recovery rate $\xi$ of the recognized. -/
  ξ : ℝ
  /-- The recovery rate $\rho$ of the diagnosed. -/
  ρ : ℝ
  /-- The recovery rate $\sigma$ of the life-threatened. -/
  σ : ℝ
  α_pos : 0 < α
  β_pos : 0 < β
  γ_pos : 0 < γ
  δ_pos : 0 < δ
  ε_pos : 0 < ε
  θ_pos : 0 < θ
  ζ_pos : 0 < ζ
  η_pos : 0 < η
  μ_pos : 0 < μ
  ν_pos : 0 < ν
  τ_pos : 0 < τ
  lam_pos : 0 < lam
  κ_pos : 0 < κ
  ξ_pos : 0 < ξ
  ρ_pos : 0 < ρ
  σ_pos : 0 < σ

/-- **SIDARTHE model of diagnosed and undiagnosed infection.** Partition a closed population into
the fractions susceptible $S$, infected and undetected without symptoms $I$, diagnosed without
severe symptoms $D$, undetected with symptoms (ailing) $A$, diagnosed with symptoms (recognized)
$R$, life-threatened $T$, healed $H$ and extinct $E$. With strictly positive parameters
$\alpha, \beta, \gamma, \delta, \varepsilon, \theta, \zeta, \eta, \mu, \nu, \tau, \lambda,
\kappa, \xi, \rho, \sigma$, the SIDARTHE system is $\dot x = F(x)$ for the state
$x = (S, I, D, A, R, T, H, E)$ and the vector field $F$ with

$$
\begin{aligned}
\dot S &= -S(\alpha I + \beta D + \gamma A + \delta R), &
\dot I &= S(\alpha I + \beta D + \gamma A + \delta R) - (\varepsilon + \zeta + \lambda) I,\\
\dot D &= \varepsilon I - (\eta + \rho) D, &
\dot A &= \zeta I - (\theta + \mu + \kappa) A,\\
\dot R &= \eta D + \theta A - (\nu + \xi) R, &
\dot T &= \mu A + \nu R - (\sigma + \tau) T,\\
\dot H &= \lambda I + \rho D + \kappa A + \xi R + \sigma T, &
\dot E &= \tau T .
\end{aligned}
$$

Here $\alpha, \beta, \gamma, \delta$ are transmission rates from the four infectious classes,
$\varepsilon$ and $\theta$ detection rates, $\zeta$ and $\eta$ rates of developing symptoms,
$\mu$ and $\nu$ rates of becoming life-threatened, $\tau$ the mortality rate and
$\lambda, \kappa, \xi, \rho, \sigma$ recovery rates. The field is defined at every state in
$\mathbb{R}^8$, not only at vectors of fractions.

Conventions: a state is a vector in $\mathbb{R}^8$ listing $S, I, D, A, R, T, H, E$ in this order,
indexed from $0$ in Lean.

Source: as defined on the repository page [SIDARTHE model of diagnosed and undiagnosed
infection](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/transmission-models-with-super-spreaders-and-asymptomatics/sidarthe-model-of-diagnosed-and-undiagnosed-infection/sidarthe-system.md),
which credits [G. Giordano et al., *Modelling the COVID-19 epidemic and implementation of
population-wide interventions in Italy* (Methods, equations (1)-(8))][giordano2020modelling] (not
read; unverified) -/
noncomputable def field (p : Params) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![-x 0 * (p.α * x 1 + p.β * x 2 + p.γ * x 3 + p.δ * x 4),
    x 0 * (p.α * x 1 + p.β * x 2 + p.γ * x 3 + p.δ * x 4) - (p.ε + p.ζ + p.lam) * x 1,
    p.ε * x 1 - (p.η + p.ρ) * x 2,
    p.ζ * x 1 - (p.θ + p.μ + p.κ) * x 3,
    p.η * x 2 + p.θ * x 3 - (p.ν + p.ξ) * x 4,
    p.μ * x 3 + p.ν * x 4 - (p.σ + p.τ) * x 5,
    p.lam * x 1 + p.ρ * x 2 + p.κ * x 3 + p.ξ * x 4 + p.σ * x 5,
    p.τ * x 5]

theorem field_eq (p : Params) (x : Fin 8 → ℝ) :
    field p x =
      ![-x 0 * (p.α * x 1 + p.β * x 2 + p.γ * x 3 + p.δ * x 4),
        x 0 * (p.α * x 1 + p.β * x 2 + p.γ * x 3 + p.δ * x 4) - (p.ε + p.ζ + p.lam) * x 1,
        p.ε * x 1 - (p.η + p.ρ) * x 2,
        p.ζ * x 1 - (p.θ + p.μ + p.κ) * x 3,
        p.η * x 2 + p.θ * x 3 - (p.ν + p.ξ) * x 4,
        p.μ * x 3 + p.ν * x 4 - (p.σ + p.τ) * x 5,
        p.lam * x 1 + p.ρ * x 2 + p.κ * x 3 + p.ξ * x 4 + p.σ * x 5,
        p.τ * x 5] := by
  unfold field
  rfl

/-- **The SIDARTHE equations sum to zero.** For the SIDARTHE vector field $F$ with strictly
positive parameters, whose entries are the right-hand sides of the eight SIDARTHE equations, and
every state $x = (S, I, D, A, R, T, H, E) \in \mathbb{R}^8$, the eight
entries of $F(x)$ sum to $0$: $\dot S + \dot I + \dot D + \dot A + \dot R + \dot T + \dot H +
\dot E = 0$.

Source: as stated on the repository page [SIDARTHE model of diagnosed and undiagnosed
infection](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/transmission-models-with-super-spreaders-and-asymptomatics/sidarthe-model-of-diagnosed-and-undiagnosed-infection/sidarthe-system.md),
which credits [G. Giordano et al., *Modelling the COVID-19 epidemic and implementation of
population-wide interventions in Italy* (Methods, equations (1)-(8))][giordano2020modelling] (not
read; unverified) -/
theorem sum_field (p : Params) (x : Fin 8 → ℝ) : ∑ i, field p x i = 0 := by
  simp only [Fin.sum_univ_eight, field_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **The SIDARTHE total is conserved.** Let $F$ be the SIDARTHE vector field with strictly
positive parameters, whose entries are the right-hand sides of the eight SIDARTHE equations, and
let $x(t) = (S(t), I(t), D(t), A(t), R(t), T(t), H(t), E(t))$ be a solution of $\dot x = F(x)$ for
$t \ge 0$, with a one-sided derivative at $t = 0$. If the initial data sum to $1$, then

$$
S(t) + I(t) + D(t) + A(t) + R(t) + T(t) + H(t) + E(t) = 1 \qquad \text{for all } t \ge 0 .
$$

Source: as stated on the repository page [SIDARTHE model of diagnosed and undiagnosed
infection](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/transmission-models-with-super-spreaders-and-asymptomatics/sidarthe-model-of-diagnosed-and-undiagnosed-infection/sidarthe-system.md),
which credits [G. Giordano et al., *Modelling the COVID-19 epidemic and implementation of
population-wide interventions in Italy* (Methods, equations (1)-(8))][giordano2020modelling] (not
read; unverified) -/
theorem sum_eq_one (p : Params) {x : ℝ → Fin 8 → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (field p (x t)) (Ici 0) t)
    (h₀ : ∑ i, x 0 i = 1) : ∀ t ∈ Ici (0 : ℝ), ∑ i, x t i = 1 := by
  intro t ht
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => ∑ i, x s i) 0 (Ici 0) s := by
    intro s hs
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivWithinAt_pi.mp (hx s hs)) i
    rwa [sum_field] at h
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by simp) (mem_Ici.2 le_rfl) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  rw [h, h₀]

/-- **Solutions of the SIDARTHE system with non-negative initial data stay non-negative.** Let $F$
be the SIDARTHE vector field with strictly positive parameters, whose entries are the right-hand
sides of the eight SIDARTHE equations, and let
$x(t) = (S(t), I(t), D(t), A(t), R(t), T(t), H(t), E(t))$ be a solution of $\dot x = F(x)$ for
$t \ge 0$, with a one-sided derivative at $t = 0$. If the eight initial values are non-negative,
then all eight entries of $x(t)$ are non-negative for all $t \ge 0$.

Source: as stated on the repository page [SIDARTHE model of diagnosed and undiagnosed
infection](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/transmission-models-with-super-spreaders-and-asymptomatics/sidarthe-model-of-diagnosed-and-undiagnosed-infection/sidarthe-system.md),
which credits [G. Giordano et al., *Modelling the COVID-19 epidemic and implementation of
population-wide interventions in Italy* (Methods, equations (1)-(8))][giordano2020modelling] (not
read; unverified) -/
theorem nonneg (p : Params) {x : ℝ → Fin 8 → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (field p (x t)) (Ici 0) t)
    (h₀ : ∀ i, 0 ≤ x 0 i) : ∀ t ∈ Ici (0 : ℝ), ∀ i, 0 ≤ x t i := by
  have hF : ContDiff ℝ 1 (field p) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;>
      simp only [field_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      fun_prop
  have hlip : ∀ s ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ), s ≤ u → ∀ R : ℝ, ∃ L, ∀ t ∈ Icc s u,
      LipschitzOnWith L ((fun _ : ℝ => field p) t) (Metric.closedBall 0 R) := by
    intro s _ u _ _ R
    obtain ⟨L, hL⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
      (isCompact_closedBall 0 R)
    exact ⟨L, fun _ _ => hL⟩
  have hin : ∀ t ∈ Ici (0 : ℝ), ∀ y : Fin 8 → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 →
      0 ≤ (fun _ : ℝ => field p) t y i := by
    intro _ _ y hy i hi
    have := p.α_pos; have := p.β_pos; have := p.γ_pos; have := p.δ_pos; have := p.ε_pos
    have := p.θ_pos; have := p.ζ_pos; have := p.η_pos; have := p.μ_pos; have := p.ν_pos
    have := p.τ_pos; have := p.lam_pos; have := p.κ_pos; have := p.ξ_pos; have := p.ρ_pos
    have := p.σ_pos
    have := hy 0; have := hy 1; have := hy 2; have := hy 3; have := hy 4; have := hy 5
    have := hy 6; have := hy 7
    fin_cases i <;> simp only [field_eq] at hi ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢ <;>
      (try rw [hi]) <;>
      (try simp only [neg_zero, zero_mul, mul_zero, zero_add, sub_zero]) <;>
      positivity
  exact fun t ht => MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
    ordConnected_Ici hlip hin hx (mem_Ici.2 le_rfl) h₀ t ht ht

/-- **Equilibria of the SIDARTHE system.** Let $F$ be the SIDARTHE vector field with strictly
positive parameters, whose entries are the right-hand sides of the eight SIDARTHE equations.
Every equilibrium $\bar x = (\bar S, \bar I, \bar D, \bar A, \bar R, \bar T, \bar H, \bar E)$ of
the system, that is, every state in $\mathbb{R}^8$ with $F(\bar x) = 0$, has
$\bar I = \bar D = \bar A = \bar R = \bar T = 0$; if moreover its eight entries sum to $1$, as the
fractions of a closed population do, then $\bar S + \bar H + \bar E = 1$.

Source: as stated on the repository page [SIDARTHE model of diagnosed and undiagnosed
infection](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/deterministic-transmission-models/transmission-models-with-super-spreaders-and-asymptomatics/sidarthe-model-of-diagnosed-and-undiagnosed-infection/sidarthe-system.md),
which credits [G. Giordano et al., *Modelling the COVID-19 epidemic and implementation of
population-wide interventions in Italy* (Methods, equations (1)-(8))][giordano2020modelling] (not
read; unverified) -/
theorem eq_zero_of_field_eq_zero (p : Params) {x : Fin 8 → ℝ} (hx : field p x = 0) :
    x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ (∑ i, x i = 1 → x 0 + x 6 + x 7 = 1) := by
  have hc : ∀ k, field p x k = 0 := fun k => congrFun hx k
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  have h7 := hc 7
  simp only [field_eq, Matrix.cons_val] at h2 h3 h4 h5 h7
  have hT : x 5 = 0 := (mul_eq_zero.mp h7).resolve_left p.τ_pos.ne'
  have hb := add_pos p.η_pos p.ρ_pos
  have ha := add_pos (add_pos p.θ_pos p.μ_pos) p.κ_pos
  have hcR := add_pos p.ν_pos p.ξ_pos
  -- `μ A + ν R = 0`, and `A`, `D`, `R` are positive multiples of `I`.
  have hAR : p.μ * x 3 + p.ν * x 4 = 0 := by rw [hT] at h5; linarith
  have hK : x 1 * (p.μ * (p.η + p.ρ) * (p.ν + p.ξ) * p.ζ +
      p.ν * (p.θ + p.μ + p.κ) * p.η * p.ε + p.ν * (p.η + p.ρ) * p.θ * p.ζ) = 0 := by
    linear_combination (p.μ * (p.η + p.ρ) * (p.ν + p.ξ) + p.ν * (p.η + p.ρ) * p.θ) * h3 +
      p.ν * (p.θ + p.μ + p.κ) * p.η * h2 + p.ν * (p.θ + p.μ + p.κ) * (p.η + p.ρ) * h4 +
      (p.θ + p.μ + p.κ) * (p.η + p.ρ) * (p.ν + p.ξ) * hAR
  have hpos : 0 < p.μ * (p.η + p.ρ) * (p.ν + p.ξ) * p.ζ +
      p.ν * (p.θ + p.μ + p.κ) * p.η * p.ε + p.ν * (p.η + p.ρ) * p.θ * p.ζ := by
    have := p.μ_pos; have := p.ν_pos; have := p.η_pos; have := p.ε_pos; have := p.θ_pos
    have := p.ζ_pos
    positivity
  have hI : x 1 = 0 := (mul_eq_zero.mp hK).resolve_right hpos.ne'
  have hD : x 2 = 0 := by
    rw [hI] at h2
    have : (p.η + p.ρ) * x 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hb.ne'
  have hA : x 3 = 0 := by
    rw [hI] at h3
    have : (p.θ + p.μ + p.κ) * x 3 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ha.ne'
  have hR : x 4 = 0 := by
    rw [hD, hA] at h4
    have : (p.ν + p.ξ) * x 4 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hcR.ne'
  refine ⟨hI, hD, hA, hR, hT, fun hsum => ?_⟩
  rw [Fin.sum_univ_eight, hI, hD, hA, hR, hT] at hsum
  linarith

end Domains.Biology.Epidemiology.SIDARTHE
