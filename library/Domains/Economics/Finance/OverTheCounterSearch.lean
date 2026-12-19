/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Topology.UnitInterval

/-!
# Investor-type masses in an over-the-counter market with search

The masses of the four investor types in the over-the-counter market of Duffie, Gârleanu and
Pedersen: a continuum of investors trades one asset, each investor holds zero or one unit and has a
high or a low intrinsic type, and the fractions of the four types evolve by the system of ordinary
differential equations of the source, under its two mass constraints. A steady state is a constant
solution.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Domains.Economics.Finance.OverTheCounterSearch

-- The investor types: `h` or `l` for the intrinsic type, `o` or `n` for owning the asset or not.
inductive InvestorType
  | ho
  | hn
  | lo
  | ln

-- The parameters: the fraction `s` of investors owning the asset, the intensity `λ` at which an
-- investor contacts another investor, the intensity `ρ` at which an investor contacts a
-- marketmaker, and the intensities `λ_u` and `λ_d` at which the intrinsic type switches from low
-- to high and from high to low.
structure Parameters where
  supply : unitInterval
  contactRate : ℝ≥0
  marketmakerRate : ℝ≥0
  upRate : ℝ≥0
  downRate : ℝ≥0

open InvestorType

/-- **Investor-type masses in an over-the-counter market with search.** Investors hold $0$ or $1$
unit of an asset and have a high or a low intrinsic type, which gives the four investor types
$T=\{ho,hn,lo,ln\}$ ("h"/"l" for the intrinsic type, "o"/"n" for owning the asset or not). The
parameters `p` are a fraction $s\in[0,1]$ of investors owning the asset, an intensity
$\lambda\ge0$ at which an investor contacts another investor, an intensity $\rho\ge0$ at which an
investor contacts a marketmaker, and intensities $\lambda_u,\lambda_d\ge0$ at which an investor's
intrinsic type switches from low to high and from high to low.

`IsInvestorTypeMasses p μ` says that the real functions $\mu_\sigma$, $\sigma\in T$, are type
masses: for every time $t\ge0$, each $\mu_\sigma(t)$ lies in $[0,1]$,

$$\mu_{ho}(t)+\mu_{hn}(t)+\mu_{lo}(t)+\mu_{ln}(t)=1,\qquad \mu_{ho}(t)+\mu_{lo}(t)=s,$$

and, with $\mu_m(t)=\min\{\mu_{lo}(t),\mu_{hn}(t)\}$, each $\mu_\sigma$ has at $t$ the derivative
on $[0,\infty)$ (a right derivative at $t=0$)

$$\begin{aligned}
\dot\mu_{lo}(t) &= -\bigl(2\lambda\mu_{hn}(t)\mu_{lo}(t)+\rho\mu_m(t)\bigr)-\lambda_u\mu_{lo}(t)
  +\lambda_d\mu_{ho}(t),\\
\dot\mu_{hn}(t) &= -\bigl(2\lambda\mu_{hn}(t)\mu_{lo}(t)+\rho\mu_m(t)\bigr)+\lambda_u\mu_{ln}(t)
  -\lambda_d\mu_{hn}(t),\\
\dot\mu_{ho}(t) &= 2\lambda\mu_{hn}(t)\mu_{lo}(t)+\rho\mu_m(t)+\lambda_u\mu_{lo}(t)
  -\lambda_d\mu_{ho}(t),\\
\dot\mu_{ln}(t) &= 2\lambda\mu_{hn}(t)\mu_{lo}(t)+\rho\mu_m(t)-\lambda_u\mu_{ln}(t)
  +\lambda_d\mu_{hn}(t).
\end{aligned}$$

The values at negative times are not constrained. A steady state is a constant solution
(`IsSteadyState`).

Source: D. Duffie, N. Gârleanu and L. H. Pedersen, *Over-the-counter markets*, Econometrica 73
(2005), 1815–1847,
[doi:10.1111/j.1468-0262.2005.00639.x](https://doi.org/10.1111/j.1468-0262.2005.00639.x), read in
the authors' working-paper version dated March 31, 2004: Eqs. (1)–(2) in §1, Eqs. (3)–(6) and the
definition of $\mu_m$ after (3) in §2, and the constant steady-state solution of Proposition 1. -/
def IsInvestorTypeMasses (p : Parameters) (μ : InvestorType → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    (∀ x, μ x t ∈ Icc 0 1) ∧
    μ ho t + μ hn t + μ lo t + μ ln t = 1 ∧
    μ ho t + μ lo t = p.supply ∧
    let trade : ℝ :=
      2 * p.contactRate * μ hn t * μ lo t + p.marketmakerRate * min (μ lo t) (μ hn t)
    HasDerivWithinAt (μ lo) (-trade - p.upRate * μ lo t + p.downRate * μ ho t) (Ici 0) t ∧
    HasDerivWithinAt (μ hn) (-trade + p.upRate * μ ln t - p.downRate * μ hn t) (Ici 0) t ∧
    HasDerivWithinAt (μ ho) (trade + p.upRate * μ lo t - p.downRate * μ ho t) (Ici 0) t ∧
    HasDerivWithinAt (μ ln) (trade - p.upRate * μ ln t + p.downRate * μ hn t) (Ici 0) t

-- A steady state: masses `m` whose constant path solves the system.
def IsSteadyState (p : Parameters) (m : InvestorType → ℝ) : Prop :=
  IsInvestorTypeMasses p fun x _ => m x

end Domains.Economics.Finance.OverTheCounterSearch
