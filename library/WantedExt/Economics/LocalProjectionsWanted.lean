/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.LocalProjections

/-!
# Local projection and recursive VAR impulse responses

The two responses are specified separately, not by a relation between them. A single sequence
of LP coefficients must work at every date. The projection residual is $y_{t+h}$ minus the
fitted value, so the lag expansion below is for the fitted value alone.
-/

public section

open MeasureTheory
open Domains.Economics.LocalProjections

namespace WantedExt.Economics.LocalProjectionsWanted

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {r q : ℕ}

/-- **Impulse response sequences for a given `Setup`.** For every integer date $t$, let $H'_t$
be the closed linear span in $L^2$ of the constant $1$, the entries of $r_t$ and all entries
of $w_s$ for $s < t$. For each horizon $h ≥ 0$, let $p_{h,t}$ be the orthogonal projection
of $y_{t+h}$ onto the closed span of $H'_t$ and $x_t$. At every $t$, the LP response $β_h$
is the unique real $b$ such that $p_{h,t} - b x_t ∈ H'_t$.

For each $h$ there are coefficients $a_h$, $γ_h$ and $(δ_{h,k})_{k ≥ 1}$, common to all dates,
such that $p_{h,t} = a_h + β_h x_t + γ_h' r_t + \sum_{k ≥ 1} δ_{h,k}' w_{t-k}$, with the sum
converging in $L^2$ in increasing lag order. The recursive VAR response is $θ_h = (C_h B)_{y,x}$,
where $C_h$ is the coefficient at lag $h$ of the inverse lag polynomial and $B$ is the lower
Cholesky factor of the innovation covariance with positive diagonal.

Source: [M. Plagborg-Møller and C. K. Wolf, *Local Projections and VARs Estimate the Same
Impulse Responses* (§2.1, Assumptions 1–2, equations (1) and (3), Definitions 1–2 and
footnotes 9 and 11)][plagborgmoller2021local] (not read; unverified). -/
structure Responses (S : Setup μ r q) where
  β : ℕ → ℝ
  θ : ℕ → ℝ
  lp : ∀ t h (b : ℝ), S.fitted t h - b • S.w t (xIndex r q) ∈ information S.w t r ↔ b = β h
  expansion : ∀ h, ∃ (a : ℝ) (γ : Fin r → ℝ) (δ : ℕ → Fin (r + 2 + q) → ℝ),
    ∀ t, HasSum (fun k : ℕ => ∑ j, δ k j • S.w (t - (k + 1 : ℤ)) j)
      (S.fitted t h - a • intercept μ - β h • S.w t (xIndex r q) -
        ∑ i : Fin r, γ i • S.w t ⟨i.val, by omega⟩) (SummationFilter.conditional ℕ)
  recursive : ∀ h, θ h = (S.C h * S.cholesky) (yIndex r q) (xIndex r q)

/-- **Local projection and recursive VAR impulse responses.** Let the real square-integrable
series $w_t = (r_t', x_t, y_t, q_t')'$ on a probability space have integer dates, scalar $x,y$
and possibly empty control blocks. Use orthogonal projections onto closed linear spans in
$L^2$ with an intercept. Assume covariance stationarity, pure nondeterminism, nonsingular
spectral density at every frequency and absolutely summable Wold coefficients. Assume the
projection on the strict past is $c + \sum_{k ≥ 1} A_k w_{t-k}$ in $L^2$, the lag polynomial
$I - \sum_{k ≥ 1} A_k L^k$ has an absolutely summable inverse $\sum_{h ≥ 0} C_h L^h$, and
the forecast error $u_t$ has positive definite covariance $Σ_u$. Also assume a positive second
moment for the residual of $x_t$ on the past and $r_t$. No joint Gaussianity is required.

Construct the following two sequences for all horizons $h ≥ 0$:

* At every $t$, project $y_{t+h}$ on the past, $r_t$ and $x_t$. The LP response $β_h$ is the
  unique scalar for which the fitted value minus $β_h x_t$ belongs to the closed span of
  the intercept, the past and $r_t$. The fit is $a_h + β_h x_t + γ_h' r_t +
  \sum_{k ≥ 1} δ_{h,k}' w_{t-k}$, with convergence in lag order in $L^2$.
* For $Σ_u = BB'$ with $B$ lower triangular with positive diagonal, the recursive shocks are
  $η_t = B^{-1}u_t$. The VAR response $θ_h$ is entry $(y,x)$ of $C_h B$.

Source: [M. Plagborg-Møller and C. K. Wolf, *Local Projections and VARs Estimate the Same
Impulse Responses* (§2.1, Assumptions 1–2, equations (1) and (3), Definitions 1–2 and
footnotes 9 and 11)][plagborgmoller2021local] (not read; unverified). -/
def_wanted lpAndVarImpulseResponses (S : Setup μ r q) : Responses S

end WantedExt.Economics.LocalProjectionsWanted
