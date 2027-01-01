/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

/-!
# A two-rung job ladder with private search effort

A hire out of unemployment starts on the lower rung. The only move up is to find a job
while employed there. `IsJobLadder` describes the paths of this economy, not an equilibrium:
the individual's search decision is a separate argument, so it can vary against a fixed
aggregate decision. In particular, it does not enter the firms' quit rates or wage rule.

The specification follows the ATLAS page *Two-rung job ladder with a choice of on-the-job
search intensity*. Risk neutrality and offer matching enter through the linear value equations
and the two wages, respectively. There is no upper bound on the mass of vacancies.
-/

@[expose] public section

open Set

namespace Domains.Economics.Labor.TwoRungJobLadder

-- Discounting, productivity, payoffs, search technology and separation rate.
structure Parameters where
  r : ℝ
  p : ℝ
  yLow : ℝ
  yHigh : ℝ
  b : ℝ
  k : ℝ
  c : ℝ
  passive : ℝ
  extra : ℝ
  δ : ℝ
  matching : ℝ → ℝ → ℝ

-- Stocks, vacancies, tightness, aggregate search, worker and firm values, and wages.
structure Path where
  u : ℝ → ℝ
  γ : ℝ → ℝ
  ξ : ℝ → ℝ
  v : ℝ → ℝ
  θ : ℝ → ℝ
  Ω : ℝ → Bool
  U : ℝ → ℝ
  eLow : ℝ → ℝ
  eHigh : ℝ → ℝ
  V : ℝ → ℝ
  jLow : ℝ → ℝ
  jHigh : ℝ → ℝ
  wLow : ℝ → ℝ
  wHigh : ℝ → ℝ

-- The input domain is the one on which both the tightness and the filling rate are defined.
def Parameters.IsAdmissible (a : Parameters) : Prop :=
  0 < a.r ∧ a.yLow < a.yHigh ∧ 0 < a.passive ∧ 0 < a.extra ∧ 0 < a.δ ∧
  (∀ v > 0, ∀ s > 0, 0 ≤ a.matching v s ∧
    ∀ z > 0, a.matching (z * v) (z * s) = z * a.matching v s) ∧
  (∀ s > 0, StrictMonoOn (fun v => a.matching v s) (Ioi 0) ∧
    ConcaveOn ℝ (Ioi 0) (fun v => a.matching v s)) ∧
  (∀ v > 0, StrictMonoOn (a.matching v) (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) (a.matching v))

-- Passive search is free and still has positive intensity.
noncomputable def Parameters.intensity (a : Parameters) (active : Bool) : ℝ :=
  a.passive + if active then a.extra else 0

-- Each equation rX = flow + X' requires the indicated derivative to exist, including at zero.
def Parameters.BellmanAt (a : Parameters) (X : ℝ → ℝ) (t flow : ℝ) : Prop :=
  HasDerivWithinAt X (a.r * X t - flow) (Ici 0) t

/-- **Two-rung job ladder with a choice of on-the-job search intensity.**
Take real parameters $r,p,y_L,y_H,b,k,c,\lambda_0,\lambda_1,\delta$ with
$r,\lambda_0,\lambda_1,\delta>0$ and $y_L<y_H$. The nonnegative matching function $M(v,s)$
on positive inputs has constant returns to scale and is strictly increasing and concave in
each input.

At each real time $t\ge 0$, let $u,\gamma,\xi$ be the nonnegative masses of unemployed,
low-job and high-job workers, summing to one. Individual and aggregate low-job search choices
$\omega,\Omega$ are binary (active is one). Put $\lambda(i)=\lambda_0+i\lambda_1$.
For vacancies $v>0$ and effective search $s=u+\lambda(\Omega)\gamma>0$, tightness is
$\theta=v/s$. Write $m=M(\theta,1)$, $q=m/\theta$, $h=\lambda(\omega)m$ and
$H=\lambda(\Omega)m$. The high job has no further search.

The real worker values $U,E_L,E_H$, vacancy value $V$ and job values $J_L,J_H$ satisfy
$rX=F_X+\dot X$ with flows

$$\begin{aligned}
F_U &= pb+m(E_L-U),\\
F_{E_L} &= w_L-\omega pk+h(E_H-E_L)-\delta(E_L-U),\\
F_{E_H} &= w_H-\delta(E_H-U),\\
F_V &= -c+q((u/s)J_L+(\lambda(\Omega)\gamma/s)J_H-V),\\
F_{J_L} &= py_L-w_L-(H+\delta)(J_L-V),\\
F_{J_H} &= py_H-w_H-\delta(J_H-V).
\end{aligned}$$

The real wages and the changes in employment are

$$\begin{aligned}
w_L &= p\left(b\frac{r+H+\delta}{r+\delta}-\frac{H}{r+\delta}y_L+\Omega k\right),
& w_H &= py_L,\\
\dot\gamma &= um-\gamma(\delta+H), & \dot\xi &= \gamma H-\delta\xi.
\end{aligned}$$

All dots denote derivatives within $[0,\infty)$, hence right derivatives at zero.
Nothing is required at negative times.

Source: ATLAS, *Two-rung job ladder with a choice of on-the-job search intensity*, crediting
[J. Eeckhout and I. Lindenlaub, *Unemployment Cycles*
(§I, equations (1)–(11))][eeckhout2019cycles] (not read; unverified). -/
def IsJobLadder (a : Parameters) (x : Path) (ω : ℝ → Bool) : Prop :=
  a.IsAdmissible ∧ ∀ t ≥ 0,
    let intensity := a.intensity (x.Ω t)
    let s := x.u t + intensity * x.γ t
    let m := a.matching (x.θ t) 1
    let q := m / x.θ t
    let h := a.intensity (ω t) * m
    let H := intensity * m
    0 ≤ x.u t ∧ 0 ≤ x.γ t ∧ 0 ≤ x.ξ t ∧ x.u t + x.γ t + x.ξ t = 1 ∧
    0 < x.v t ∧ 0 < s ∧ x.θ t = x.v t / s ∧
    a.BellmanAt x.U t (a.p * a.b + m * (x.eLow t - x.U t)) ∧
    a.BellmanAt x.eLow t (x.wLow t - (if ω t then a.p * a.k else 0) +
      h * (x.eHigh t - x.eLow t) - a.δ * (x.eLow t - x.U t)) ∧
    a.BellmanAt x.eHigh t (x.wHigh t - a.δ * (x.eHigh t - x.U t)) ∧
    a.BellmanAt x.V t (-a.c + q *
      (x.u t / s * x.jLow t + intensity * x.γ t / s * x.jHigh t - x.V t)) ∧
    a.BellmanAt x.jLow t (a.p * a.yLow - x.wLow t - (H + a.δ) * (x.jLow t - x.V t)) ∧
    a.BellmanAt x.jHigh t (a.p * a.yHigh - x.wHigh t - a.δ * (x.jHigh t - x.V t)) ∧
    x.wLow t = a.p * (a.b * ((a.r + H + a.δ) / (a.r + a.δ)) -
      H / (a.r + a.δ) * a.yLow + (if x.Ω t then a.k else 0)) ∧
    x.wHigh t = a.p * a.yLow ∧
    HasDerivWithinAt x.γ (x.u t * m - x.γ t * (a.δ + H)) (Ici 0) t ∧
    HasDerivWithinAt x.ξ (x.γ t * H - a.δ * x.ξ t) (Ici 0) t

end Domains.Economics.Labor.TwoRungJobLadder
