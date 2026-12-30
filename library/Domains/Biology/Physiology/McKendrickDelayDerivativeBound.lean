/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.McKendrickMaturation
import Mathlib.Tactic.Linarith

/-!
# Derivative bound at a positive mature population

This module proves `neg_γmax_mul_lt_deriv_of_pos`: in the distributed-delay equation of the
McKendrick maturation model, when the recruitment is positive at positive states and the clearance
rate stays below $\gamma_{\max}$, the mature population decreases at rate less than `γmax` times
its size wherever it is positive.
-/

@[expose] public section

namespace Domains.Biology.Physiology.McKendrickDelayDerivativeBound

open MeasureTheory
open WantedExt.Biology.McKendrickMaturationWanted

/-- **Derivative bound at a positive mature population.** Take the parameters and restrictions of
the McKendrick maturation model with variable ageing rate, with recruitment function $F$ and
clearance rate $\gamma$ such that $F(u, v) > 0$ for every $u > 0$ and $v \in \mathbb{R}$, and
$\gamma(u) < \gamma_{\max}$ for every $u \in \mathbb{R}$. Let $t_0 < t < T$ be real times and let
$x$ be a real function of time, continuous on $(-\infty, T)$ and differentiable at $t$, such that
the integral defining the delay influx $\bar x(t)$ converges absolutely and
$x'(t) = F(x(t), \bar x(t)) - \gamma(x(t))\, x(t)$. If $x(t) > 0$, then
$x'(t) > -\gamma_{\max}\, x(t)$. Taking $x$ defined at every real time, of which only the times
before $T$ enter, and reading the absolute convergence as integrability of the delay kernel on
$[0, \infty)$, are introduced here. The proof uses only the positivity of $F$, the bound on
$\gamma$ and the equation at $t$; the model's restrictions, the times $t_0 < t < T$, the
continuity of $x$ and the convergence of the influx integral are the page's hypotheses and are
kept.

Source: as stated on the repository page `graph/roadmap/Biology/physiology/`
`hematopoietic-and-cellular-homeostasis/age-structured-maturation-and-distributed-delay/`
`delay-positive-state-derivative-bound.md`, which credits T. Cassidy, M. Craig and
A. R. Humphries, *Equivalences between age structured models and state dependent distributed
delay differential equations* (arXiv:1811.05930v2, Section 3, equations (3.1)–(3.2) and proof of
Proposition 3.1, Case 1, pp. 6–7) (not read; unverified). -/
theorem neg_γmax_mul_lt_deriv_of_pos (p : Parameters) (_hp : AdmissibleParameters p)
    (hF : ∀ u v, 0 < u → 0 < p.F (u, v)) (hγ : ∀ u, p.γ u < p.γmax) {T t : ℝ}
    (_ht₀ : p.t₀ < t) (_htT : t < T) {x : ℝ → ℝ} (_hcont : ContinuousOn x (Set.Iio T))
    (_hint : IntegrableOn (delayKernel p x t) (Set.Ici 0) volume)
    (hx : HasDerivAt x (p.F (x t, delayInflux p x t) - p.γ (x t) * x t) t) (hpos : 0 < x t) :
    -p.γmax * x t < deriv x t := by
  -- Only the positivity of `F`, the bound on `γ` and the equation at `t` are used: the influx is
  -- positive and the clearance term is less than `γmax x(t)`.
  rw [hx.deriv]
  have hinflux := hF (x t) (delayInflux p x t) hpos
  have hclear : p.γ (x t) * x t < p.γmax * x t := mul_lt_mul_of_pos_right (hγ (x t)) hpos
  linarith

end Domains.Biology.Physiology.McKendrickDelayDerivativeBound
