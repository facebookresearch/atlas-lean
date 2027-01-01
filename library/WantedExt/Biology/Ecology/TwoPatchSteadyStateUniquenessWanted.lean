/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniqueness of positive steady states on a two-patch interval

A population diffusing on an interval made of two patches, with different growth laws and
diffusion rates on the two sides of an interface, has strictly increasing positive steady
states, and under convexity conditions on the growth potentials exactly one.
-/

public section

namespace WantedExt.Biology.Ecology.TwoPatchSteadyStateUniquenessWanted

open Set

/-- **Uniqueness of positive steady states on a two-patch interval.** Fix lengths $L^\pm > 0$ and
diffusion rates $d^\pm > 0$. A positive steady state is a function $u > 0$ on $[-L^-, L^+]$ with

$$
0 = d^- u_{xx} + f^-(u) \ \ (x \in (-L^-, 0)), \qquad 0 = d^+ u_{xx} + f^+(u) \ \ (x \in (0, L^+)),
$$

$u(0-) = u(0+)$, $d^- u_x(0-) = d^+ u_x(0+)$ and $u_x(-L^-) = u_x(L^+) = 0$. Here (`IsSol`) $u$ is a
real function that is continuous and positive on $[-L^-, L^+]$ (continuity at $0$ is
$u(0-) = u(0+)$) and twice continuously differentiable on each open patch, $u_{xx}$ is
`deriv (deriv u)`, $u_x(0-)$ and $u_x(0+)$ are its one-sided derivatives at $0$, and the end
conditions are its one-sided derivatives at $-L^-$ and $L^+$; values of $u$ off $[-L^-, L^+]$ do
not matter.

The standing assumptions SA are that $f^\pm$ is $C^1$ on $[0, \infty)$ and $C^2$ on $(0, \infty)$,
that $f^\pm(0) = 0 < (f^\pm)'(0)$, with the derivative taken within $[0, \infty)$, and that the
carrying capacities $K^- < K^+$ satisfy $f^\pm > 0$ on $(0, K^\pm)$ and $f^\pm < 0$ on
$(K^\pm, \infty)$. Let $F^\pm(u) = \frac{1}{d^\pm} \int_0^u f^\pm(s)\,ds$ and
$G^-(u) = F^-(u) - F^-(K^+)$. Assume SA. Then:

1. every positive steady state is strictly increasing on $[-L^-, L^+]$, takes values in
   $(K^-, K^+)$, and satisfies $u(-L^-) > K^-$ and $u(L^+) < K^+$;
2. if $\mathbf M^-$, $(f^-)' < 0$ on $[K^-, K^+]$, holds, or both $\mathbf{C1}^-$,
   $(\sqrt{G^-})'' \le 0$ on $(K^-, K^+)$, and $\mathbf{C2}^-$,
   $\big(G^- / ((G^-)')^2\big)'' \ge 0$ on $(K^-, K^+)$, hold, and if $\mathbf{C1}^+$,
   $(\sqrt{F^+})'' \le 0$ on $(K^-, K^+)$, and $\mathbf{C2}^+$, $\big(F^+ / ((F^+)')^2\big)'' \ge 0$
   on $(K^-, K^+)$, hold, then there is a positive steady state, and it is unique on
   $[-L^-, L^+]$;
3. for Richards growth $f^\pm(u) = r^\pm u\,(1 - (u/K^\pm)^{p^\pm})$ with $r^\pm, p^\pm > 0$,
   $0 < K^- < K^+$ and $d^+ > 0$ (parameters of their own, not those above), SA holds for every
   such growth function, $\mathbf M^-$ holds, $\mathbf{C1}^+$ holds for every $K^- \in (0, K^+)$,
   and $\mathbf{C2}^+$ holds for every $K^- \in (0, K^+)$ if and only if $p^+ \ge 1$; here
   $(u/K)^p$ is the real power;
4. so for logistic growth $f^\pm(u) = r^\pm u\,(1 - u/K^\pm)$, the case $p^\pm = 1$, there is a
   positive steady state, and it is unique on $[-L^-, L^+]$.

Item 3 is main's
`Domains.Biology.Ecology.TwoPatchDiffusionSteadyStates.richards_uniqueness_conditions`, stated
here in the same shapes, over its own variables, so that the statement covers the whole page.

Source: as stated on the repository page `graph/roadmap/Biology/population-dynamics/`
`structured-population-models-and-demography/matrix-population-models/`
`spatial-and-managed-populations/steady-states-of-diffusion-across-an-environmental-interface/`
`uniqueness-of-positive-steady-states-on-a-two-patch-interval.md`, which credits [P. de Leenheer,
J. S. MacDonald and S. Patel, *Unique steady states for population models in a heterogeneous
environment* (problem (pde)–(neumann), standing assumptions, Corollary 1, Theorems 1 and 2, Lemma
on Richards growth)][deleenheer2026unique] (not read; unverified). -/
public theorem_wanted positiveSteadyState_strictMonoOn_and_unique
    {dm dp Lm Lp Km Kp : ℝ} {fm fp : ℝ → ℝ}
    (hdm : 0 < dm) (hdp : 0 < dp) (hLm : 0 < Lm) (hLp : 0 < Lp)
    (hfm₁ : ContDiffOn ℝ 1 fm (Ici 0)) (hfp₁ : ContDiffOn ℝ 1 fp (Ici 0))
    (hfm₂ : ContDiffOn ℝ 2 fm (Ioi 0)) (hfp₂ : ContDiffOn ℝ 2 fp (Ioi 0))
    (hfm₀ : fm 0 = 0) (hfp₀ : fp 0 = 0)
    (hfm₀' : 0 < derivWithin fm (Ici 0) 0) (hfp₀' : 0 < derivWithin fp (Ici 0) 0)
    (hK : Km < Kp)
    (hfm_pos : ∀ u ∈ Ioo 0 Km, 0 < fm u) (hfp_pos : ∀ u ∈ Ioo 0 Kp, 0 < fp u)
    (hfm_neg : ∀ u, Km < u → fm u < 0) (hfp_neg : ∀ u, Kp < u → fp u < 0) :
    let Fm : ℝ → ℝ := fun u => (∫ s in (0 : ℝ)..u, fm s) / dm
    let Fp : ℝ → ℝ := fun u => (∫ s in (0 : ℝ)..u, fp s) / dp
    let Gm : ℝ → ℝ := fun u => Fm u - Fm Kp
    let IsSol : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun gm gp u =>
      ContinuousOn u (Icc (-Lm) Lp) ∧ (∀ x ∈ Icc (-Lm) Lp, 0 < u x) ∧
        ContDiffOn ℝ 2 u (Ioo (-Lm) 0) ∧ ContDiffOn ℝ 2 u (Ioo 0 Lp) ∧
        (∀ x ∈ Ioo (-Lm) 0, 0 = dm * deriv (deriv u) x + gm (u x)) ∧
        (∀ x ∈ Ioo 0 Lp, 0 = dp * deriv (deriv u) x + gp (u x)) ∧
        (∃ a b : ℝ, HasDerivWithinAt u a (Iic 0) 0 ∧ HasDerivWithinAt u b (Ici 0) 0 ∧
          dm * a = dp * b) ∧
        HasDerivWithinAt u 0 (Ici (-Lm)) (-Lm) ∧ HasDerivWithinAt u 0 (Iic Lp) Lp
    (∀ u, IsSol fm fp u → StrictMonoOn u (Icc (-Lm) Lp) ∧ (∀ x ∈ Icc (-Lm) Lp, u x ∈ Ioo Km Kp) ∧
      Km < u (-Lm) ∧ u Lp < Kp) ∧
    (((∀ u ∈ Icc Km Kp, deriv fm u < 0) ∨
        ((∀ u ∈ Ioo Km Kp, deriv (deriv fun v => √(Gm v)) u ≤ 0) ∧
          ∀ u ∈ Ioo Km Kp, 0 ≤ deriv (deriv fun v => Gm v / deriv Gm v ^ 2) u)) →
      (∀ u ∈ Ioo Km Kp, deriv (deriv fun v => √(Fp v)) u ≤ 0) →
      (∀ u ∈ Ioo Km Kp, 0 ≤ deriv (deriv fun v => Fp v / deriv Fp v ^ 2) u) →
      ∃ u, IsSol fm fp u ∧ ∀ v, IsSol fm fp v → EqOn v u (Icc (-Lm) Lp)) ∧
    (∀ rm' Km' pm' rp' Kp' pp' dp' : ℝ, 0 < rm' → 0 < Km' → 0 < pm' → 0 < rp' → Km' < Kp' →
      0 < pp' → 0 < dp' →
      let Rp : ℝ → ℝ := fun u => (∫ s in (0 : ℝ)..u, rp' * s * (1 - (s / Kp') ^ pp')) / dp'
      (∀ r K p : ℝ, 0 < r → 0 < K → 0 < p →
        ContDiffOn ℝ 1 (fun u => r * u * (1 - (u / K) ^ p)) (Ici 0) ∧
          (fun u => r * u * (1 - (u / K) ^ p)) 0 = 0 ∧
          0 < derivWithin (fun u => r * u * (1 - (u / K) ^ p)) (Ici 0) 0 ∧
          ContDiffOn ℝ 2 (fun u => r * u * (1 - (u / K) ^ p)) (Ioi 0) ∧
          (∀ u ∈ Ioo 0 K, 0 < r * u * (1 - (u / K) ^ p)) ∧ r * K * (1 - (K / K) ^ p) = 0 ∧
          ∀ u, K < u → r * u * (1 - (u / K) ^ p) < 0) ∧
      (∀ u ∈ Icc Km' Kp', deriv (fun u => rm' * u * (1 - (u / Km') ^ pm')) u < 0) ∧
      (∀ κ ∈ Ioo 0 Kp', ∀ u ∈ Ioo κ Kp', deriv (deriv fun v => √(Rp v)) u ≤ 0) ∧
      ((∀ κ ∈ Ioo 0 Kp', ∀ u ∈ Ioo κ Kp',
          0 ≤ deriv (deriv fun v => Rp v / deriv Rp v ^ 2) u) ↔ 1 ≤ pp')) ∧
    ∀ rm rp : ℝ, (∀ u, fm u = rm * u * (1 - u / Km)) → (∀ u, fp u = rp * u * (1 - u / Kp)) →
      ∃ u, IsSol fm fp u ∧ ∀ v, IsSol fm fp v → EqOn v u (Icc (-Lm) Lp)

end WantedExt.Biology.Ecology.TwoPatchSteadyStateUniquenessWanted
