/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Continuous-maturity model of cytokine-regulated cell differentiation

Mature cells regulate stem cells and progenitors, the latter distributed along a maturity
variable, through a cytokine signal. Stem cells self-renew at a net rate depending on the mature
cells; progenitors mature at a speed depending on maturity and on the mature cells, and
proliferate at a rate depending on maturity; cells leaving at the maximal maturity become mature
cells, which do not divide and die at a constant rate.

## Main definitions

* `cytokineSignal`: the cytokine signal `s = 1 / (1 + k v)` of `v` mature cells.
* `IsSolution`: classical solutions of the model with nonnegative initial data.

## Conventions

* `u x t` is the progenitor density at maturity `x` and time `t`, and `xstar` is the maximal
  maturity `x*`.
* A classical solution has `(x, t) ↦ u x t` of class `C¹` on `[0, x*] × [0, ∞)`, and `w`, `v`
  continuous on `[0, ∞)`; the equations hold for `t > 0`, the transport equation for
  `0 < x < x*`, each with the derivatives it involves.
* The page's standing assumptions on `α`, `g` and `p` (bounded `g_x` and `g_xx`, `p` of class
  `C¹`, `α` continuous and decreasing with values in `[α_∞, α(0)]` and limit `α_∞ < 0`, and
  `0 < g_- ≤ g ≤ g_+`) are hypotheses of its results and are not part of the definitions.
-/

public section

namespace Domains.Biology.Dynamics.ContinuousMaturityHematopoiesis

/-- **Cytokine signal.** Mature cells, $v$ of them, regulate the system through the cytokine
signal $s = 1/(1 + k v)$.

Allowing any real $k$ and $v$, with $1/0$ read as $0$, is introduced here. Source's version, as
on the page: $v \ge 0$ is a number of mature cells and $k > 0$, which the page leaves implicit in
saying that $s$ decreases to $0$ as $v \to \infty$.

Source: as defined on the repository page *Continuous-maturity model of cytokine-regulated cell
differentiation*
(`continuous-maturity-model-of-cytokine-regulated-cell-differentiation.md` in
`structured-and-delay-models-of-hematopoiesis` under
`graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics`), which credits [M. Doumic,
A. Marciniak-Czochra, B. Perthame and J. P. Zubelli, *A Structured Population Model of Cell
Differentiation* (Section 1)][doumic2010structured]
(not read; unverified). -/
@[expose] noncomputable def cytokineSignal (k v : ℝ) : ℝ := 1 / (1 + k * v)

/-- **Continuous-maturity model.** Let $v(t)$ be the number of mature cells, $w(t)$ the number
of stem cells and $u(x, t)$ the density of progenitors at maturity $x \in [0, x^*]$. Stem cells
self-renew at net rate $\alpha(v)$; progenitors mature at speed $g(x, v)$ while proliferating
at rate $p(x)$; cells leaving at $x^*$ become mature cells, which do not divide and die at rate
$\mu$. A triple $(w, u, v)$ solves the model with nonnegative initial data $w_0$, $u_0$, $v_0$
when

* $w(0) = w_0 \ge 0$, $u(x, 0) = u_0(x) \ge 0$ for $x \in [0, x^*]$, and $v(0) = v_0 \ge 0$;
* $(x, t) \mapsto u(x, t)$ is of class $C^1$ on $[0, x^*] \times [0, \infty)$, and $w$, $v$ are
  continuous on $[0, \infty)$;
* $dw/dt = \alpha(v)\, w$ and $dv/dt = g(x^*, v)\, u(x^*, t) - \mu v$ for $t > 0$;
* $\partial_t u + \partial_x[g(x, v)\, u] = p(x)\, u$ for $0 < x < x^*$ and $t > 0$;
* $u(0, t) = w(t)$ for $t \ge 0$.

Reading the model as classical solutions, with the regularity and the ranges of $t$ and $x$
listed above, is introduced here, as is allowing any rates $\alpha$, $g$, $p$, $\mu$ and any
$x^*$; the page's assumptions on $\alpha$, $g$ and $p$ are hypotheses of its results, not part of
this definition. Source's version, as on the page: $g_x$ and $g_{xx}$ bounded, $p \in C^1$,
$\alpha$ continuous and decreasing with values in $[\alpha_\infty, \alpha(0)]$ and
$\alpha(v) \to \alpha_\infty < 0$ as $v \to \infty$ (the source's (25)), and
$0 < g_- \le g \le g_+$.

Source: as defined on the repository page *Continuous-maturity model of cytokine-regulated cell
differentiation*
(`continuous-maturity-model-of-cytokine-regulated-cell-differentiation.md` in
`structured-and-delay-models-of-hematopoiesis` under
`graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics`), which credits [M. Doumic,
A. Marciniak-Czochra, B. Perthame and J. P. Zubelli, *A Structured Population Model of Cell
Differentiation* (Section 1)][doumic2010structured]
(not read; unverified). -/
structure IsSolution (α : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (μ xstar w₀ : ℝ) (u₀ : ℝ → ℝ)
    (v₀ : ℝ) (w : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ) : Prop where
  /-- The number of stem cells starts at $w_0$. -/
  initial_w : w 0 = w₀
  /-- The progenitor density starts at $u_0$ on $[0, x^*]$. -/
  initial_u : ∀ x ∈ Set.Icc 0 xstar, u x 0 = u₀ x
  /-- The number of mature cells starts at $v_0$. -/
  initial_v : v 0 = v₀
  /-- The initial number of stem cells is nonnegative. -/
  nonneg_w₀ : 0 ≤ w₀
  /-- The initial progenitor density is nonnegative on $[0, x^*]$. -/
  nonneg_u₀ : ∀ x ∈ Set.Icc 0 xstar, 0 ≤ u₀ x
  /-- The initial number of mature cells is nonnegative. -/
  nonneg_v₀ : 0 ≤ v₀
  /-- The progenitor density is of class $C^1$ on $[0, x^*] \times [0, \infty)$. -/
  contDiffOn_u : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => u q.1 q.2) (Set.Icc 0 xstar ×ˢ Set.Ici 0)
  /-- The number of stem cells is continuous on $[0, \infty)$. -/
  continuousOn_w : ContinuousOn w (Set.Ici 0)
  /-- The number of mature cells is continuous on $[0, \infty)$. -/
  continuousOn_v : ContinuousOn v (Set.Ici 0)
  /-- The stem-cell equation $dw/dt = \alpha(v)\, w$ holds for $t > 0$. -/
  stem : ∀ t, 0 < t → HasDerivAt w (α (v t) * w t) t
  /-- The mature-cell equation $dv/dt = g(x^*, v)\, u(x^*, t) - \mu v$ holds for $t > 0$. -/
  mature : ∀ t, 0 < t → HasDerivAt v (g xstar (v t) * u xstar t - μ * v t) t
  /-- The transport equation $\partial_t u + \partial_x[g(x, v)\, u] = p(x)\, u$ holds for
  $0 < x < x^*$ and $t > 0$, with both partial derivatives given as derivative values. -/
  transport : ∀ x ∈ Set.Ioo 0 xstar, ∀ t, 0 < t → ∃ uₜ fₓ : ℝ,
    HasDerivAt (fun s => u x s) uₜ t ∧ HasDerivAt (fun y => g y (v t) * u y t) fₓ x ∧
      uₜ + fₓ = p x * u x t
  /-- The boundary condition $u(0, t) = w(t)$ holds for $t \ge 0$. -/
  boundary : ∀ t, 0 ≤ t → u 0 t = w t

end Domains.Biology.Dynamics.ContinuousMaturityHematopoiesis
