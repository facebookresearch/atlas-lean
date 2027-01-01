/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.RareSuddenMutationsWanted

open Set Filter Topology

/-- **Expected frequencies of two quasispecies under rare sudden mutations.**
Let $f_0 > f_1 > 0$, $\sigma = f_0 - f_1$, $0 < \gamma_i \le 1$,
$\lambda_i \ge 0$, and $m_i = \lambda_i\gamma_i$, for $i=0,1$.
For $x \in [0,1]$ and $t \ge 0$, let $u(x,t)$ be the continuous mild solution of
$\partial_t u + \sigma x(1-x)\partial_x u = \mathcal J u$, $u(x,0)=x$, where
$\mathcal J u(y,s) = \lambda_0 f_0(u(y+\gamma_0(1-y),s)-u(y,s))
+ \lambda_1 f_1(u((1-\gamma_1)y,s)-u(y,s))$.
Precisely, with $R(x,t)=x e^{-\sigma t}/(1-x(1-e^{-\sigma t}))$, the mild condition is
$u(x,t)=R(x,t)+\int_0^t \mathcal J u(R(x,t-s),s)\,ds$.
Let $X(x,0)=x$ and $\partial_t X=-\sigma X(1-X)+m_0f_0(1-X)-m_1f_1X$,
with the time derivative taken within $[0,\infty)$, including at $t=0$.

Then $X(x,t)\le u(x,t)\le 1$, and there is a function $\bar u$ such that
$u(x,t)\to\bar u(x)$ as $t\to\infty$ for every $x\in[0,1]$.
The limit is constant if $m_1>0$, or if $m_1=0$ and $m_0\ge\sigma/f_0$.
If $m_0=0<m_1$, then $\bar u(x)=0$ and
$\frac{x e^{-(\sigma+m_1f_1)t}}{1-\frac{\sigma x}{\sigma+m_1f_1}
(1-e^{-(\sigma+m_1f_1)t})}\le u(x,t)\le
\frac{x e^{-\sigma t}}{1-x(1-e^{-\sigma t})}$.
If $m_1=0$ and $m_0\ge\sigma/f_0$, then $\bar u(x)=1$;
when $m_0>\sigma/f_0$,
$u(x,t)\ge 1-\frac{1-x}{1+\frac{\sigma(1-x)}{m_0f_0-\sigma}
(e^{(m_0f_0-\sigma)t}-1)}$, and when $m_0=\sigma/f_0$,
$u(x,t)\ge 1-\frac{1-x}{1+\sigma(1-x)t}$.
All bounds include both spatial endpoints and all nonnegative times.
Zero mutation rates are allowed; the fair-mutation conclusion requires $m_1>0$.
This statement concerns the two-type proposition, rather than the separate general-simplex
stochastic well-posedness and mild/viscosity solution results.

Source: Anna Lisa Amadori, Antonella Calzolari, Roberto Natalini and Barbara Torti,
"Rare mutations in evolutionary dynamics", Journal of Differential Equations 259 (2015),
6191–6214, https://doi.org/10.1016/j.jde.2015.07.021;
arXiv:1211.4170, Definition 3.1 and Propositions 4.2–4.5,
https://doi.org/10.48550/arXiv.1211.4170. -/
public theorem_wanted expected_frequencies_rare_sudden_mutations
    (f₀ f₁ lam₀ lam₁ γ₀ γ₁ σ m₀ m₁ : ℝ)
    (hf : f₁ < f₀) (hf₁ : 0 < f₁)
    (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ 1) (hγ₁ : 0 < γ₁ ∧ γ₁ ≤ 1)
    (hlam₀ : 0 ≤ lam₀) (hlam₁ : 0 ≤ lam₁)
    (hσ : σ = f₀ - f₁) (hm₀ : m₀ = lam₀ * γ₀) (hm₁ : m₁ = lam₁ * γ₁)
    (u X : ℝ → ℝ → ℝ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Ici 0))
    (hu_mild :
      let R : ℝ → ℝ → ℝ := fun x t =>
        x * Real.exp (-σ * t) / (1 - x * (1 - Real.exp (-σ * t)))
      ∀ x ∈ Icc 0 1, ∀ t ∈ Ici 0,
        u x t = R x t + ∫ s in (0 : ℝ)..t,
          let y := R x (t - s)
          lam₀ * f₀ * (u (y + γ₀ * (1 - y)) s - u y s) +
            lam₁ * f₁ * (u ((1 - γ₁) * y) s - u y s))
    (hX₀ : ∀ x ∈ Icc 0 1, X x 0 = x)
    (hX_ode : ∀ x ∈ Icc 0 1, ∀ t ∈ Ici 0,
      HasDerivWithinAt (X x)
        (-σ * X x t * (1 - X x t) + m₀ * f₀ * (1 - X x t) - m₁ * f₁ * X x t)
        (Ici 0) t) :
    (∀ x ∈ Icc 0 1, ∀ t ∈ Ici 0, X x t ≤ u x t ∧ u x t ≤ 1) ∧
      ∃ ū : ℝ → ℝ,
        (∀ x ∈ Icc 0 1, Tendsto (u x) atTop (𝓝 (ū x))) ∧
        ((0 < m₁ ∨ (m₁ = 0 ∧ σ / f₀ ≤ m₀)) →
          ∃ c : ℝ, ∀ x ∈ Icc 0 1, ū x = c) ∧
        ((m₀ = 0 ∧ 0 < m₁) →
          (∀ x ∈ Icc 0 1, ū x = 0) ∧
          (∀ x ∈ Icc 0 1, ∀ t ∈ Ici 0,
            x * Real.exp (-(σ + m₁ * f₁) * t) /
                (1 - σ * x / (σ + m₁ * f₁) *
                  (1 - Real.exp (-(σ + m₁ * f₁) * t))) ≤ u x t ∧
            u x t ≤ x * Real.exp (-σ * t) /
              (1 - x * (1 - Real.exp (-σ * t))))) ∧
        ((m₁ = 0 ∧ σ / f₀ ≤ m₀) →
          (∀ x ∈ Icc 0 1, ū x = 1) ∧
          ((σ / f₀ < m₀) → ∀ x ∈ Icc 0 1, ∀ t ∈ Ici 0,
            1 - (1 - x) /
              (1 + σ * (1 - x) / (m₀ * f₀ - σ) *
                (Real.exp ((m₀ * f₀ - σ) * t) - 1)) ≤ u x t) ∧
          ((m₀ = σ / f₀) → ∀ x ∈ Icc 0 1, ∀ t ∈ Ici 0,
            1 - (1 - x) / (1 + σ * (1 - x) * t) ≤ u x t))

end WantedExt.Biology.RareSuddenMutationsWanted
