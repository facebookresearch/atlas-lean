/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Inequality.JonesKimEntrepreneurs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Growth and creative destruction on the balanced growth path

In the general equilibrium of the model of entrepreneurs with geometric Brownian productivity
(`Domains.Economics.Inequality.JonesKimEntrepreneurs`), researchers move every variety up a
quality ladder, and each implemented idea destroys the position of an entrepreneur. This file
shows that when researchers are a constant share of the workforce and the mean human capital of
entrepreneurs is constant, the rate of creative destruction is
$\delta = \lambda (1 - \bar z)\, \bar s \bar L$ and output grows at the rate
$\lambda (1 - \bar z)\, \bar s \bar L \log \gamma$.

## Main results

* `delta_eq_and_output_growth_eq`: the rate of creative destruction and the growth rate of output
  when the research share and the mean human capital are constant.

## References

* [C. I. Jones and J. Kim, *A Schumpeterian model of top income inequality* (Section IV.D (the
  labor constraint (21) and the innovation rate (22) and (23)), Proposition 4 (the output equation
  (24)), and Proposition 5 with (28) and (29))][jones2018schumpeterian] (not read; unverified)
-/

public section

namespace Domains.Economics.Inequality.JonesKim.Entrepreneurs

open Real

/-- **Growth and creative destruction on the balanced growth path.** In the general equilibrium
of the model of entrepreneurs with geometric Brownian productivity, a fixed population $\bar N$
consists of production workers $L_t$, researchers $R_t$ and a unit measure of entrepreneurs,
so $L_t + R_t + 1 = \bar N$; write $\bar L = \bar N - 1$. Researchers find new ideas
at Poisson rate $\lambda > 0$ each, and a fraction $\bar z \in [0, 1)$ of new ideas is blocked.
Each implemented idea moves every variety up the quality ladder by the factor $\gamma > 1$, so
the rung $n_t$ satisfies $\dot n_t = \lambda (1 - \bar z) R_t$, and the rate $\delta$ of creative
destruction of the entrepreneurs equals $\dot n_t$ at every $t$. Output is
$Y_t = \gamma^{n_t} X_t^\alpha L_t$, with $\alpha$ a constant and $X_t > 0$ the mean of
entrepreneurs' human capital. If researchers are a constant share $R_t = \bar s \bar L$ with
$0 < \bar s < 1$, and $X_t$ is constant, so that $L_t$ is constant too, then

$$\delta = \lambda (1 - \bar z)\, \bar s \bar L, \qquad
\frac{\dot Y_t}{Y_t} = \lambda (1 - \bar z)\, \bar s \bar L \log \gamma \quad
\text{for every } t \text{ when } \bar N > 1.$$

For $\bar N = 1$, output is identically zero, and the displayed quotient is zero only by the
convention $0 / 0 = 0$, not an ordinary growth rate.

The hypotheses $\lambda > 0$ and $\bar z \in [0, 1)$ are the page's; the proof does not use them,
since both rates follow from the labor constraint and the law of motion of the rung alone. The
hypothesis $X_t > 0$, which $\dot Y_t / Y_t$ needs, is made explicit here: the page's $X_t$ is a
mean of entrepreneurs' human capital, which the model keeps at least $x_0 > 0$.

Source: as stated on the repository page *Growth and creative destruction on the balanced
growth path* (`growth-and-creative-destruction-on-the-balanced-growth-path.md` in the folder
`top-income-inequality-from-creative-destruction` of
`graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution`), which credits
[C. I. Jones and J. Kim, *A Schumpeterian model of top income inequality* (Section IV.D (the
labor constraint (21) and the innovation rate (22) and (23)), Proposition 4 (the output equation
(24)), and Proposition 5 with (28) and (29))][jones2018schumpeterian] (not read; unverified). -/
theorem delta_eq_and_output_growth_eq (M : Entrepreneurs) {Nbar lam zbar sbar γ α : ℝ}
    {n R L X : ℝ → ℝ} (_hlam : 0 < lam) (_hz : zbar ∈ Set.Ico 0 1) (hs : sbar ∈ Set.Ioo 0 1)
    (hγ : 1 < γ) (hpop : ∀ t, L t + R t + 1 = Nbar)
    (hn : ∀ t, HasDerivAt n (lam * (1 - zbar) * R t) t) (hδ : ∀ t, deriv n t = M.δ)
    (hR : ∀ t, R t = sbar * (Nbar - 1)) (hX : ∀ t, X t = X 0) (hX₀ : 0 < X 0) :
    M.δ = lam * (1 - zbar) * (sbar * (Nbar - 1)) ∧
      ∀ t, deriv (fun s => γ ^ n s * X s ^ α * L s) t / (γ ^ n t * X t ^ α * L t) =
        lam * (1 - zbar) * (sbar * (Nbar - 1)) * Real.log γ := by
  -- With a constant research share the workforce is constant, so output is `γ ^ n_t` times a
  -- constant, nonzero unless the workforce is empty, and its growth rate is `log γ` times `ṅ_t`.
  have hLc (t : ℝ) : L t = (1 - sbar) * (Nbar - 1) := by
    have := hpop t
    rw [hR t] at this
    linarith
  refine ⟨by rw [← hδ 0, (hn 0).deriv, hR 0], fun t => ?_⟩
  by_cases h0 : Nbar - 1 = 0
  · -- With no production workers output vanishes, and so do both sides.
    have hY : (fun s => γ ^ n s * X s ^ α * L s) = fun _ => 0 := by
      funext s
      rw [hLc s, h0]
      ring
    rw [hY, hLc t, h0]
    simp
  set C := X 0 ^ α * ((1 - sbar) * (Nbar - 1)) with hC
  have hC0 : C ≠ 0 :=
    mul_ne_zero (rpow_pos_of_pos hX₀ α).ne' (mul_ne_zero (by linarith [hs.2]) h0)
  have hY : (fun s => γ ^ n s * X s ^ α * L s) = fun s => γ ^ n s * C := by
    funext s
    rw [hX s, hLc s, hC, mul_assoc]
  have hd : HasDerivAt (fun s => γ ^ n s * C)
      (Real.log γ * (lam * (1 - zbar) * R t) * γ ^ n t * C) t :=
    ((hn t).const_rpow (zero_lt_one.trans hγ)).mul_const C
  have hγt : 0 < γ ^ n t := rpow_pos_of_pos (zero_lt_one.trans hγ) _
  have hB : γ ^ n t * X t ^ α * L t ≠ 0 := by
    rw [hX t, hLc t, mul_assoc]
    exact mul_ne_zero hγt.ne' hC0
  rw [hY, hd.deriv, div_eq_iff hB, hX t, hLc t, hR t, hC]
  ring

end Domains.Economics.Inequality.JonesKim.Entrepreneurs
