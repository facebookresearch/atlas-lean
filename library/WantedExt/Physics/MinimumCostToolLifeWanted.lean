/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr

/-! # Minimum-cost cutting speed and tool life -/

namespace WantedExt.Physics

/-- **Minimum-cost cutting speed and tool life.** Take real parameters $\lambda,C,c_0>0$,
$0<n<1$ and $t_c,c_t\ge 0$, not both zero. For a fixed cut at speed $v>0$, let the cutting
time be $\lambda/v$ and the tool life be $T(v)=(C/v)^{1/n}$. With machine and labour rate
$c_0$, change time $t_c$ and tool cost $c_t$ per change, set

$$c(v)=c_0\frac{\lambda}{v}+(c_0t_c+c_t)\frac{\lambda/v}{T(v)}.$$

For every $v>0$, $T(v)>0$ and $vT(v)^n=C$. Set $T_{\ast}=(1/n-1)(t_c+c_t/c_0)$ and
$v_{\ast}=C/T_{\ast}^n$. Both are positive, $T(v_{\ast})=T_{\ast}$ and $v_{\ast}$ minimizes
$c$ over positive speeds: $c(v_{\ast})\le c(v)$ for all $v>0$.

Source: [Y. Koren, *The Optimal Locus Approach With Machining Applications*
(§2, pp. 260–261, Eqs. (1)–(6))][koren1989locus] for the cost, fixed-feed turning time and
minimum-cost speed. In (5)–(6) the exponent on speed corresponds to $1/n$ here and the constant
to $C^{1/n}$. The power law on all positive speeds is a model assumption.

Source: [Purdue University, *Formulas for the Final Exam of ME363*
(Fall 2024, PDF p. 2)][purdue2024me363] for Taylor's law and the minimum-cost life.
The cost here omits the sheet's handling term. -/
public theorem_wanted minimumCostToolLife {ℓ C n c₀ tc ct : ℝ}
    (hℓ : 0 < ℓ) (hC : 0 < C) (hn : 0 < n) (hn₁ : n < 1) (hc₀ : 0 < c₀)
    (htc : 0 ≤ tc) (hct : 0 ≤ ct) (hchange : 0 < tc ∨ 0 < ct) :
    let life (v : ℝ) := (C / v) ^ (1 / n)
    let cost (v : ℝ) := c₀ * (ℓ / v) + (c₀ * tc + ct) * ((ℓ / v) / life v)
    let Topt := (1 / n - 1) * (tc + ct / c₀)
    let vopt := C / Topt ^ n
    (∀ v : ℝ, 0 < v → 0 < life v ∧ v * life v ^ n = C) ∧
    0 < Topt ∧ 0 < vopt ∧ life vopt = Topt ∧ IsMinOn cost (Set.Ioi 0) vopt

end WantedExt.Physics
