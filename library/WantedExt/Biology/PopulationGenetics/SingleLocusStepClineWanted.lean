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
public import Mathlib.Analysis.Real.Sqrt

/-!
# A single-locus cline with dominance

The frequency and its derivative match across the environmental step. The differential
equation applies on the two open half-lines, not at the step itself.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.PopulationGenetics

/-- **Single-locus cline in a step environment.** Take positive selection intensity $\lambda$,
positive strengths $\alpha_+,\alpha_-$ and dominance $-1\le h\le 1$. Write $\alpha(x)$ for
$\alpha_+$ on $x\ge 0$ and $-\alpha_-$ on $x<0$. There is exactly one continuously
differentiable allele frequency $P:\mathbb R\to(0,1)$ satisfying

$$P''(x)=-\lambda\alpha(x)P(x)(1-P(x))(1+h-2hP(x))\quad(x\ne 0)$$

with limits $0$ at $-\infty$ and $1$ at $+\infty$ and with $P'$ tending to zero at both ends.
Put $a_\pm=\sqrt{\lambda\alpha_\pm}$ and $\phi(y,h)=3-2y+3h(1-y)^2$. The value $a_0=P(0)$
is the unique root in $(0,1)$ of $y^2\phi(y,h)=\alpha_+/(\alpha_++\alpha_-)$.

For $h<1$ put

$$F(y,h)=\frac{2+(1-3h)y+\sqrt{3}\sqrt{1-h}\sqrt{\phi(1-y,-h)}}{1-y}.$$

* On $x\ge 0$ for $h<1$, with $Z=F(a_0,h)\exp(xa_+\sqrt{1-h})$,
  $P(x)=1-6(1-h)/(Z+2(1-3h)+(1+3h)/Z)$.
* On $x<0$ for $h>-1$, with $Z=\exp(xa_-\sqrt{1+h})/F(1-a_0,-h)$,
  $P(x)=6(1+h)/((1-3h)Z+2(1+3h)+1/Z)$.

Write $A(u)=\sqrt{12/u-9}/2$ for the positive shift fixed by the value at the step.
For $h=1$ on $x\ge 0$ the formula is $P(x)=1-12/(9+4(xa_++A(1-a_0))^2)$;
for $h=-1$ on $x<0$ it is $P(x)=12/(9+4(xa_--A(a_0))^2)$.

The slope $P'(0)=\sqrt{\lambda/3}\sqrt{\alpha_+\alpha_{-}/(\alpha_++\alpha_-)}$ is independent
of $h$. At fixed sum of the strengths it is maximal for equal strengths and tends to zero
as either strength decreases to zero.

Source: ATLAS, *Single-locus cline with dominance in a step environment* (Model and Theorem).
The page cites [R. Bürger, *Two-locus clines on the real line with a step environment*
(preprint §3, Theorem 3.2 and Corollary 3.3)][burger2017stepclines] (not read; unverified). -/
theorem_wanted single_locus_step_cline (lam αPlus αMinus h : ℝ) (hlam : 0 < lam)
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) (hh : h ∈ Set.Icc (-1) 1) :
    let α (x : ℝ) := if 0 ≤ x then αPlus else -αMinus
    let isCline (P : ℝ → ℝ) :=
      (∀ x, P x ∈ Set.Ioo 0 1) ∧ Differentiable ℝ P ∧ Continuous (deriv P) ∧
      (∀ x, x ≠ 0 → HasDerivAt (deriv P)
        (-lam * α x * P x * (1 - P x) * (1 + h - 2 * h * P x)) x) ∧
      Tendsto P atBot (𝓝 0) ∧ Tendsto P atTop (𝓝 1) ∧
      Tendsto (deriv P) atBot (𝓝 0) ∧ Tendsto (deriv P) atTop (𝓝 0)
    let aPlus := √(lam * αPlus)
    let aMinus := √(lam * αMinus)
    let φ (y d : ℝ) := 3 - 2 * y + 3 * d * (1 - y) ^ 2
    let total := αPlus + αMinus
    let centre (y : ℝ) := y ∈ Set.Ioo 0 1 ∧ y ^ 2 * φ y h = αPlus / total
    let F (y d : ℝ) :=
      (2 + (1 - 3 * d) * y + √3 * √(1 - d) * √(φ (1 - y) (-d))) / (1 - y)
    let A (u : ℝ) := √(12 / u - 9) / 2
    let slope (u v : ℝ) := √(lam / 3) * √(u * v / (u + v))
    ∃ a₀, centre a₀ ∧ (∀ y, centre y → y = a₀) ∧
      ∃ P, isCline P ∧ (∀ Q, isCline Q → Q = P) ∧ P 0 = a₀ ∧
        (h < 1 → ∀ x : ℝ, 0 ≤ x →
          let Z := F a₀ h * Real.exp (x * aPlus * √(1 - h))
          P x = 1 - 6 * (1 - h) / (Z + 2 * (1 - 3 * h) + (1 + 3 * h) / Z)) ∧
        (-1 < h → ∀ x : ℝ, x < 0 →
          let Z := Real.exp (x * aMinus * √(1 + h)) / F (1 - a₀) (-h)
          P x = 6 * (1 + h) / ((1 - 3 * h) * Z + 2 * (1 + 3 * h) + 1 / Z)) ∧
        (h = 1 → ∀ x : ℝ, 0 ≤ x → P x = 1 - 12 / (9 + 4 * (x * aPlus + A (1 - a₀)) ^ 2)) ∧
        (h = -1 → ∀ x : ℝ, x < 0 → P x = 12 / (9 + 4 * (x * aMinus - A a₀) ^ 2)) ∧
        deriv P 0 = slope αPlus αMinus ∧
        slope αPlus αMinus ≤ slope (total / 2) (total / 2) ∧
        Tendsto (fun t => slope t (total - t)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun t => slope (total - t) t) (𝓝[>] 0) (𝓝 0)

end WantedExt.Biology.PopulationGenetics
