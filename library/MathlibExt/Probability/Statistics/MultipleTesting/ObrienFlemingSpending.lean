/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# The O'Brien–Fleming alpha-spending function

The Lan–DeMets alpha-spending function of O'Brien–Fleming type gives, at each information time
$t \in (0, 1]$, the share of the significance level $\alpha$ that a group sequential test may
have spent by then: $2 - 2\,\Phi(z_{\alpha/2}/\sqrt{t})$ for a two-sided test and
$1 - \Phi(z_\alpha/\sqrt{t})$ for a one-sided one, where $\Phi$ is the standard normal
distribution function and $z_p = \Phi^{-1}(1 - p)$. It spends nothing at $t = 0$.

## Main definitions

* `obrienFlemingSpendingFun oneSided α t`: the spending function, defined for every real $\alpha$
  and $t$: $0$ at every $t \le 0$ and the formula at every $t > 0$, beyond $1$ included.
* `obrienFlemingSpending oneSided α _hα`: the same function, with its values on $[0, 1]$.

## Main statements

* `obrienFlemingSpendingFun_of_nonpos` and `obrienFlemingSpendingFun_of_pos`: the values of
  `obrienFlemingSpendingFun` at nonpositive and at positive times.

## Implementation notes

`obrienFlemingSpending` is derived from `obrienFlemingSpendingFun` and its two lemmas. Its
hypothesis on $\alpha$ stays because the statement restricts $\alpha$ to significance levels,
although the construction needs no bound on $\alpha$. The quantile is the generalized inverse
`cdfQuantile` of `MathlibExt.Probability.Quantile`.
-/

public section

open ProbabilityTheory

namespace MathlibExt.Probability.Statistics.MultipleTesting

/-- **O'Brien–Fleming-type spending function, for every level.** For a real number $\alpha$ and
a time $t$, let $\Phi$ be the standard normal distribution function and
$z = \Phi^{-1}(1 - \alpha/2)$, or $z = \Phi^{-1}(1 - \alpha)$ in the one-sided case, where
$\Phi^{-1}(u) = \inf\{x : u \le \Phi(x)\}$ for $0 < u < 1$ and $\Phi^{-1}(u) = 0$ for every other
$u$. The function is $0$ at $t \le 0$, and $2 - 2\,\Phi(z/\sqrt{t})$, or $1 - \Phi(z/\sqrt{t})$ in
the one-sided case, at $t > 0$. It is defined for every real $\alpha$, not only for significance
levels.

Source: introduced here; for $0 < \alpha < 1$ (two-sided) or $0 < \alpha < 1/2$ (one-sided), its
values for $0 \le t \le 1$ are those of the O'Brien–Fleming-type alpha-spending function. -/
noncomputable def obrienFlemingSpendingFun (oneSided : Bool) (α t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    if oneSided then
      1 - cdf (gaussianReal 0 1)
        (cdfQuantile (gaussianReal 0 1) (if oneSided then 1 - α else 1 - α / 2) / Real.sqrt t)
    else
      2 - 2 * cdf (gaussianReal 0 1)
        (cdfQuantile (gaussianReal 0 1) (if oneSided then 1 - α else 1 - α / 2) / Real.sqrt t)

/-- **O'Brien–Fleming spending function at nonpositive times.** For every real number $\alpha$,
the O'Brien–Fleming-type spending function is $0$ at every time $t \le 0$.

Source: derived here from the definition. -/
theorem obrienFlemingSpendingFun_of_nonpos (oneSided : Bool) (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    obrienFlemingSpendingFun oneSided α t = 0 :=
  ite_eq_left ht

/-- **O'Brien–Fleming spending function at positive times.** For every real number $\alpha$ and
every time $t > 0$, the O'Brien–Fleming-type spending function is $1 - \Phi(z/\sqrt{t})$ in the
one-sided case and $2 - 2\,\Phi(z/\sqrt{t})$ otherwise. Here $\Phi$ is the standard normal
distribution function and $z = \Phi^{-1}(1 - \alpha)$ in the one-sided case,
$z = \Phi^{-1}(1 - \alpha/2)$ otherwise, where $\Phi^{-1}(u) = \inf\{x : u \le \Phi(x)\}$ for
$0 < u < 1$ and $\Phi^{-1}(u) = 0$ for every other $u$.

Source: derived here from the definition. -/
theorem obrienFlemingSpendingFun_of_pos (oneSided : Bool) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    obrienFlemingSpendingFun oneSided α t =
      if oneSided then
        1 - cdf (gaussianReal 0 1)
          (cdfQuantile (gaussianReal 0 1) (if oneSided then 1 - α else 1 - α / 2) / Real.sqrt t)
      else
        2 - 2 * cdf (gaussianReal 0 1)
          (cdfQuantile (gaussianReal 0 1) (if oneSided then 1 - α else 1 - α / 2) /
            Real.sqrt t) :=
  ite_eq_right (not_le.mpr ht)

/-- **Lan–DeMets O'Brien–Fleming-type alpha-spending function.** Let `Φ` be the standard
normal cdf. For `oneSided = false` and `0 < α < 1`, set `z = Φ⁻¹(1 - α / 2)` and define
`f(0) = 0` and `f(t) = 2 - 2 * Φ(z / √t)` for `0 < t ≤ 1`. For `oneSided = true` and
`0 < α < 1 / 2`, set `z = Φ⁻¹(1 - α)` and instead define `f(t) = 1 - Φ(z / √t)` at
positive information times, again with `f(0) = 0`.

Only the values on `[0, 1]` are fixed; values outside `[0, 1]` are unconstrained. The quantile
is the generalized inverse `cdfQuantile`.

Sources: K. K. G. Lan and D. L. DeMets, "Discrete sequential boundaries for clinical trials",
Biometrika 70(3) (1983), 659–663, Section 3, https://doi.org/10.1093/biomet/70.3.659;
C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical Trials*
(2000), Chapter 7, https://doi.org/10.1201/9780367805326. -/
noncomputable def obrienFlemingSpending (oneSided : Bool) (α : ℝ)
    (_hα : α ∈ Set.Ioo (0 : ℝ) (if oneSided then 1 / 2 else 1)) :
    let Φ := cdf (gaussianReal 0 1)
    let z := cdfQuantile (gaussianReal 0 1) (if oneSided then 1 - α else 1 - α / 2)
    {f : ℝ → ℝ // f 0 = 0 ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        f t = if oneSided then 1 - Φ (z / Real.sqrt t) else 2 - 2 * Φ (z / Real.sqrt t)} :=
  ⟨obrienFlemingSpendingFun oneSided α, obrienFlemingSpendingFun_of_nonpos oneSided α le_rfl,
    fun _ ht => obrienFlemingSpendingFun_of_pos oneSided α ht.1⟩

end MathlibExt.Probability.Statistics.MultipleTesting
