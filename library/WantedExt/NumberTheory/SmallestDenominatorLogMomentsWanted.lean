/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.SmallestDenominatorLimitLaw

/-!
# The log moments of smallest denominators

Statements from Jens Marklof, *The Log Moments of Smallest Denominators*,
INTEGERS 24 (2024), Article A55 (arXiv:2312.15303).

`q_min(x, δ)` is the smallest denominator of a rational number in the open
interval of length `δ` centred at `x`. The limit law of
`log q_min(x, δ) + ½ log δ` for uniformly random `x` has the explicit density
`η_log` of the paper's Equation (1.3).
-/

open Filter Topology MeasureTheory

namespace MetaMathlibExt

@[expose] public section

/-- **Upper bounds on the smallest denominator.** Let $x$ be a real number, let $\delta > 0$ be
real, let $q$ be a natural number and let $q_{\min}(x, \delta)$ be the smallest denominator. Then
$q_{\min}(x, \delta) \le q$ if and only if there are a positive integer $q' \le q$ and an integer
$p$ with $|x - p/q'| < \delta/2$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.1). -/
theorem smallestDenominator_le_iff (x : ℝ) {δ : ℝ} (hδ : 0 < δ) (q : ℕ) :
    smallestDenominator x δ ≤ q ↔ ∃ q' ≤ q, 0 < q' ∧ ∃ p : ℤ, |x - p / q'| < δ / 2 := by
  constructor
  · intro h
    exact ⟨_, h, smallestDenominator_spec x hδ⟩
  · rintro ⟨q', hq', hq0, p, hp⟩
    exact (smallestDenominator_le hq0 hp).trans hq'

/-- **Convergence of the log moments of smallest denominators.** Let $0 \le a \le b \le 1$ be
real numbers and let $n \ge 0$ be an integer. For real $x$ and $\delta > 0$ let
$q_{\min}(x, \delta)$ be the smallest positive integer $q$ such that some rational $p/q$ lies in
the open interval $(x - \delta/2, x + \delta/2)$, and let $\eta_{\log}$ be the log smallest
denominator density. Then, as $\delta \to 0^+$,
$$
\int_a^b \bigl(\log q_{\min}(x, \delta) + \tfrac12 \log \delta\bigr)^n \, dx \to \mu_n \, (b - a),
$$
where $\mu_n = \int_{-\infty}^{\infty} s^n \, \eta_{\log}(s) \, ds$.

The moment $\mu_n$ is an integral over the whole real line: $\eta_{\log}$ has mass $3/\pi^2$ on
$(-\infty, 0]$, so integrating only over $s \ge 0$ would give $\mu_0 = 1 - 3/\pi^2$ instead of
the correct limit $1$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Proposition 2 (`integers-2024-A55-prop-2`). -/
public theorem_wanted tendsto_integral_log_smallestDenominator_pow (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (n : ℕ) :
    Tendsto (fun δ => ∫ x in Set.Icc a b,
        (Real.log (smallestDenominator x δ) + Real.log δ / 2) ^ n)
      (𝓝[>] 0) (𝓝 ((∫ s, s ^ n * logSmallestDenominatorDensity s) * (b - a)))

end

end MetaMathlibExt
