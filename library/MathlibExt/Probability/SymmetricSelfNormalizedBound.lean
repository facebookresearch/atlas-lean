/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.CauchySelfNormalizedBoundAIMProbabilityProblem23

/-!
# A time-uniform self-normalized bound for symmetric increments

For independent real random variables `X₀, X₁, …`, each with a law invariant under negation, with
`S_t = ∑_{i < t} X_i` and `V_t = ∑_{i < t} X_i²`, and all `m, x ≥ 0`,
`P(∃ t, S_t / (V_t + m) > x) ≤ exp(-2 m x²)` (`measure_exists_lt_div_le_of_symmetric`). No moment
of the `X_i` is assumed. For i.i.d. standard Cauchy increments this is
`cauchySelfNormalizedBound_holds`.

## Implementation notes

The proof is that of the Cauchy case, whose steps hold for any symmetric laws: by de la Peña's
one-step bound `E[exp(λ X - λ² X² / 2)] ≤ 1` for a symmetric `X`
(`integral_stepFactor_comp_le_one`), the process `exp(2 x S_t - 2 x² (V_t + m))` is a
supermartingale (`supermartingale_expProcess_shift`), and Ville's maximal inequality bounds the
probability that it ever reaches `1` (`measure_exists_lt_div_le_of_supermartingale`). These
lemmas are in `MathlibExt.Probability.CauchySelfNormalizedBoundAIMProbabilityProblem23`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory MathlibExt.Probability.CauchySelfNormalizedBoundAIMProbabilityProblem23Wanted

namespace ProbabilityTheory

/-- **A time-uniform self-normalized bound for symmetric increments.** Let $X_0, X_1, \dots$ be
independent real random variables on a probability space, each with a symmetric law: $-X_i$ has
the same law as $X_i$. Let $S_t = \sum_{i < t} X_i$ and $V_t = \sum_{i < t} X_i^2$, so that
$S_0 = V_0 = 0$. Then for all real $m \ge 0$ and $x \ge 0$,
$$P\left(\exists t \in \mathbb{N},\ \frac{S_t}{V_t + m} > x\right) \le e^{-2 m x^2},$$
where the ratio is read as $0$ when $V_t + m = 0$. No moment of the $X_i$ is assumed.

Source: derived here, except that for i.i.d. standard Cauchy increments it is AimPL: Stein's
method and applications in high-dimensional statistics, Problem 1.15 (remark: the inequality is
Example 4 of arXiv:1808.03204 and holds for any symmetric increments) (not read; unverified);
resolution: S. R. Howard,
A. Ramdas, J. McAuliffe and J. Sekhon, Time-uniform Chernoff bounds via nonnegative
supermartingales, Probab. Surv. 17 (2020), 257-317, arXiv:1808.03204, Example 5 (Cauchy
increments) of arXiv v8, eq. (4.24) (Example 4 in the version the AimPL remark cites): for i.i.d.
standard Cauchy increments and any x, m > 0, P(∃ t ∈ ℕ : S_t / ([S]_t + m) ≥ x) ≤ exp(-2 m x²),
[S]_t = ∑ ΔS_i², from de la Peña's bound for conditionally symmetric increments (Lemma 3(d)) and
Corollary 6 (not read; unverified). Background: V. H. de la Peña, A general class of exponential
inequalities for martingales and ratios, Ann. Probab. 27 (1999), no. 1, 537-564 (not read;
unverified). -/
theorem measure_exists_lt_div_le_of_symmetric {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hsymm : ∀ i, μ.map (fun ω => -X i ω) = μ.map (X i))
    (m x : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    μ {ω | ∃ t : ℕ,
        x < (∑ i ∈ Finset.range t, X i ω) / (∑ i ∈ Finset.range t, X i ω ^ 2 + m)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * x ^ 2)) :=
  measure_exists_lt_div_le_of_supermartingale μ X hmeas m x hm hx
    (supermartingale_expProcess_shift μ X (fun i => (hmeas i).stronglyMeasurable) hindep hsymm
      (2 * x) m hm)
    (integral_stepFactor_comp_le_one μ (X 0) (hmeas 0) (hsymm 0) (2 * x))

end ProbabilityTheory
