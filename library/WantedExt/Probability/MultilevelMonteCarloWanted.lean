/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Complexity of multilevel Monte Carlo

A target statement: Giles' complexity theorem for the multilevel Monte Carlo estimator
`Y = ∑_{ℓ=0}^L Y_ℓ` on the steps `h_ℓ = M^{-ℓ} T`. If the bias of the level `ℓ` approximation
decays like `h_ℓ^α`, the variance of the level `ℓ` estimator built from `N_ℓ` samples is at most
`c₂ N_ℓ⁻¹ h_ℓ^β` and its cost at most `c₃ N_ℓ h_ℓ⁻¹`, then a root mean square error `ε` is reached
at cost `O(ε^{-2})`, `O(ε^{-2} (log ε)^2)` or `O(ε^{-2-(1-β)/α})` as `β > 1`, `β = 1` or `β < 1`.

## References

* [M. B. Giles, *Multilevel Monte Carlo path simulation* (§3, Theorem 3.1)][giles2008multilevel]
* [M. B. Giles, *Multilevel Monte Carlo methods* (§§2.1, 5.1)][giles2015multilevel]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.MultilevelMonteCarloWanted

/-- **Complexity of multilevel Monte Carlo.** Let `μ` be a probability measure on `Ω`, let `P` be
a square-integrable real random variable, and for each level `ℓ = 0, 1, 2, …` let `Pl ℓ` be a
square-integrable approximation of `P` computed with step $h_\ell = M^{-\ell} T$, for a real
$T > 0$ and an integer $M \ge 2$. For every level `ℓ` and every sample size $N \ge 1$, let
`Y ℓ N` be a square-integrable real random variable and `C ℓ N` a real number; in the intended
reading, they are the level `ℓ` estimator built from $N$ Monte Carlo samples and its
computational cost, but the statement uses only the conditions below.
Assume that for every choice of sample sizes $N_\ell \ge 1$, one for each level, the estimators
`Y ℓ (N ℓ)` of the different levels are mutually independent, and that there are reals
$\alpha \ge \tfrac12$ and $\beta, c_1, c_2, c_3 > 0$ such that for every level $\ell$ and every
$N \ge 1$:

1. $\bigl|\mathbb E[P_\ell - P]\bigr| \le c_1 h_\ell^{\alpha}$;
2. $\mathbb E[Y_0] = \mathbb E[P_0]$, and $\mathbb E[Y_\ell] = \mathbb E[P_\ell - P_{\ell-1}]$ for
   $\ell > 0$;
3. $\operatorname{Var}[Y_\ell] \le c_2 N^{-1} h_\ell^{\beta}$;
4. $C_\ell \le c_3 N h_\ell^{-1}$.

Then there is a constant $c_4 > 0$ such that for every $0 < \varepsilon < e^{-1}$ there are a
finest level $L$ and sample sizes $N_0, \dots, N_L \ge 1$ for which the multilevel estimator
$Y = \sum_{\ell=0}^{L} Y_\ell$, with $Y_\ell$ built from $N_\ell$ samples, has mean square error
$\mathbb E\bigl[(Y - \mathbb E[P])^2\bigr] < \varepsilon^2$ and total cost
$C = \sum_{\ell=0}^{L} C_\ell$ bounded by $c_4 \varepsilon^{-2}$ if $\beta > 1$, by
$c_4 \varepsilon^{-2} (\log \varepsilon)^2$ if $\beta = 1$, and by
$c_4 \varepsilon^{-2-(1-\beta)/\alpha}$ if $0 < \beta < 1$. The expectations are integrals
against `μ`, $\operatorname{Var}[X] = \mathbb E\bigl[(X - \mathbb E[X])^2\bigr]$, $\log$ is the
natural logarithm, and the powers of $h_\ell$ and $\varepsilon$ are real powers. The constant
$c_4$ is chosen after all the data above; the sample sizes beyond level $L$ do not enter.

Sources: [M. B. Giles, *Multilevel Monte Carlo path simulation* (§3, Theorem 3.1, p. 609, with its
proof, pp. 609–610)][giles2008multilevel] states this theorem: independent estimators $Y_\ell$ based
on $N_\ell$ Monte Carlo samples with conditions (i)–(iv), and the three-case bound on the cost for
$\varepsilon < e^{-1}$. Reading "estimators based on $N_\ell$ samples" as a family with one
estimator and one cost for each level and each sample size $N \ge 1$, independent across levels for
every choice of sample sizes, and asking for sample sizes $N_\ell \ge 1$, are this statement's
conventions. Taking the absolute value in condition 1, as Giles (2015), Theorem 1 i), does, is also
this statement's convention: the source prints condition (i) without it. For $\beta = 1$ the
source's proof gives only a mean square error at most $\varepsilon^2$; the source does not prove the
strict bound in that case. [M. B. Giles, *Multilevel Monte Carlo methods* (§2.1, Theorem 1,
pp. 6–7)][giles2015multilevel] states a generalisation, with bounds $c_1 2^{-\alpha\ell}$
on the bias, $c_2 2^{-\beta\ell}$ on the variance of one sample and $c_3 2^{\gamma\ell}$ on its
expected cost, $\alpha \ge \tfrac12 \min(\beta, \gamma)$ and the three cases $\beta > \gamma$,
$\beta = \gamma$ and $\beta < \gamma$.

Source claims: for the Euler discretisation of an SDE and a Lipschitz payoff, under conditions
on the coefficients, the weak error $\mathbb E[P_\ell - P]$ and the mean square error of the
terminal state are both $O(h_\ell)$, so that $\operatorname{Var}[P_\ell - P_{\ell-1}] = O(h_\ell)$,
$\alpha = 1$, $\beta = 1$ and the cost is $O(\varepsilon^{-2} (\log \varepsilon)^2)$, against
$O(\varepsilon^{-3})$ for standard Monte Carlo (Giles 2008, §1, p. 607, and §2, equations (4)–(5)
and the variance bounds after them, pp. 608–609; Giles 2015, §5.1, pp. 29–30).
Milstein's method for a scalar SDE gives $\operatorname{Var}[P_\ell - P_{\ell-1}] = O(h_\ell^2)$ for
a Lipschitz payoff, so $\beta = 2$ (Giles 2008, §3, p. 611; Giles 2015, §5.2 (not read;
unverified)). The method extends Kebaier's two-level method to many levels (Giles 2008, §1,
p. 607), and a multilevel idea was used earlier by Heinrich for parametric integration (Giles 2008,
§1, p. 608; Giles 2015, §1.4, p. 5). -/
theorem_wanted multilevel_monte_carlo_complexity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0 < T) (M : ℕ) (hM : 2 ≤ M)
    (P : Ω → ℝ) (Pl : ℕ → Ω → ℝ) (hP : MemLp P 2 μ) (hPl : ∀ ℓ, MemLp (Pl ℓ) 2 μ)
    (Y : ℕ → ℕ → Ω → ℝ) (C : ℕ → ℕ → ℝ) (hY : ∀ ℓ N, 1 ≤ N → MemLp (Y ℓ N) 2 μ)
    (hind : ∀ N : ℕ → ℕ, (∀ ℓ, 1 ≤ N ℓ) → iIndepFun (fun ℓ => Y ℓ (N ℓ)) μ)
    (α β c₁ c₂ c₃ : ℝ) (hα : 1 / 2 ≤ α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃)
    (hbias : ∀ ℓ : ℕ, |∫ ω, (Pl ℓ ω - P ω) ∂μ| ≤ c₁ * (T / (M : ℝ) ^ ℓ) ^ α)
    (hmean₀ : ∀ N : ℕ, 1 ≤ N → ∫ ω, Y 0 N ω ∂μ = ∫ ω, Pl 0 ω ∂μ)
    (hmean : ∀ ℓ N : ℕ, 1 ≤ N →
      ∫ ω, Y (ℓ + 1) N ω ∂μ = ∫ ω, (Pl (ℓ + 1) ω - Pl ℓ ω) ∂μ)
    (hvar : ∀ ℓ N : ℕ, 1 ≤ N →
      variance (Y ℓ N) μ ≤ c₂ * (N : ℝ)⁻¹ * (T / (M : ℝ) ^ ℓ) ^ β)
    (hcost : ∀ ℓ N : ℕ, 1 ≤ N → C ℓ N ≤ c₃ * N * (T / (M : ℝ) ^ ℓ)⁻¹) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
      ∃ (L : ℕ) (N : ℕ → ℕ), (∀ ℓ ≤ L, 1 ≤ N ℓ) ∧
        ∫ ω, (∑ ℓ ∈ Finset.range (L + 1), Y ℓ (N ℓ) ω - ∫ ω', P ω' ∂μ) ^ 2 ∂μ < ε ^ 2 ∧
        (1 < β → ∑ ℓ ∈ Finset.range (L + 1), C ℓ (N ℓ) ≤ c₄ * ε ^ (-2 : ℝ)) ∧
        (β = 1 → ∑ ℓ ∈ Finset.range (L + 1), C ℓ (N ℓ) ≤
          c₄ * ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) ∧
        (β < 1 → ∑ ℓ ∈ Finset.range (L + 1), C ℓ (N ℓ) ≤ c₄ * ε ^ (-2 - (1 - β) / α))

end MathlibExt.Probability.MultilevelMonteCarloWanted
