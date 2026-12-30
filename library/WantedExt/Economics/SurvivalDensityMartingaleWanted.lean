/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.WithTop.Untop0
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping

/-!
# Survival density in an intensity model of default

[P. Collin-Dufresne, R. Goldstein and J. Hugonnier (Appendix A, Lemma A.2)
(not read; unverified)][collindufresne2004general] state the following. On a filtered probability
space satisfying the usual conditions, let a default time $\tau > 0$ be a stopping time and let
$\lambda$ be a strictly positive adapted intensity such that
$\mathbf{1}_{\{\tau \le t\}} - \int_0^{t \wedge \tau} \lambda_s \, ds$ is a martingale and
$E[\exp(q \int_0^\vartheta \lambda_t \, dt)] < \infty$ for some $\vartheta > 0$ and $q \ge 1$.
Then for every horizon $T \le \vartheta$ the survival density
$Z_t = \mathbf{1}_{\{\tau > t \wedge T\}} \exp(\int_0^{t \wedge T} \lambda_s \, ds)$ is a uniformly
integrable martingale, almost surely strictly positive on $\{t < \tau\}$
(`survivalDensity_uniformIntegrable_martingale`).

Here the paths of $\lambda$ are also assumed integrable on bounded intervals, a hypothesis added so
that these integrals are Lebesgue integrals.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExt.Economics.SurvivalDensityMartingaleWanted

/-- **Survival density is a uniformly integrable martingale.** Let $(\Omega, \mathcal{F}, P)$ be a
probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$ that satisfies the usual conditions:
it is right-continuous and every $\mathcal{F}_t$ contains the $P$-null sets. Let the default time
$\tau$, with values in $(0, \infty]$, be a stopping time, and let $\lambda$ be a strictly positive
adapted process whose paths $s \mapsto \lambda_s$ are integrable on bounded intervals, such that

$$M_t = \mathbf{1}_{\{\tau \le t\}} - \int_0^{t \wedge \tau} \lambda_s \, ds$$

is a martingale. Suppose that $E[\exp(q \int_0^\vartheta \lambda_t \, dt)] < \infty$ for a real
$\vartheta > 0$ and a real $q \ge 1$, write $\Lambda_t = \exp(\int_0^t \lambda_s \, ds)$, and fix a
real $T$ with $0 \le T \le \vartheta$. [P. Collin-Dufresne, R. Goldstein and J. Hugonnier
(Appendix A, Lemma A.2) (not read; unverified)][collindufresne2004general] state that the
non-negative process $Z_t = \mathbf{1}_{\{\tau > t \wedge T\}} \Lambda_{t \wedge T}$ is then a
uniformly integrable martingale that is almost surely strictly positive on $\{t < \tau\}$.

The hypothesis that every path of $\lambda$ is integrable on bounded intervals is added here, so
that the integrals above are Lebesgue integrals; the page writes them without stating it.

Source: as stated on the repository page [Survival density is a uniformly integrable
martingale](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/asset-pricing-and-financial-risk/risk-measures-credit-and-systemic-risk/credit-risk-models/survival-density-is-a-uniformly-integrable-martingale.md),
which credits [P. Collin-Dufresne, R. Goldstein and J. Hugonnier, *A general formula for valuing
defaultable securities* (Appendix A, Lemma A.2)][collindufresne2004general]
(not read; unverified) -/
public theorem_wanted survivalDensity_uniformIntegrable_martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} [ℱ.IsRightContinuous] [ℱ.IsComplete P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_pos : ∀ ω, 0 < τ ω)
    {intensity : ℝ → Ω → ℝ} (h_pos : ∀ s ω, 0 < intensity s ω)
    (h_adapted : Adapted ℱ fun t : ℝ≥0 ↦ intensity t)
    (h_loc : ∀ ω (t : ℝ), IntervalIntegrable (intensity · ω) volume 0 t)
    (h_mart : Martingale (fun (t : ℝ≥0) (ω : Ω) ↦
        Set.indicator {ω | τ ω ≤ t} (fun _ ↦ (1 : ℝ)) ω -
          ∫ s in (0 : ℝ)..(min (t : WithTop ℝ≥0) (τ ω)).untop₀, intensity s ω) ℱ P)
    {ϑ : ℝ≥0} (hϑ : 0 < ϑ) {q : ℝ} (hq : 1 ≤ q)
    (h_exp : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ∫ t in (0 : ℝ)..ϑ, intensity t ω)) ∂P < ∞)
    {T : ℝ≥0} (hT : T ≤ ϑ) :
    let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦
      Set.indicator {ω | ((min t T : ℝ≥0) : WithTop ℝ≥0) < τ ω}
        (fun ω ↦ Real.exp (∫ s in (0 : ℝ)..(min t T : ℝ≥0), intensity s ω)) ω
    Martingale Z ℱ P ∧ UniformIntegrable Z 1 P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → 0 < Z t ω

end MathlibExt.Economics.SurvivalDensityMartingaleWanted
