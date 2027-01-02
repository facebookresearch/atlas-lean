/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.CriticalBirthDeathSample
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Node depths with an infinite time of origin

For `N > p > 0` and `n ≥ 1`, as the time of origin tends to infinity, the
fixed-origin depth laws converge weakly to the product law under which the
consecutive depths are independent with the displayed limit density.
-/

@[expose] public section

namespace WantedExt.Biology.InfiniteOriginNodeDepthsWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open WantedExt.Biology.CriticalBirthDeathSampleWanted (conditionedLaw nodeDepths)

/-- **Limit node-depth law.** For $p > 0$, the probability law on $(0, \infty)$ with density
$x \mapsto p / (1 + p x)^2$ against Lebesgue measure; depths at or below $0$ get mass zero.
-/
private noncomputable def nodeDepthLimitLaw (p : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    if x ∈ Set.Ioi (0 : ℝ) then ENNReal.ofReal (p / (1 + p * x) ^ 2) else 0

/-- **Fixed-origin depth law.** For $N, t > 0$, $0 < p < N$ and $n \ge 1$, the law $P^t_n$ of the
ordered vector of $n - 1$ consecutive rescaled divergence depths of a sample of size $n$ from a
critical birth-death tree with birth and death rates $1$, started at time $N t$ before observation,
with extant individuals retained independently with probability $p / N$ and times divided by $N$,
conditioned on sample size $n$. -/
private noncomputable def fixedOriginDepthLaw (N p t : ℝ) (n : ℕ) : Measure (Fin (n - 1) → ℝ) :=
  Measure.map (nodeDepths 1 (p / N) (N * t) N n) (conditionedLaw 1 (p / N) (N * t) n)

/-- **Infinite-origin depth law.** For $p > 0$ and $n \ge 1$, the law $P^{(\infty)}_n$ on the
ordered vector of $n - 1$ consecutive depths: the product of $n - 1$ copies of the limit node-depth
law. -/
private noncomputable def infiniteOriginDepthLaw (p : ℝ) (n : ℕ) : Measure (Fin (n - 1) → ℝ) :=
  Measure.pi fun _ : Fin (n - 1) => nodeDepthLimitLaw p

/-- **Node depths with an infinite time of origin.** Fix $p > 0$, an integer $n \ge 1$ and any
$N > p$. As the time of origin $t$ tends to infinity, the fixed-origin depth laws $P^t_n$ converge
weakly to $P^{(\infty)}_n$: the expectation of every bounded continuous test function of the ordered
depth vector converges. Under $P^{(\infty)}_n$, the $n - 1$ consecutive depths
$H_1, \ldots, H_{n - 1}$ are independent and identically distributed with density
$x \mapsto p / (1 + p x)^2$ on $(0, \infty)$.

Sources: G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for
critical branching populations*, arXiv:1407.7720v1, §1.3, the limit recalled just before Proposition
2.4, and Proposition 2.4,
https://arxiv.org/abs/1407.7720v1; C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a
sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627-664,
https://doi.org/10.1007/s00285-015-0964-2. -/
theorem_wanted nodeDepths_infiniteOrigin (N p : ℝ) (n : ℕ)
    (hN : 0 < N) (hp : 0 < p) (hpN : p < N) (hn : 1 ≤ n) :
    (∀ g : (Fin (n - 1) → ℝ) → ℝ, Continuous g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      Tendsto (fun t : ℝ => ∫ x, g x ∂fixedOriginDepthLaw N p t n) atTop
        (𝓝 (∫ x, g x ∂infiniteOriginDepthLaw p n))) ∧
    iIndepFun (fun i u => u i) (infiniteOriginDepthLaw p n) ∧
    ∀ i : Fin (n - 1), HasLaw (fun u => u i) (nodeDepthLimitLaw p)
      (infiniteOriginDepthLaw p n)

end WantedExt.Biology.InfiniteOriginNodeDepthsWanted
