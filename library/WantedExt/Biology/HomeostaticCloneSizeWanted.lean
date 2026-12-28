/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Demography.HomeostaticCloneSize.GIA
public import Domains.Biology.Demography.HomeostaticCloneSize.GPA
public import Domains.Biology.Demography.HomeostaticCloneSize.Homeostasis
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Homeostatic components and two-type scaling limits -/

open Filter MeasureTheory ProbabilityTheory Set Relation
open scoped Topology NNReal

@[expose] public section

namespace Domains.Biology.Demography.HomeostaticCloneSize

/-- Nontrivial stable homeostasis requires no growing SCC, at least one critical SCC, and
no path between distinct critical components. Subcritical upstream components need not
be occupied in equilibrium.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, Conditions for homeostasis, Theorems 1–2](https://doi.org/10.7554/eLife.56532).

Theorem 1 prints `x* > 0`, but Theorem 2 requires types strictly upstream of a critical
component to be empty in equilibrium. For example, the matrix with rows `[-1, 0]` and
`[1, 0]` meets the component criterion but forces the first equilibrium coordinate to
be zero. The global condition is therefore for a nonzero nonnegative equilibrium;
`positive_homeostatic_single_apex` states strict positivity on the reachable lineage. -/
theorem_wanted homeostatic_iff_component_criterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Rates ι) (hM : Admissible M) (root : ι → ℝ) (hroot : ∀ i, IsDominant M i (root i)) :
    Homeostatic M ↔ (∀ i, root i ≤ 0) ∧ (∃ i, root i = 0) ∧
      ∀ i j, root i = 0 → root j = 0 → j ∉ component M i → ¬ ReflTransGen (cellEdge M) i j

/-- For a single clonal lineage reaching all its retained types from one apex, positive
stable homeostasis is equivalent to zero dominant eigenvalue at the apex and negative
dominant eigenvalues at every other reachable SCC.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, Conditions for homeostasis, last paragraph](https://doi.org/10.7554/eLife.56532). -/
theorem_wanted positive_homeostatic_single_apex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Rates ι) (hM : Admissible M) (apex : ι)
    (hreach : ∀ j, ReflTransGen (cellEdge M) apex j)
    (root : ι → ℝ) (hroot : ∀ i, IsDominant M i (root i)) :
    (Homeostatic M ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (meanMatrix M).mulVec v = 0) ↔
      root apex = 0 ∧ ∀ j, j ∉ component M apex → root j < 0

/-- Near critical committed proliferation the mean-rescaled GIA0 count tends to a Gamma
law with shape and rate both `p₀`. The simultaneous approach `p,q → 1` consequently gives
the unit-mean exponential rather than a general network-wide statement.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equation (34)](https://doi.org/10.7554/eLife.56532).

This CDF formulation expresses the limiting law of the discrete counts, not an equality
of finite-parameter densities. -/
theorem_wanted gia_near_critical_gamma (p₀ : ℝ) (hp₀ : 0 < p₀) (p q : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, q n ∈ Ico 0 1)
    (hplim : Tendsto p atTop (𝓝 p₀)) (hqlim : Tendsto q atTop (𝓝 1)) (x : ℝ) :
    Tendsto (fun n => giaScaledCDF (p n) (q n) x) atTop (𝓝 (cdf (gammaMeasure p₀ p₀) x))

/-- With a fixed subcritical committed proliferation ratio, the large-renewal GIA0 law,
centered and scaled by `√p` in mean-normalized coordinates, converges to the standard
normal. In the original mean-normalized coordinates the Gaussian approximation has mean
one and variance `1/p`, not a nondegenerate limiting variance.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (29) and (40)](https://doi.org/10.7554/eLife.56532).

The standardization gives a precise weak-limit reading of the Gaussian approximation. -/
theorem_wanted gia_high_renewal_normal (q : ℝ) (hq : q ∈ Ico 0 1) (x : ℝ) :
    Tendsto (fun p : ℝ => giaCenteredCDF p q x) atTop (𝓝 (cdf (gaussianReal 0 1) x))

/-- In the balanced two-type GPA model the renewing marginal, started from a single
renewing cell, has the existing critical birth–death transition law.

Source: Parigini and Greulich, [eLife 9:e56532, equation (13)](https://doi.org/10.7554/eLife.56532).

The exact discrete marginal uses the source's projected rates rather than the
asymptotic exponential approximation in the discussion after (13). -/
theorem_wanted gpa_renewing_marginal (P : TwoType) (hP : IsBalancedGPA P)
    (law : Fin 2 → ℝ → Measure (Fin 2 → ℕ)) (hlaw : IsBranchingLaw P.toRates law)
    (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    (law 0 t).real {y | y 0 = k} = MathlibExt.Probability.LinearBirthDeath.transitionProb
      (P.renewRate * P.rr) (P.renewRate * P.rr) t 1 k

/-- From one renewing cell in the balanced two-type Markovian GPA model, the total
clone size divided by its conditional mean given positive total count converges in
distribution to the unit-mean exponential.

Source: Parigini and Greulich, [eLife 9:e56532, discussion after equations (12)–(13), Markovian approximation](https://doi.org/10.7554/eLife.56532).

The survival event is for the entire clone, and the claim is confined to the two-type
Markovian model. It does not assume exact Poisson committed-cell fluctuations. -/
theorem_wanted gpa_total_survival_exponential (P : TwoType) (hP : IsBalancedGPA P)
    (law : Fin 2 → ℝ → Measure (Fin 2 → ℕ)) (hlaw : IsBranchingLaw P.toRates law) (x : ℝ) :
    Tendsto (fun t => survivingScaledCDF (law 0 t) x) atTop (𝓝 (cdf (expMeasure 1) x))

end Domains.Biology.Demography.HomeostaticCloneSize
