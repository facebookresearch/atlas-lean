/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.SwitchingTwoPreyPredator
public import WantedExt.Biology.InvasionRateCoexistenceWanted

/-!
# Persistence and extinction in a switching two-prey one-predator system

Three claims of the repository page on the switching two-prey one-predator model
`Domains.Biology.PopulationDynamics.SwitchingTwoPreyPredator.Parameters`, realized as a Markov
process through the martingale problem of `PopulationDynamics.Invasion.EcologicalCoefficients`:

* `boundary_invariant_measures`: there is exactly one invariant probability carried by each face
  on which one prey is absent and the other two species are present.
* `persistence_of_positive_invasion_rates`: if both missing prey have positive invasion rates at
  these face laws, the three species persist in probability, and under an accessibility and
  minorization condition there is a unique invariant probability carried by the interior,
  approached in total variation from every interior state.
* `extinction_of_negative_invasion_rate`: if a missing prey has a negative invasion rate at the
  opposite face law, then from states near that face it dies out with high probability, at the
  logarithmic rate given by its invasion rate.
-/

public section

namespace WantedExt.Biology.PopulationDynamics.SwitchingTwoPreyPredatorWanted

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open PopulationDynamics.Invasion
open PopulationDynamics.Invasion.EcologicalCoefficients (AccessibleDoeblin)
open Domains.Biology.PopulationDynamics.SwitchingTwoPreyPredator

/-- **Invariant laws on the faces of the switching two-prey one-predator system.** Prey
$X_1, X_2$ and predator $X_3$ follow $\dot X_i = X_i f_i(\mathbf X, \xi(t))$, where $\xi$ is an
irreducible continuous-time Markov chain on $S = \{1, 2\}$ with stationary law $\pi$ and only the
predation coefficients $c_i(j) > 0$ and conversion efficiencies $e_i(j) > 0$ depend on the state;
$r, d, b_1, b_2 > 0$. Assume (i) $b_1 < 1$ and $b_2 < 1$; (ii) $r \sum_j e_i(j) \pi_j > d$ for
$i = 1, 2$; (iii) $c_1(i) e_1(j) - c_1(j) e_1(i) \ne 0$ for some $i, j \in S$; (iv)
$c_2(i) e_2(j) - c_2(j) e_2(i) \ne 0$ for some $i, j \in S$. The repository page states that
there are unique invariant probability measures $\mu_{13}$ on
$\{x_1, x_3 > 0, x_2 = 0\} \times \{1, 2\}$ and $\mu_{23}$ on
$\{x_2, x_3 > 0, x_1 = 0\} \times \{1, 2\}$.

The following readings are introduced here. The chain jumps from the first environment to the second
at rate $\alpha > 0$ and back at rate $\beta > 0$, so that $\pi = (\beta / (\alpha + \beta), \alpha
/ (\alpha + \beta))$, and the system is the Markov family whose transition kernels solve the
martingale problem of the per-capita growth rates $f_i$ with no diffusion and these switching rates.
An invariant probability measure on a face is a probability measure invariant under the transition
kernels at every time that gives the face full mass, and it is unique among such measures.

Source: as stated on the repository page
[Persistence and extinction of a switching two-prey one-predator system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/two-prey-one-predator-under-random-switching/persistence-and-extinction-of-a-switching-two-prey-one-predator-system.md),
which credits A. Hening, D. H. Nguyen, N. Nguyen and H. Watts, *Random Switching in an Ecosystem
with Two Prey and One Predator*, SIAM Journal on Mathematical Analysis 55 (2023), 347–366, with
locators from its [preprint version, arXiv:2111.12750 (2021) (Theorems 1–4, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.1)][hening2021randomswitching] (not read; unverified). -/
theorem_wanted boundary_invariant_measures (P : Parameters) (α β : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hi : ∀ i, P.b i < 1)
    (hii : ∀ i, P.d < P.r * (β / (α + β) * P.e i 0 + α / (α + β) * P.e i 1))
    (hiii : ∀ i, ∃ j k, P.c i j * P.e i k - P.c i k * P.e i j ≠ 0)
    (D : EcologicalCoefficients 3 2)
    (hf : ∀ i z, D.f i z = P.growth z.2 (fun k => (z.1 k : ℝ)) i) (hg : ∀ i z, D.g i z = 0)
    (hq : ∀ x, D.q x 0 0 = -α ∧ D.q x 0 1 = α ∧ D.q x 1 0 = β ∧ D.q x 1 1 = -β)
    {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (Pr : State 3 2 → Measure Ω) (Z : ℝ≥0 → Ω → State 3 2)
    (K : ℝ≥0 → Kernel (State 3 2) (State 3 2)) (hmodel : D.Realizes ℱ Pr Z K) :
    (∃! μ : Measure (State 3 2), IsProbabilityMeasure μ ∧ (∀ t, (K t).Invariant μ) ∧
      μ {z | 0 < z.1 0 ∧ z.1 1 = 0 ∧ 0 < z.1 2} = 1) ∧
    ∃! μ : Measure (State 3 2), IsProbabilityMeasure μ ∧ (∀ t, (K t).Invariant μ) ∧
      μ {z | z.1 0 = 0 ∧ 0 < z.1 1 ∧ 0 < z.1 2} = 1

/-- **Persistence of the switching two-prey one-predator system under positive invasion rates.**
For the switching two-prey one-predator system under assumptions (i)–(iv), let $\mu_{13}$ and
$\mu_{23}$ be the invariant probability measures on the faces
$\{x_1, x_3 > 0, x_2 = 0\} \times \{1, 2\}$ and $\{x_2, x_3 > 0, x_1 = 0\} \times \{1, 2\}$, and
define the invasion rates of the missing prey
$\lambda_2(\mu_{13}) = \int \sum_j (r - b_2 x_1 - c_2(j) x_3)\, \mu_{13}(dx_1, dx_3, j)$ and
$\lambda_1(\mu_{23}) = \int \sum_j (r - b_1 x_2 - c_1(j) x_3)\, \mu_{23}(dx_2, dx_3, j)$. The
repository page states that if both are positive, the three species persist stochastically: for
every $\varepsilon > 0$ there is $\delta > 0$ with
$\liminf_{t \to \infty} \mathbb P_{\mathbf x}\{X_i(t) \ge \delta,\ i = 1, 2, 3\}
\ge 1 - \varepsilon$; and that under a Hörmander-type bracket condition the system is strongly
stochastically persistent.

The following readings are introduced here. The chain jumps from the first environment to the second
at rate $\alpha > 0$ and back at rate $\beta > 0$, so that $\pi = (\beta / (\alpha + \beta), \alpha
/ (\alpha + \beta))$, and the system is the Markov family whose transition kernels solve the
martingale problem of the per-capita growth rates $f_i$ with no diffusion and these switching rates.
The face laws are any probability measures invariant under the transition kernels at every time that
give the faces full mass. The invasion rate of a missing prey is the integral of its per-capita
growth rate against the face law, which equals the page's integrand on the face. Stochastic
persistence holds from every initial state with positive densities, with $\delta$ independent of
that state, and $\mathbb P_{\mathbf x}\{X(t) \in A\}$ is the transition probability from $\mathbf x$
at time $t$. The Hörmander-type bracket condition is read as an accessibility and minorization
condition: there is a state with positive densities that every state with positive densities reaches
with positive probability in every neighbourhood, and near which all transition probabilities at one
positive time dominate a common nonzero measure. Strong stochastic persistence is read as a unique
invariant probability measure giving full mass to the states with positive densities, approached in
total variation from every such state.

Source: as stated on the repository page
[Persistence and extinction of a switching two-prey one-predator system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/two-prey-one-predator-under-random-switching/persistence-and-extinction-of-a-switching-two-prey-one-predator-system.md),
which credits A. Hening, D. H. Nguyen, N. Nguyen and H. Watts, *Random Switching in an Ecosystem
with Two Prey and One Predator*, SIAM Journal on Mathematical Analysis 55 (2023), 347–366, with
locators from its [preprint version, arXiv:2111.12750 (2021) (Theorems 1–4, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.1)][hening2021randomswitching] (not read; unverified). -/
theorem_wanted persistence_of_positive_invasion_rates (P : Parameters) (α β : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hi : ∀ i, P.b i < 1)
    (hii : ∀ i, P.d < P.r * (β / (α + β) * P.e i 0 + α / (α + β) * P.e i 1))
    (hiii : ∀ i, ∃ j k, P.c i j * P.e i k - P.c i k * P.e i j ≠ 0)
    (D : EcologicalCoefficients 3 2)
    (hf : ∀ i z, D.f i z = P.growth z.2 (fun k => (z.1 k : ℝ)) i) (hg : ∀ i z, D.g i z = 0)
    (hq : ∀ x, D.q x 0 0 = -α ∧ D.q x 0 1 = α ∧ D.q x 1 0 = β ∧ D.q x 1 1 = -β)
    {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (Pr : State 3 2 → Measure Ω) (Z : ℝ≥0 → Ω → State 3 2)
    (K : ℝ≥0 → Kernel (State 3 2) (State 3 2)) (hmodel : D.Realizes ℱ Pr Z K)
    (μ₁₃ μ₂₃ : Measure (State 3 2))
    (h₁₃ : IsProbabilityMeasure μ₁₃ ∧ (∀ t, (K t).Invariant μ₁₃) ∧
      μ₁₃ {z | 0 < z.1 0 ∧ z.1 1 = 0 ∧ 0 < z.1 2} = 1)
    (h₂₃ : IsProbabilityMeasure μ₂₃ ∧ (∀ t, (K t).Invariant μ₂₃) ∧
      μ₂₃ {z | z.1 0 = 0 ∧ 0 < z.1 1 ∧ 0 < z.1 2} = 1)
    (hrates : 0 < invasionRate D.f μ₁₃ 1 ∧ 0 < invasionRate D.f μ₂₃ 0) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : State 3 2, (∀ i, 0 < x.1 i) →
      1 - ε ≤ liminf (fun t : ℝ≥0 => (K t x).real {z | ∀ i, δ ≤ (z.1 i : ℝ)}) atTop) ∧
    (AccessibleDoeblin K →
      ∃ π : Measure (State 3 2), IsProbabilityMeasure π ∧ π {z | ∀ i, 0 < z.1 i} = 1 ∧
        (∀ t, (K t).Invariant π) ∧
        (∀ ν : Measure (State 3 2), IsProbabilityMeasure ν → ν {z | ∀ i, 0 < z.1 i} = 1 →
          (∀ t, (K t).Invariant ν) → ν = π) ∧
        ∀ x : State 3 2, (∀ i, 0 < x.1 i) → Tendsto (fun t => tvDist (K t x) π) atTop (𝓝 0))

/-- **Extinction in the switching two-prey one-predator system under a negative invasion rate.**
For the switching two-prey one-predator system under assumptions (i)–(iv), with the face laws
$\mu_{13}$, $\mu_{23}$ and the invasion rates $\lambda_2(\mu_{13})$, $\lambda_1(\mu_{23})$ of the
missing prey, the repository page states that if $\lambda_2(\mu_{13}) < 0$, then for every compact
set $K_{13}$ in the open face $\{x_1, x_3 > 0, x_2 = 0\}$ and every $\varepsilon > 0$ there is
$\delta > 0$ such that for all initial states with $(x_1, x_3) \in K_{13}$, $0 < x_2 < \delta$ and
any initial environment, with probability at least $1 - \varepsilon$, $X_2(t) \to 0$ with
$\frac1t \log X_2(t) \to \lambda_2(\mu_{13})$; symmetrically for $\lambda_1(\mu_{23}) < 0$, with
a compact set $K_{23}$ in the face $\{x_2, x_3 > 0, x_1 = 0\}$.

The following readings are introduced here. The chain jumps from the first environment to the second
at rate $\alpha > 0$ and back at rate $\beta > 0$, so that $\pi = (\beta / (\alpha + \beta), \alpha
/ (\alpha + \beta))$, and the system is the Markov family whose transition kernels solve the
martingale problem of the per-capita growth rates $f_i$ with no diffusion and these switching rates.
The face laws are any probability measures invariant under the transition kernels at every time that
give the faces full mass, and the invasion rate of a missing prey is the integral of its per-capita
growth rate against the face law, which equals the page's integrand on the face. A compact set in an
open face is a compact set of pairs of positive densities of the two species present on that face,
and the probability is that of the event under the law of the process started at the initial state.

Source: as stated on the repository page
[Persistence and extinction of a switching two-prey one-predator system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/two-prey-one-predator-under-random-switching/persistence-and-extinction-of-a-switching-two-prey-one-predator-system.md),
which credits A. Hening, D. H. Nguyen, N. Nguyen and H. Watts, *Random Switching in an Ecosystem
with Two Prey and One Predator*, SIAM Journal on Mathematical Analysis 55 (2023), 347–366, with
locators from its [preprint version, arXiv:2111.12750 (2021) (Theorems 1–4, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.1)][hening2021randomswitching] (not read; unverified). -/
theorem_wanted extinction_of_negative_invasion_rate (P : Parameters) (α β : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hi : ∀ i, P.b i < 1)
    (hii : ∀ i, P.d < P.r * (β / (α + β) * P.e i 0 + α / (α + β) * P.e i 1))
    (hiii : ∀ i, ∃ j k, P.c i j * P.e i k - P.c i k * P.e i j ≠ 0)
    (D : EcologicalCoefficients 3 2)
    (hf : ∀ i z, D.f i z = P.growth z.2 (fun k => (z.1 k : ℝ)) i) (hg : ∀ i z, D.g i z = 0)
    (hq : ∀ x, D.q x 0 0 = -α ∧ D.q x 0 1 = α ∧ D.q x 1 0 = β ∧ D.q x 1 1 = -β)
    {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (Pr : State 3 2 → Measure Ω) (Z : ℝ≥0 → Ω → State 3 2)
    (K : ℝ≥0 → Kernel (State 3 2) (State 3 2)) (hmodel : D.Realizes ℱ Pr Z K)
    (μ₁₃ μ₂₃ : Measure (State 3 2))
    (h₁₃ : IsProbabilityMeasure μ₁₃ ∧ (∀ t, (K t).Invariant μ₁₃) ∧
      μ₁₃ {z | 0 < z.1 0 ∧ z.1 1 = 0 ∧ 0 < z.1 2} = 1)
    (h₂₃ : IsProbabilityMeasure μ₂₃ ∧ (∀ t, (K t).Invariant μ₂₃) ∧
      μ₂₃ {z | z.1 0 = 0 ∧ 0 < z.1 1 ∧ 0 < z.1 2} = 1) :
    (invasionRate D.f μ₁₃ 1 < 0 → ∀ K₁₃ : Set (ℝ × ℝ), IsCompact K₁₃ →
      K₁₃ ⊆ Ioi 0 ×ˢ Ioi 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : State 3 2, ((x.1 0 : ℝ), (x.1 2 : ℝ)) ∈ K₁₃ → 0 < x.1 1 → (x.1 1 : ℝ) < δ →
          1 - ε ≤ (Pr x).real {ω | Tendsto (fun t : ℝ≥0 => ((Z t ω).1 1 : ℝ)) atTop (𝓝 0) ∧
            Tendsto (fun t : ℝ≥0 => Real.log ((Z t ω).1 1 : ℝ) / (t : ℝ)) atTop
              (𝓝 (invasionRate D.f μ₁₃ 1))}) ∧
    (invasionRate D.f μ₂₃ 0 < 0 → ∀ K₂₃ : Set (ℝ × ℝ), IsCompact K₂₃ →
      K₂₃ ⊆ Ioi 0 ×ˢ Ioi 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : State 3 2, ((x.1 1 : ℝ), (x.1 2 : ℝ)) ∈ K₂₃ → 0 < x.1 0 → (x.1 0 : ℝ) < δ →
          1 - ε ≤ (Pr x).real {ω | Tendsto (fun t : ℝ≥0 => ((Z t ω).1 0 : ℝ)) atTop (𝓝 0) ∧
            Tendsto (fun t : ℝ≥0 => Real.log ((Z t ω).1 0 : ℝ) / (t : ℝ)) atTop
              (𝓝 (invasionRate D.f μ₂₃ 0))})

end WantedExt.Biology.PopulationDynamics.SwitchingTwoPreyPredatorWanted
