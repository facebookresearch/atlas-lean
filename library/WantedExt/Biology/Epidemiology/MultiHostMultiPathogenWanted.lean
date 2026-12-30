/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.MultiHostMultiPathogenBranching

/-!
# Global stability and critical extinction in the multi-host, multi-pathogen model

Two claims of the repository page on the multi-host, multi-pathogen transmission model
`Domains.Biology.Epidemiology.MultiHostMultiPathogen.field`, stated with the notions of
`Domains.Biology.Epidemiology.MultiHostMultiPathogen`:

* `diseaseFreeEquilibrium_globallyAsymptoticallyStable`: if the basic reproduction number is
  `< 1`, the disease-free equilibrium is Lyapunov stable and attracts every forward solution that
  starts in the feasible region. Its Lyapunov-stability conjunct follows from the local
  exponential stability proved in
  `Domains.Biology.Epidemiology.MultiHostMultiPathogen.threshold_at_diseaseFreeEquilibrium`
  (`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable.isLyapunovStable`); the global attraction
  is the open part.
* `extinctionProb_eq_one_of_pathogenR0_eq_one`: a pathogen with reproduction number `1` dies out
  almost surely in the branching approximation from every type.
-/

public section

namespace WantedExt.Biology.Epidemiology.MultiHostMultiPathogenWanted

open Matrix
open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open MathlibExt.Probability.MultitypeGaltonWatson (extinctionProb)
open Domains.Biology.Epidemiology.MultiHostMultiPathogen

/-- **Global stability of the disease-free equilibrium of the multi-host, multi-pathogen model.**
For the rates of the multi-host, multi-pathogen transmission model, let $x^0$ be the disease-free
equilibrium and $\mathcal R_0 = \rho(F V^{-1})$ the basic reproduction number, and call feasible
the states with nonnegative entries and $S_p + \sum_v (L_{pv} + I_{pv}) + R_p \le b_p / d_p$ for
every species $p$. The repository page states that if $\mathcal R_0 < 1$, then $x^0$ is globally
asymptotically stable in the feasible region: $x^0$ is Lyapunov stable, and every solution on
$[0, \infty)$ that starts at a feasible state converges to $x^0$. Reading global asymptotic
stability in the feasible region this way, with Lyapunov stability relative to the solutions on
$[0, \infty)$, is introduced here.

Source: as stated on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model, Lemma 1, Theorems 2–4)][djuikem2024transmission]
(not read; unverified). -/
public theorem_wanted diseaseFreeEquilibrium_globallyAsymptoticallyStable {P V : ℕ}
    (p : Parameters P V)
    (hR : R0 (blockDiagonal (newInfections p)) (blockDiagonal (transitions p)) < 1) :
    IsLyapunovStable (field p) (diseaseFreeEquilibrium p) ∧
      ∀ x : ℝ → ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ, IsForwardSolution (field p) x →
        (∀ i, 0 ≤ x 0 i) →
        (∀ r, x 0 (.inr (0, r)) + ∑ v, (x 0 (.inl ((0, r), v)) + x 0 (.inl ((1, r), v))) +
          x 0 (.inr (1, r)) ≤ p.b r / p.d r) →
        Filter.Tendsto x Filter.atTop (nhds (diseaseFreeEquilibrium p))

/-- **Critical extinction in the branching approximation of the multi-host, multi-pathogen model.**
For the rates of the multi-host, multi-pathogen transmission model, let $\mathbf z$ be
the vector of extinction probabilities of its branching approximation and $\mathcal R_{0v}$ the
reproduction number of a pathogen $v$. The repository page states that if $\mathcal R_{0v} \le 1$,
then $\mathbf z_{\cdot v} = \mathbf 1$: every latent or infectious individual of pathogen $v$ has
a line of descent that dies out almost surely. This is its critical case $\mathcal R_{0v} = 1$.

Source: as stated on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model, Lemma 1, Theorems 2–4)][djuikem2024transmission]
(not read; unverified). -/
public theorem_wanted extinctionProb_eq_one_of_pathogenR0_eq_one {P V : ℕ} (p : Parameters P V)
    {v : Fin V} (hR : pathogenR0 p v = 1) (i : Fin 2 × Fin P) :
    extinctionProb (offspringLaw p) (i, v) = 1

end WantedExt.Biology.Epidemiology.MultiHostMultiPathogenWanted
