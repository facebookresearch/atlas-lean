/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ResourceCompetitionNonlinearNoise

/-!
# Coexistence of two species on one resource under nonlinear environmental noise

Two species compete for one resource under the system of
`Domains.Biology.Ecology.ResourceCompetitionNonlinearNoise`, in which the noise amplitude
`√(βᵢ xᵢ)` of species `i` depends on its density. The statements are Theorem 4.2 of Hening and
Nguyen on the survival of each species alone and the coexistence of the two when both invasion
rates are positive.

## Main statements

* `survive_alone_and_ergodic_boundary_measures`: **Theorem 4.2 (i) of Hening and Nguyen**, with the
  classification of the ergodic boundary measures, which is stated on the roadmap page and not in
  the source: each species survives on its own and has a unique invariant probability measure on
  its axis; the ergodic invariant probability measures of the two-species process carried by the
  boundary are exactly the point mass at the origin and the two axis measures; and the invasion
  rate of the absent species on an axis measure is the closed form `crossInvasionRate`.
* `coexist_of_positive_invasion_rates`: **Theorem 4.2 (ii)**: if in addition both invasion rates
  are positive, the two species coexist.

## References

* A. Hening and D. H. Nguyen, *The competitive exclusion principle in stochastic environments*,
  J. Math. Biol. 80 (2020), 1323–1351, doi:10.1007/s00285-019-01464-y. The locators are those of
  the preprint arXiv:1810.00954v2, not of the published numbering: Theorem 3.3 (the coexistence
  criterion), Theorem 4.2, Eq. (4.2) and Appendix B.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.ResourceCompetitionNonlinearNoiseWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Ecology.ResourceCompetitionNonlinearNoise

/-- **Survival, invariant measures and ergodic boundary measures** (Theorem 4.2 (i) of Hening and
Nguyen). Let `p` be the constants of the model and `P` the Markov diffusion solving
`dxᵢ = xᵢ (-αᵢ + bᵢ R(x)) dt + xᵢ √(βᵢ xᵢ) dBᵢ` with `R(x) = R̄ - a₁ x₁ - a₂ x₂`
(`Params.IsDiffusion`), and suppose `bᵢ R̄ > αᵢ` for both species. Then there are probability
measures `μ₀`, `μ₁` on the states such that:

1. species `i` survives on its own (`SurvivesAlone`), and `μᵢ` is an invariant probability measure
   carried by the open axis of species `i`, the unique one among the invariant probability
   measures carried by that axis (the unique invariant probability measure of species `i` on
   `(0, ∞)`, as a measure on the states with the other density `0`);
2. the ergodic invariant probability measures of the two-species process carried by the boundary
   `∂ℝ²₊` are exactly the point mass at the origin, `μ₀` and `μ₁`;
3. for `j ≠ i`, the invasion rate of species `j` on `μᵢ` is
   `(b_j R̄ - α_j) - b_j a_i (bᵢ R̄ - αᵢ) / (bᵢ aᵢ + βᵢ / 2)` (`Params.crossInvasionRate`), the
   integral `∫ (-α_j + b_j (R̄ - a_i x)) μᵢ(dx)` of the source, with the Itô correction `βᵢ / 2`.

Source: A. Hening and D. H. Nguyen, "The competitive exclusion principle in stochastic
environments", J. Math. Biol. 80 (2020); locators of the preprint arXiv:1810.00954v2: Theorem 4.2
(i) and its proof (Appendix B), for survival, the unique invariant measures and the closed form of
item 3. Item 2 is stated on the roadmap page for this theorem; the source neither states nor
proves it.
The source prints the denominator of the closed form as `bᵢ aᵢ + βᵢ`, which omits the factor `1/2`
of the Itô correction `gᵢ² σᵢᵢ / 2 = βᵢ xᵢ / 2`. -/
public theorem_wanted survive_alone_and_ergodic_boundary_measures
    (p : Params) (P : Kernel State Trajectory) (hP : p.IsDiffusion P)
    (hsurv : ∀ i, p.α i < p.b i * p.Rbar) :
    ∃ μ : Fin 2 → ProbabilityMeasure State,
      (∀ i, SurvivesAlone P i ∧ IsInvariant P (μ i) ∧
        (μ i : Measure State) (speciesAxis i) = 1 ∧
        ∀ ν : ProbabilityMeasure State, IsInvariant P ν →
          (ν : Measure State) (speciesAxis i) = 1 → ν = μ i) ∧
      (∀ ν : ProbabilityMeasure State,
        (IsErgodic P ν ∧ (ν : Measure State) boundary = 1) ↔
          (ν = originMeasure ∨ ν = μ 0 ∨ ν = μ 1)) ∧
      ∀ i j : Fin 2, j ≠ i → p.invasionRate (μ i) j = p.crossInvasionRate j i

/-- **Coexistence on one resource under nonlinear noise** (Theorem 4.2 (ii) of Hening and Nguyen).
In the setting of `survive_alone_and_ergodic_boundary_measures`, with `bᵢ R̄ > αᵢ` for both species,
suppose that the invasion rates
`Λ_{x₂} = (b₂ R̄ - α₂) - b₂ a₁ (b₁ R̄ - α₁) / (b₁ a₁ + β₁ / 2)` and
`Λ_{x₁} = (b₁ R̄ - α₁) - b₁ a₂ (b₂ R̄ - α₂) / (b₂ a₂ + β₂ / 2)` are both positive. Then the two
species coexist: both are persistent in probability (`Coexist`), although they compete for a single
resource.

Source: A. Hening and D. H. Nguyen, "The competitive exclusion principle in stochastic
environments", J. Math. Biol. 80 (2020); locators of the preprint arXiv:1810.00954v2: Theorem 4.2
(ii) and its proof (Appendix B), which applies the preprint's Theorem 3.3 (the coexistence
criterion, for which the preprint cites Hening–Nguyen, Ann. Appl. Probab. 28 (2018)). The source
prints the denominators as `bᵢ aᵢ + βᵢ`, which omits the factor `1/2` of the Itô correction. -/
public theorem_wanted coexist_of_positive_invasion_rates
    (p : Params) (P : Kernel State Trajectory) (hP : p.IsDiffusion P)
    (hsurv : ∀ i, p.α i < p.b i * p.Rbar)
    (h₂ : 0 < p.crossInvasionRate 1 0) (h₁ : 0 < p.crossInvasionRate 0 1) :
    Coexist P

end WantedExt.Biology.Ecology.ResourceCompetitionNonlinearNoiseWanted
