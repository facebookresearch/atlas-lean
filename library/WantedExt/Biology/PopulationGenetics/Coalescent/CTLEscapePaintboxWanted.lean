/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox

/-!
# Paintbox limit of HIV lineages under symmetric CTL attack

Leviyang (2012, Theorem 3.1) describes the ancestry of HIV-infected cells sampled after the virus
has escaped CTL attack at `e` epitopes, in the small population limit (SPL) of his stochastic
model: the population scale `E → ∞` and the mutation probability `μ → 0` with `μ E → ∞` and
`μ³ E² → 0`. The model, the law `genealogyProb` of the partition `Π(0)` of the sample by common
ancestry at the start of CTL attack, and the paintboxes `Ξ_{A,i}` with their product law
`escapePaintboxLaw` are in `Domains.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox`.

The source states, for the linear escape graph and every partition `Δ` of the `n` sampled
lineages, `lim P(Π(0) = Δ) = P((∏_{i=0}^{e-2} Ξ_{A,i})(Π(T_sample)) = Δ) + O(1/A)` (Eq. (3.17)),
with the limit taken in the SPL. The left side does not depend on the tuning parameter `A`, so the
statement is read as: the limit exists and differs from the paintbox probability by at most a
constant times `1 / A`, for every `A > 0`. The source states no lower bound on the infection rate
`γ`. Its arguments need `γ > 1 + e Δk`, which is a hypothesis here. The source supports the
theorem by approximation arguments (Sections 5 and 6 and the appendix). Its analogous Theorem 3.2
for the full escape graph is not stated here.

Source: S. Leviyang, "The coalescence of intrahost HIV lineages under symmetric CTL attack",
Bull. Math. Biol. 74 (2012), 1818–1856, doi:10.1007/s11538-012-9737-x; numbering of the preprint
arXiv:1108.0686v1, Section 3, Theorem 3.1 and Eq. (3.17).
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace WantedExt.Biology.PopulationGenetics.Coalescent.CTLEscapePaintboxWanted

open Domains.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox

/-- **Paintbox coalescence of HIV lineages under symmetric CTL attack** (Leviyang 2012,
Theorem 3.1, linear escape graph). Let `P` be the parameters of the model: `P.e ≥ 1` attacked
epitopes (`he`), killing rate `P.Δk > 0` at one epitope (`hΔk`), infection rate
`P.γ > 1 + P.e * P.Δk` (`hγ`) and target-cell turnover rate `P.g > 0` (`hg`). The bound on `P.γ`
is the death rate under attack of a cell without escape mutations, the largest death rate of the
model. The source does not state this condition, but its proof uses it: the class of cells with
`i` escape mutations settles at an equilibrium with target-cell density `k_i / P.γ`, where `k_i`
is its death rate (Section 5.1, where the case `i = 0` is asserted at the time `T_0`; Appendix A.1
for `1 ≤ i ≤ e - 2`), and this equilibrium has infected cells only if `k_i < P.γ`. The strictest
case is `i = 0`.

Let `n` be the sample size. For a population scale `E` and a mutation probability `μ`,
`genealogyProb P E μ n Δ` is the probability that `n` cells sampled at complete escape have the
partition `Δ` of `Fin n` by common ancestry at time `0`, the start of CTL attack.

Then there is a function `L` on the partitions of `Fin n` such that:

1. (small population limit) for all sequences `E : ℕ → ℕ` and `μ : ℕ → ℝ` with `μ m ≥ 0` for
   every `m`, `E m → ∞`, `μ m → 0`, `μ m * E m → ∞` and `μ m ^ 3 * E m ^ 2 → 0`, the probability
   `genealogyProb P (E m) (μ m) n Δ` tends to `L Δ` for every partition `Δ`;
2. (paintbox approximation) some constant `C` satisfies
   `|L Δ - escapePaintboxLaw A P.e P.Δk n Δ| ≤ C / A` for every `A > 0` and every partition `Δ`,
   where `escapePaintboxLaw A P.e P.Δk n Δ` is the probability that the independent paintboxes
   `Ξ_{A,P.e-2}, …, Ξ_{A,0}`, applied in turn to the partition into singletons, give `Δ`.

Source: Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1 and Eq. (3.17), with the model of
Section 2 and Definition 1. -/
theorem_wanted tendsto_genealogyProb (P : Params) (he : 1 ≤ P.e) (hΔk : 0 < P.Δk)
    (hγ : 1 + P.e * P.Δk < P.γ) (hg : 0 < P.g) (n : ℕ) :
    ∃ L : Finpartition (Finset.univ : Finset (Fin n)) → ℝ,
      (∀ (E : ℕ → ℕ) (μ : ℕ → ℝ), (∀ m, 0 ≤ μ m) →
        Tendsto (fun m => (E m : ℝ)) atTop atTop → Tendsto μ atTop (𝓝 0) →
        Tendsto (fun m => μ m * E m) atTop atTop →
        Tendsto (fun m => μ m ^ 3 * (E m : ℝ) ^ 2) atTop (𝓝 0) →
        ∀ Δ, Tendsto (fun m => genealogyProb P (E m) (μ m) n Δ) atTop (𝓝 (L Δ))) ∧
      ∃ C : ℝ, ∀ A : ℝ≥0, 0 < A → ∀ Δ,
        |L Δ - escapePaintboxLaw A P.e P.Δk n Δ| ≤ C / A

end WantedExt.Biology.PopulationGenetics.Coalescent.CTLEscapePaintboxWanted
