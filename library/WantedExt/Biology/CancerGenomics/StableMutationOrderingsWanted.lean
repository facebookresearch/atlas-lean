/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood

/-!
# Stable optimal orderings for the Poisson mutation likelihood

Tsyvina, Zelikovsky, Snir and Skums's recurrence and stability theorem for the maximum-likelihood
orderings of the Poisson mutation model of
`Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood`: for fixed rates `θ`, the
optimal likelihood of a mutation tree splits over the subtrees of the root's children (Lemma 1,
Eq. 6), and one ordering of the children of every node is optimal for every large enough sampling
time `H` (Theorem 1). The source uses these to justify its dynamic program over subtrees
(Algorithm 2), but the statement here does not imply that Algorithm 2 is exact: it gives the
principle of optimality at the horizons that an optimal solution induces on the subtrees, not that
the optimal ordering is assembled from orderings computed for each subtree independently (see
`stable_optimal_orderings`).

Optimal values are written multiplicatively and in the original time scale: for positive rates
and `H > 0`, the source's `L_{T,θ}(H) = max_{σ,t} L(T | θ, t, H, σ)` (Eq. 5) is
`log (optimalLikelihood T θ 0 H)`. Eq. 6 is equivalent to the logarithm of the recurrence after
the substitution `t_k = H s_k` and after expanding each subtree's optimal log-likelihood through
the source's partial likelihood (Eqs. 7–9, with `n_k = |V(T_k)| - 1`). At `H = 0` every feasible
time is `0`, so the optimal value is `0` when the tree has an edge, and its logarithm is
`Real.log 0 = 0` rather than `-∞`.

## References

* V. Tsyvina, A. Zelikovsky, S. Snir and P. Skums, *Inference of mutability landscapes of tumors
  from single cell sequencing data*, PLoS Computational Biology 16(11) (2020), e1008454,
  Section 2.2 (Algorithm 2, Eq. 5, Lemma 1 with Eq. 6, Theorem 1) and Section 2.3,
  <https://doi.org/10.1371/journal.pcbi.1008454>, PMCID PMC7728263.
-/

open Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.StableMutationOrderingsWanted

/-- **Stable optimal orderings on time-resolved mutation trees** (Tsyvina, Zelikovsky, Snir and
Skums, Lemma 1 and Theorem 1). Let `T` be a mutation tree on the nodes `0, …, n` with root `0`
and let the mutation rates `θ_i` be positive. For a node `k` and a horizon `h`, let
`V_k(h) = optimalLikelihood T θ k h` be the maximal likelihood of the subtree of `k`, over the
birth orderings `σ` of `T` and the birth times feasible for the subtree with `t_k = 0` and
`0 ≤ t_i ≤ h`; so `V_0(H) = max_{σ,t} p(T | θ, t, H, σ)`, and `log V_0(H) = L_{T,θ}(H)` for
`H > 0`. At `H = 0` every feasible time is `0`, so `V_0(0) = 0` when the tree has an edge, and
`Real.log 0 = 0` rather than `-∞`.

1. **Recurrence** (Lemma 1, Eq. 6, exact form). For every sampling time `H ≥ 0`, `V_0(H)` is the
   maximum, over the orderings `σ₀ = (σ_{0,1}, …, σ_{0,d})` of the children of the root
   (`IsChildOrdering T 0`), of `rootRecurrence T θ σ₀ H`: the supremum over the children's birth
   times `0 ≤ t_{σ_{0,1}} ≤ ⋯ ≤ t_{σ_{0,d}} ≤ H` of
   `θ_0^{2d+1} e^{-θ_0 H} ∏_{j=1}^{d} (t_{σ_{0,j}} - t_{σ_{0,j-1}}) · ∏_k V_k(H - t_k)`, the
   root's factor times the optimal likelihoods of the children's subtrees at their remaining
   horizons `H - t_k`.
2. **Stability** (Theorem 1). There are a birth ordering `σ*` of `T` and a time `H₀` such that for
   every `H ≥ H₀`: (a) `σ*` is optimal for the tree at sampling time `H`, with some optimal birth
   times `t*` (`IsOptimalAt T θ 0 H σ* t*`), so the maximizing ordering is the same for all
   `H ≥ H₀`; (b) for each child `k` of the root, `σ*` restricted to the subtree `T_k` is optimal
   for that subtree at its horizon `H - t*_k`, with the times `t*_i - t*_k`
   (`IsOptimalAt T θ k (H - t*_k) σ* (t* - t*_k)`); and (c) the root ordering `σ*_0 = σ* 0`
   maximizes the recurrence of item 1 over the orderings of the root's children.

Item 2(b) is the principle of optimality at the horizon `H - t*_k` induced by the optimal times
`t*`; for any optimal pair `(σ*, t*)` whose optimal value is positive (as for `H > 0`), 2(b) and
2(c) follow from item 1. The stronger reading, that `σ*` is assembled from the large-horizon
optimal ordering of each subtree `T_k`, computed independently (step 1 of Algorithm 2), is not
asserted, because it fails in general. For the tree `0 → 1`, `1 → {2, 3}`, `3 → 4` with
`θ_1 = 5`, `θ_2 = 0.2`, `θ_3 = 2`, `θ_4 = 1` (and any `θ_0 > 0`), the large-horizon optimal
ordering of `T_1` orders the children of `1` as `(2, 3)`, while for every large `H` the optimal
ordering of the whole tree orders them as `(3, 2)`: the root's factor `θ_0³ t_1 e^{-θ_0 H}` is
linear in `t_1`, while the optimal likelihood of `T_1` decays exponentially in its horizon, so
`H - t*_1` stays bounded, and at such horizons `(3, 2)` is better.

Taking logarithms and rescaling times by `H` (`t_k = H s_k`) turns item 1 into
`L_{T,θ}(H) = max_{σ₀} max_{s} (∑_k log (s_k - s_{k-1}) + ∑_k L_{T_k,θ^k}((1 - s_k) H)) + R`
with `R = d log H - θ_0 H + (2 d + 1) log θ_0` and `s_0 = 0 ≤ s_1 ≤ ⋯ ≤ s_d ≤ 1` in the order
`σ₀`; the source writes this recurrence up to `≈`, through its partial likelihoods
(Eqs. 7–9). Ties between orderings are possible (for example two leaf children with equal rates), so
item 2 asserts that one ordering is optimal for all large `H`, not that it is the only one.

Source: V. Tsyvina, A. Zelikovsky, S. Snir and P. Skums, "Inference of mutability landscapes of
tumors from single cell sequencing data", PLoS Computational Biology 16(11) (2020) e1008454,
PMC7728263: Section 2.2, Eq. 5, Lemma 1 (Eq. 6) and Theorem 1, and Section 2.3 (Eqs. 7–9 and the
proofs). -/
public theorem_wanted stable_optimal_orderings {n : ℕ} (T : MutationTree n)
    (θ : Fin (n + 1) → ℝ) (hθ : ∀ i, 0 < θ i) :
    (∀ H : ℝ, 0 ≤ H → optimalLikelihood T θ 0 H =
      sSup ((fun σ₀ => rootRecurrence T θ σ₀ H) '' {σ₀ | IsChildOrdering T 0 σ₀})) ∧
    ∃ σ : Fin (n + 1) → List (Fin (n + 1)), IsBirthOrdering T σ ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      (∃ t : Fin (n + 1) → ℝ, IsOptimalAt T θ 0 H σ t ∧
        ∀ k ∈ T.children 0, IsOptimalAt T θ k (H - t k) σ fun i => t i - t k) ∧
      ∀ σ₀, IsChildOrdering T 0 σ₀ → rootRecurrence T θ σ₀ H ≤ rootRecurrence T θ (σ 0) H

end WantedExt.Biology.CancerGenomics.StableMutationOrderingsWanted
