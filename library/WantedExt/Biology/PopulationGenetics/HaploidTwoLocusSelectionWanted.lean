/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HaploidTwoLocusSelection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Haploid two-locus selection as multiplicative weights and loss of diversity

In the haploid two-locus model of `Domains.Biology.PopulationGenetics.HaploidTwoLocusSelection`,
with alleles `i ∈ M` at the first locus, `j ∈ N` at the second and haplotype fitnesses `B i j`,
the allele frequencies `z = (x, y)` of a population in linkage equilibrium evolve by
`alleleUpdate B`, `x'ᵢ = xᵢ (B y)ᵢ / xᵀ B y`, `y'ⱼ = yⱼ (xᵀ B)ⱼ / xᵀ B y`: the discrete replicator
dynamics, a multiplicative weights update, of the coordination game `(B, B)` in which the loci
are the players and alleles their strategies. Under weak selection, `B i j ∈ [1 - s, 1 + s]` with
`s < 1`, Mehta, Panageas and Piliouras (2015) show that every orbit converges to a fixed point,
that the update is a diffeomorphism of `Δ_M × Δ_N`, that the initial conditions converging to
linearly unstable fixed points form a null set, and hence that almost every initial condition
converges to a weakly stable Nash equilibrium of `(B, B)`, which is pure when the entries of each
row and of each column of `B` are distinct: a single allele then fixes at each locus.

Source: R. Mehta, I. Panageas and G. Piliouras, *Natural selection as an inhibitor of genetic
diversity: multiplicative weights updates algorithm and a conjecture of haploid genetics*,
Proceedings of ITCS 2015, ACM (2015), 73 (one-page abstract), doi:10.1145/2688073.2688118; full
version and numbering: arXiv:1408.6270v3, Theorem 4 (from Theorem 2, due to V. Losert and E. Akin,
*Dynamics of games and genes: discrete versus continuous time*, J. Math. Biol. 17 (1983), 241–251,
through Lemma 3), Definitions 5 and 8, Theorem 12 (Appendix A) and Theorem 13.
-/

@[expose] public section

open MeasureTheory Filter Topology Convexity
open scoped ContDiff

namespace WantedExt.Biology.PopulationGenetics.HaploidTwoLocusSelectionWanted

open MathlibExt.GameTheory.CoordinationReplicator
open Domains.Biology.PopulationGenetics.HaploidTwoLocusSelection

-- Not deferred: that the update maps `Δ_M × Δ_N` into itself is `replicatorMap_mem_range`;
-- smoothness of the update on an open set containing `Δ_M × Δ_N` is
-- `exists_isOpen_contDiffOn_replicatorMap`; that every linearly stable fixed point is a weakly
-- stable Nash equilibrium is `isWeaklyStable_of_isLinearlyStable` (Lemmas 9 and 10 of the
-- source); the inclusions behind parts 4 and 5, given parts 1 and 3, are
-- `setOf_not_tendsto_isWeaklyStable_subset` and `setOf_not_tendsto_isPure_subset`.
/-- **Haploid two-locus selection converges, and almost always to a loss of diversity**
(Mehta, Panageas and Piliouras 2015, Theorems 4, 12 and 13). Consider the haploid two-locus model
with alleles `i ∈ M` at the first locus and `j ∈ N` at the second (finite types) and haplotype
fitnesses `B i j ∈ [1 - s, 1 + s]` for some `s < 1` (weak selection), in linkage equilibrium: the
allele frequencies evolve by `alleleUpdate B`, `x'ᵢ = xᵢ (B y)ᵢ / xᵀ B y`,
`y'ⱼ = yⱼ (xᵀ B)ⱼ / xᵀ B y`, which is the discrete replicator dynamics `replicatorMap B` of the
coordination game `(B, B)` (`alleleUpdate_eq_replicatorMap`). A pair `w` of allele-frequency
vectors, a point of `Δ_M × Δ_N`, is given as a pair of points of the standard simplices, with
weight vectors `profileVec w`. Then:

1. (convergence) the orbit `t ↦ (alleleUpdate B)^[t] (profileVec w)` of every `w` converges to
   `profileVec r` for some pair `r` of mixed strategies that is a fixed point of the update;
2. (diffeomorphism) the update is injective on `Δ_M × Δ_N`, the range of `profileVec`, every
   point of `Δ_M × Δ_N` is the image of a point of it, and its inverse there is the restriction of
   a map that is smooth on an open set containing `Δ_M × Δ_N` (that the update maps `Δ_M × Δ_N`
   into itself is `replicatorMap_mem_range`, with `alleleUpdate_eq_replicatorMap`);
3. (unstable fixed points are avoided) for every `i₀ ∈ M` and `j₀ ∈ N`, the set of `w` whose orbit
   converges to a fixed point that is not linearly stable (`IsLinearlyStable`: its Jacobian on
   the tangent space of `Δ_M × Δ_N` has an eigenvalue of modulus greater than `1`) has Lebesgue
   measure zero in the affine chart `profileChart i₀ j₀`, which keeps the coordinates other than
   `x_{i₀}` and `y_{j₀}`;
4. (main result) for every `i₀` and `j₀`, the set of `w` whose orbit converges to no weakly
   stable Nash equilibrium of `(B, B)` (`IsWeaklyStable`) has Lebesgue measure zero in the chart
   `profileChart i₀ j₀`;
5. (fixation) if moreover the entries of each row of `B` are pairwise distinct and the entries of
   each column of `B` are pairwise distinct, then for every `i₀` and `j₀` the set of `w` whose orbit
   converges to no pure Nash equilibrium `(eᵢ, eⱼ)` of `(B, B)`, the state in which allele `i` is
   fixed at the first locus and allele `j` at the second, has Lebesgue measure zero in the chart
   `profileChart i₀ j₀`.

The source proves parts 1 and 2 (its Theorem 4) by reducing the update, through its Lemma 3, to
the discrete selection map of a symmetric matrix with positive entries, which by Losert and Akin
(1983) converges pointwise and is a diffeomorphism; part 3 is its Theorem 12 and parts 4 and 5 are
its Theorem 13. -/
theorem_wanted haploidTwoLocus_convergence_and_loss_of_diversity {M N : Type*} [Fintype M]
    [Fintype N] [DecidableEq M] [DecidableEq N] (B : Matrix M N ℝ) {s : ℝ} (hs : s < 1)
    (hB : ∀ i j, B i j ∈ Set.Icc (1 - s) (1 + s)) :
    (∀ w : StdSimplex ℝ M × StdSimplex ℝ N, ∃ r : StdSimplex ℝ M × StdSimplex ℝ N,
      Function.IsFixedPt (alleleUpdate B) (profileVec r) ∧
        Tendsto (fun t : ℕ => (alleleUpdate B)^[t] (profileVec w)) atTop
          (𝓝 (profileVec r))) ∧
    Set.InjOn (alleleUpdate B) (Set.range profileVec) ∧
    Set.SurjOn (alleleUpdate B) (Set.range profileVec) (Set.range profileVec) ∧
    (∃ G : (M → ℝ) × (N → ℝ) → (M → ℝ) × (N → ℝ), ∃ U : Set ((M → ℝ) × (N → ℝ)),
      IsOpen U ∧ Set.range profileVec ⊆ U ∧ ContDiffOn ℝ ∞ G U ∧
        Set.InvOn G (alleleUpdate B) (Set.range profileVec) (Set.range profileVec)) ∧
    (∀ (i₀ : M) (j₀ : N), volume (profileChart i₀ j₀ ''
      {w | ∃ r : StdSimplex ℝ M × StdSimplex ℝ N,
        Function.IsFixedPt (alleleUpdate B) (profileVec r) ∧
          ¬ IsLinearlyStable B (profileVec r) ∧
            Tendsto (fun t : ℕ => (alleleUpdate B)^[t] (profileVec w)) atTop
              (𝓝 (profileVec r))}) = 0) ∧
    (∀ (i₀ : M) (j₀ : N), volume (profileChart i₀ j₀ ''
      {w | ¬ ∃ r : StdSimplex ℝ M × StdSimplex ℝ N, IsWeaklyStable B r.1 r.2 ∧
        Tendsto (fun t : ℕ => (alleleUpdate B)^[t] (profileVec w)) atTop
          (𝓝 (profileVec r))}) = 0) ∧
    ((∀ i j j', j ≠ j' → B i j ≠ B i j') → (∀ j i i', i ≠ i' → B i j ≠ B i' j) →
      ∀ (i₀ : M) (j₀ : N), volume (profileChart i₀ j₀ ''
        {w | ¬ ∃ r : StdSimplex ℝ M × StdSimplex ℝ N, IsPure r.1 r.2 ∧
          MathlibExt.GameTheory.LemkeHowsonWanted.IsBimatrixNash B B r.1 r.2 ∧
            Tendsto (fun t : ℕ => (alleleUpdate B)^[t] (profileVec w)) atTop
              (𝓝 (profileVec r))}) = 0)

end WantedExt.Biology.PopulationGenetics.HaploidTwoLocusSelectionWanted
