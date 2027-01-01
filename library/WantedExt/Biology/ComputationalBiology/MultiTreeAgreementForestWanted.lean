/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.MultiTreeAgreementForest

/-!
# A linear kernel for the maximum agreement forest problem on several trees

Statements about the maximum agreement forest problem for a family of `t ≥ 2` binary phylogenetic
trees on a common set of taxa (`Domains.Biology.ComputationalBiology.MultiTreeAgreementForest`),
unrooted and rooted:

* `subtree_reduction_safe`, `chain_reduction_safe`: the subtree reduction and the chain reduction
  (to `r = min {max {k, 3}, t + 1}` taxa) do not change whether there is an agreement forest of
  size at most `k`;
* `kernel_unrooted`: if the trees are pairwise non-isomorphic, there is an agreement forest of size
  at most `k ≥ 2` and neither rule applies, every tree has at most `4 t r k - 4 t r - 3 r k` taxa;
* `rooted_subtree_reduction_safe`, `rooted_chain_reduction_safe`, `kernel_rooted`: the same for
  rooted trees, with the bound `(2 t r + 1) (k_r - 1) - r`.

Not stated here: that the truncation length `r` cannot be decreased (the instances with
`t ≥ 3` trees for which truncating to `t` taxa changes the optimum), and that `k` cannot be replaced
by `k - 1`.

## References

* S. Kelk, R. Meuwese, L. van Iersel, *A kernel for the maximum agreement forest problem on
  multiple binary phylogenetic trees*, Journal of Graph Algorithms and Applications 30 (2026),
  no. 1, 363–383, <https://doi.org/10.7155/jgaa.v30i1.3194>; open copy arXiv:2602.22281,
  <https://doi.org/10.48550/arXiv.2602.22281> (version 3, whose numbering is that of the journal).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.MultiTreeAgreementForestWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.ComputationalBiology.MultiTreeAgreementForest

variable {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}

/-- **The subtree reduction is safe.** Let `Ts` be a family of unrooted binary phylogenetic trees
on `X`, `S` a set of taxa that induces a common pendant subtree, `s ∈ S`, and `Ts' i` the
restriction of `Ts i` to `(X \ S) ∪ {s}`. Then `Ts` has an unrooted agreement forest of size at
most `k` if and only if `Ts'` has one.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 3, Lemma 1. -/
theorem_wanted subtree_reduction_safe (Ts : Fin t → UnrootedBinaryTree X) {S : Finset X}
    (hS : InducesCommonPendantSubtree Ts S) {s : X} (hs : s ∈ S)
    (Ts' : Fin t → UnrootedBinaryTree {x // x ∈ (Finset.univ \ S) ∪ {s}})
    (hT : ∀ i, IsRestrictionOf (Ts' i) (Ts i)) (k : ℕ) :
    (∃ F, IsAgreementForestOf Ts F ∧ F.parts.card ≤ k) ↔
      ∃ F', IsAgreementForestOf Ts' F' ∧ F'.parts.card ≤ k

/-- **The chain reduction is safe.** Let `Ts` be a family of `t ≥ 2` unrooted binary phylogenetic
trees on `X`, `x` a common `m`-chain with `m > r`, `r = chainLength k t = min {max {k, 3}, t + 1}`,
and `Ts' i` the restriction of `Ts i` to the taxa that remain after the chain is truncated to its
first `r` taxa (`chainTruncation`). Then `Ts` has an unrooted agreement forest of size at most `k`
if and only if `Ts'` has one.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 3.1, Lemma 2. -/
theorem_wanted chain_reduction_safe (Ts : Fin t → UnrootedBinaryTree X) (ht : 2 ≤ t) (k : ℕ)
    {m : ℕ} {x : Fin m → X} (hx : IsCommonChain Ts x) (hm : chainLength k t < m)
    (Ts' : Fin t → UnrootedBinaryTree {y // y ∈ chainTruncation x (chainLength k t)})
    (hT : ∀ i, IsRestrictionOf (Ts' i) (Ts i)) :
    (∃ F, IsAgreementForestOf Ts F ∧ F.parts.card ≤ k) ↔
      ∃ F', IsAgreementForestOf Ts' F' ∧ F'.parts.card ≤ k

/-- **The unrooted kernel.** Let `Ts` be a family of `t ≥ 2` pairwise non-isomorphic unrooted binary
phylogenetic trees on `X` with an unrooted agreement forest of size at most `k ≥ 2`, such that
neither reduction rule applies: no set of at least two taxa induces a common pendant subtree, and
there is no common chain of length `m > r`, `r = chainLength k t = min {max {k, 3}, t + 1}`. Then
every tree has at most `4 t r k - 4 t r - 3 r k` taxa.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 4, Theorem 1 (with Lemmas 3 and 4). -/
theorem_wanted kernel_unrooted (Ts : Fin t → UnrootedBinaryTree X) (ht : 2 ≤ t)
    (hTs : ∀ i j, (Ts i).Iso (Ts j) → i = j) {k : ℕ} (hk : 2 ≤ k)
    (hF : ∃ F, IsAgreementForestOf Ts F ∧ F.parts.card ≤ k)
    (hsub : ¬ ∃ S : Finset X, 2 ≤ S.card ∧ InducesCommonPendantSubtree Ts S)
    (hchain : ∀ m, chainLength k t < m → ¬ ∃ x : Fin m → X, IsCommonChain Ts x) :
    (Fintype.card X : ℤ) ≤ unrootedKernelBound k t

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The subtree reduction is safe for rooted trees.** Let `Ts` be a family of rooted binary
phylogenetic trees (`ρ`-augmented unrooted trees on `Y`), `S` a set of taxa that induces a common
pendant subtree, `s ∈ S`, and `Ts' i` the restriction of `Ts i` to `(Y \ S) ∪ {s}` (which contains
`ρ`, the element `ρ'` below). Then `Ts` has a rooted agreement forest of size at most `k_r` if and
only if `Ts'` has one.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 4.1 (stated there as going through
unchanged for rooted trees). -/
theorem_wanted rooted_subtree_reduction_safe {ρ : Y} (Ts : Fin t → UnrootedBinaryTree Y)
    {S : Finset Y} (hS : InducesCommonRootedPendantSubtree ρ Ts S) {s : Y} (hs : s ∈ S)
    (Ts' : Fin t → UnrootedBinaryTree {y // y ∈ (Finset.univ \ S) ∪ {s}})
    (ρ' : {y // y ∈ (Finset.univ \ S) ∪ {s}}) (hρ' : (ρ' : Y) = ρ)
    (hT : ∀ i, IsRestrictionOf (Ts' i) (Ts i)) (kr : ℕ) :
    (∃ F, IsRootedAgreementForestOf ρ Ts F ∧ F.parts.card ≤ kr) ↔
      ∃ F', IsRootedAgreementForestOf ρ' Ts' F' ∧ F'.parts.card ≤ kr

/-- **The chain reduction is safe for rooted trees.** Let `Ts` be a family of `t ≥ 2` rooted binary
phylogenetic trees (`ρ`-augmented), `x` a common `m`-chain with `m > r`,
`r = chainLength k_r t`, and `Ts' i` the restriction of `Ts i` to the taxa that remain after the
chain is truncated to its first `r` taxa (`chainTruncation`, which keeps `ρ`, the element `ρ'`
below). Then `Ts` has a rooted agreement forest of size at most `k_r` if and only if `Ts'` has one.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 4.1, Lemma 5. -/
theorem_wanted rooted_chain_reduction_safe {ρ : Y} (Ts : Fin t → UnrootedBinaryTree Y)
    (ht : 2 ≤ t) (kr : ℕ) {m : ℕ} {x : Fin m → Y} (hx : IsCommonRootedChain ρ Ts x)
    (hm : chainLength kr t < m)
    (Ts' : Fin t → UnrootedBinaryTree {y // y ∈ chainTruncation x (chainLength kr t)})
    (ρ' : {y // y ∈ chainTruncation x (chainLength kr t)}) (hρ' : (ρ' : Y) = ρ)
    (hT : ∀ i, IsRestrictionOf (Ts' i) (Ts i)) :
    (∃ F, IsRootedAgreementForestOf ρ Ts F ∧ F.parts.card ≤ kr) ↔
      ∃ F', IsRootedAgreementForestOf ρ' Ts' F' ∧ F'.parts.card ≤ kr

/-- **The rooted kernel.** Let `Ts` be a family of `t ≥ 2` pairwise non-isomorphic rooted binary
phylogenetic trees (`ρ`-augmented unrooted trees on `Y`, with the taxa `Y \ {ρ}`) with a rooted
agreement forest of size at most `k_r ≥ 2`, such that neither reduction rule applies: no set of at
least two taxa induces a common pendant subtree, and there is no common chain of length `m > r`, `r
= chainLength k_r t`. Then every tree has at most `(2 t r + 1) (k_r - 1) - r` taxa.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Theorem 2 (with Lemmas 6 and 7). -/
theorem_wanted kernel_rooted {ρ : Y} (Ts : Fin t → UnrootedBinaryTree Y) (ht : 2 ≤ t)
    (hTs : ∀ i j, (Ts i).Iso (Ts j) → i = j) {kr : ℕ} (hk : 2 ≤ kr)
    (hF : ∃ F, IsRootedAgreementForestOf ρ Ts F ∧ F.parts.card ≤ kr)
    (hsub : ¬ ∃ S : Finset Y, 2 ≤ S.card ∧ InducesCommonRootedPendantSubtree ρ Ts S)
    (hchain : ∀ m, chainLength kr t < m → ¬ ∃ x : Fin m → Y, IsCommonRootedChain ρ Ts x) :
    ((Finset.univ.erase ρ).card : ℤ) ≤ rootedKernelBound kr t

end WantedExt.Biology.ComputationalBiology.MultiTreeAgreementForestWanted
