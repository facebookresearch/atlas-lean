/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LeafReconstructibilityNetworks

/-!
# Known-order leaf reconstruction of unrooted networks

Section 3 of van Iersel and Moulton fixes the vertex set of a competing reconstruction. Both
networks below have the same leaf labels and the same internal vertex type `Fin n`. Competitors
need not share the original network's degree sequence, level or decomposition type. These targets
are distinct from the proved comparison with unknown order for the five-leaf star.
-/

@[expose] public section

namespace Phylogenetics.LeafDeck.Network

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The full leaf deck determines the tree among all phylogenetic networks on the same vertex
set with the same leaf labels. A known-order competitor need not be a tree; this does not assert
reconstruction against competitors of unknown order.
Hypothesis: the input is a phylogenetic tree.
Hypothesis: there are at least five labels.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3 and Theorem 1. -/
theorem_wanted tree_determined_by_deck (N : Network X n) (hT : N.IsPhylogeneticTree)
    (hX : 5 ≤ Fintype.card X) : N.DeterminesAtKnownOrder Finset.univ

/-- At most two leaf cards determine a decomposable network among phylogenetic networks on the
same vertex set with the same labels. This is known-order, not unknown-order, reconstruction.
Hypothesis: the input is a phylogenetic network.
Hypothesis: there is a nontrivial cut edge.
Hypothesis: there are at least five labels.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3, Theorem 2 and Corollary 6. -/
theorem_wanted decomposable_two_cards (N : Network X n) (hN : N.IsPhylogenetic)
    (hD : N.IsDecomposable) (hX : 5 ≤ Fintype.card X) :
    ∃ U : Finset X, U.card ≤ 2 ∧ N.DeterminesAtKnownOrder U

/-- At most two leaf cards determine a binary network of level at most four among phylogenetic
networks on the same vertex set with the same labels. The comparison is at known order, not
unknown order; the competitor need not be binary or have level at most four.
Hypothesis: the input is a phylogenetic network.
Hypothesis: its internal vertices have degree three.
Hypothesis: its level is at most four.
Hypothesis: there are at least five labels.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3 and Theorem 4. -/
theorem_wanted lowLevel_two_cards (N : Network X n) (hN : N.IsPhylogenetic)
    (hB : N.IsBinary) (hL : N.LevelAtMost 4) (hX : 5 ≤ Fintype.card X) :
    ∃ U : Finset X, U.card ≤ 2 ∧ N.DeterminesAtKnownOrder U

/-- The full deck determines a binary network satisfying both leaf-count bounds among
phylogenetic networks on the same vertex set with the same labels. This is known-order, not
unknown-order, reconstruction. Removing the pendant edges and their leaves does not change the
difference between the numbers of edges and vertices.
Hypothesis: the input is a phylogenetic network.
Hypothesis: every internal vertex has degree three.
Hypothesis: there are at least five labels.
Hypothesis: there are at least `6(|E|−|V|)+1` labels, with signed subtraction.
Sources: van Iersel and Moulton, SIAM J. Discrete Math. 32 (2018), §3 and Corollary 5.3
(maximum of the two bounds); arXiv:1701.08982, §3 and proof of Corollary 4. -/
theorem_wanted binary_manyLeaves (N : Network X n) (hN : N.IsPhylogenetic) (hB : N.IsBinary)
    (hX : 5 ≤ Fintype.card X)
    (hE : 6 * (((N.edges.filter fun e => ¬ e.IsDiag).card : ℤ) - n) + 1 ≤ Fintype.card X) :
    N.DeterminesAtKnownOrder Finset.univ

end Phylogenetics.LeafDeck.Network
