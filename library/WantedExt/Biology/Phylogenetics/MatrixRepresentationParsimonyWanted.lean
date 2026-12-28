/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MatrixRepresentationParsimony
public import WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-!
# Matrix representation with parsimony is not monotonic and not non-contradictory

Matrix representation with parsimony (MRP) sends a profile of unrooted phylogenetic trees to its
MRP trees: the unrooted phylogenetic trees on the taxa
(`WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted.UnrootedPhyloTree`,
non-binary trees included) whose parsimony score for the binary characters of the nontrivial
splits of the input trees (`Domains.Biology.Phylogenetics.MatrixRepresentationParsimony.mrpScore`)
is least among all of them. The input trees are given by their nontrivial splits
(`Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted.UnrootedTree`), and an MRP tree is
compared with them through its own nontrivial splits
(`Domains.Biology.Phylogenetics.MatrixRepresentationParsimony.graphSplits`). In both statements
below, the MRP trees of each profile are exactly the trees with one given set of nontrivial splits.

## Main results

* `not_monotone_mrp`: MRP is not monotonic.
* `not_isNonContradictory_mrp`: MRP is not non-contradictory.

## References

* [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of consensus
  methods and supertree methods*][fischer2025monotonicity]
-/

public section

namespace WantedExt.Biology.Phylogenetics.MatrixRepresentationParsimonyWanted

open Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted (UnrootedTree IsCompatibleWith)
open Domains.Biology.Phylogenetics.MatrixRepresentationParsimony (graphSplits mrpScore)
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (UnrootedPhyloTree)

/-- **MRP is not monotonic.** There are profiles $\mathcal P = (T_1, T_2, T_3)$ and
$\mathcal P' = (T'_1, T'_2, T'_3)$ of unrooted phylogenetic trees on four taxa (each represented by
its nontrivial splits), with $T'_i$ refining $T_i$ for every $i$ (every split of $T_i$ is a split
of $T'_i$), and trees $T$ and $T'$ on the four taxa such that:

- an unrooted phylogenetic tree $U$ on the four taxa (non-binary trees included) is an MRP tree of
  $\mathcal P$, that is, no unrooted phylogenetic tree on the four taxa has a smaller parsimony
  score for the binary characters of the splits of $\mathcal P$, exactly when the nontrivial
  splits of $U$ are those of $T$;
- likewise for $\mathcal P'$ and $T'$;
- $T'$ does not refine $T$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.5, p. 9)][fischer2025monotonicity]. -/
theorem_wanted not_monotone_mrp :
    ∃ P P' : Fin 3 → UnrootedTree (Fin 4), P ≤ P' ∧ ∃ T T' : UnrootedTree (Fin 4),
      (∀ U : UnrootedPhyloTree (Fin 4),
        (∀ U' : UnrootedPhyloTree (Fin 4), mrpScore P U.G U.label ≤ mrpScore P U'.G U'.label) ↔
          graphSplits U.G U.label = T.1) ∧
      (∀ U : UnrootedPhyloTree (Fin 4),
        (∀ U' : UnrootedPhyloTree (Fin 4), mrpScore P' U.G U.label ≤ mrpScore P' U'.G U'.label) ↔
          graphSplits U.G U.label = T'.1) ∧
      ¬ T ≤ T'

/-- **MRP is not non-contradictory.** There are a profile $(T_1, T_2)$ of unrooted phylogenetic
trees on seven taxa (each represented by its nontrivial splits) and a tree $T$ on the seven taxa
such that:

- an unrooted phylogenetic tree $U$ on the seven taxa (non-binary trees included) is an MRP tree of
  the profile, that is, no unrooted phylogenetic tree on the seven taxa has a smaller parsimony
  score for the binary characters of the splits of the profile, exactly when the nontrivial splits
  of $U$ are those of $T$;
- some split of $T$ is compatible with neither $T_1$ nor $T_2$: for each $i$ it is not compatible
  with some split of $T_i$.

Source: [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of
consensus methods and supertree methods* (Theorem 3.7, p. 10)][fischer2025monotonicity]. -/
theorem_wanted not_isNonContradictory_mrp :
    ∃ P : Fin 2 → UnrootedTree (Fin 7), ∃ T : UnrootedTree (Fin 7),
      (∀ U : UnrootedPhyloTree (Fin 7),
        (∀ U' : UnrootedPhyloTree (Fin 7), mrpScore P U.G U.label ≤ mrpScore P U'.G U'.label) ↔
          graphSplits U.G U.label = T.1) ∧
      ∃ A ∈ T.1, ∀ i, ¬ IsCompatibleWith A (P i)

end WantedExt.Biology.Phylogenetics.MatrixRepresentationParsimonyWanted
