/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.DefiningCharacters

/-!
# Binary phylogenetic trees defined by at most three characters

Huber, Linz, Moulton and Semple determine which binary phylogenetic trees some set of at most
three characters defines: exactly those in which no internal subtree is isomorphic to the
snowflake. With at most two characters one defines exactly the trees in which no internal subtree
is isomorphic to the 3-star, which are the caterpillars. Every binary phylogenetic tree that no
set of at most three characters defines has at least twelve leaves, and on twelve leaves these
trees are the ones whose internal edges form a snowflake.

The trees, characters, convexity, defining sets, internal subtrees, caterpillars and the snowflake
are defined in `Domains.Biology.Phylogenetics.DefiningCharacters`; the statement takes Mathlib's
`SimpleGraph.starGraph (0 : Fin 4)`, a centre joined to three leaves, for the 3-star. The case of
at most two taxa is proved in the definitions module
(`isDefinedByAtMost_characterization_of_card_le_two`).

## References

* [K. T. Huber, S. Linz, V. Moulton and C. Semple, *Phylogenetic trees defined by at most three
  characters* (§§1–4)][huber2023threecharacters]
-/

public section

namespace WantedExt.Biology.Phylogenetics.TreesDefinedByThreeCharactersWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.Phylogenetics.DefiningCharacters
open Domains.Biology.Phylogenetics.DefiningCharacters.PhylogeneticTree

/-- **Binary phylogenetic trees defined by two or three characters.**
Let $X$ be a finite set of taxa. A binary phylogenetic $X$-tree is a finite tree
whose leaves (vertices of degree one) are labelled bijectively by $X$ and whose other vertices all
have degree three; a phylogenetic $X$-tree only asks these other vertices to have degree at least
three. The characters on $X$ are the partitions of $X$ into nonempty parts. A character is convex on
a phylogenetic $X$-tree $T$ when no vertex of $T$ lies both on the smallest subtree of $T$
containing the leaves of one part and on the smallest subtree containing the leaves of another part.
A set $\mathcal C$ of characters on $X$ defines $T$ when every character of $\mathcal C$ is convex
on $T$, and every phylogenetic $X$-tree on which every character of $\mathcal C$ is convex is
isomorphic to $T$ by a graph isomorphism preserving the leaf labels. An edge of $T$ is internal when
neither of its ends is a leaf, and, for a tree $H$, $T$ has an internal subtree isomorphic to $H$
when some injective map from the vertices of $H$ to the vertices of $T$ sends every edge of $H$ to
an internal edge of $T$. The snowflake is the tree with ten vertices made of a centre whose three
neighbours each have two further neighbours, and the 3-star is the tree with four vertices made of a
centre and three leaves. A caterpillar is a tree in which every vertex other than the leaves has a
leaf among its neighbours.

For every binary phylogenetic $X$-tree $T$:

1. some set of at most three characters on $X$ defines $T$ exactly when no internal subtree of
   $T$ is isomorphic to the snowflake;
2. some set of at most two characters on $X$ defines $T$ exactly when no internal subtree of $T$
   is isomorphic to the 3-star, and no internal subtree of $T$ is isomorphic to the 3-star exactly
   when $T$ is a caterpillar;
3. if no set of at most three characters on $X$ defines $T$, then $|X| \ge 12$;
4. if $|X| = 12$, then no set of at most three characters on $X$ defines $T$ exactly when the
   subgraph of $T$ induced by its vertices other than the leaves, whose edges are the internal
   edges of $T$, is isomorphic to the snowflake.

Moreover, if $|X| = 12$, then for some binary phylogenetic $X$-tree no set of at most three
characters on $X$ defines it.

Source: [K. T. Huber, S. Linz, V. Moulton and C. Semple, *Phylogenetic trees defined by at most
three characters* (item 1: Theorem 1, p. 3; item 2: Theorem 2, p. 3, Theorem 6, p. 6, and the
remark of §3 before Proposition 12, p. 9; items 3 and 4 and the last sentence: §1, p. 2 (the
paragraph citing Lemma 7), Figure 1, Lemma 7 and Theorems 1 and 15)][huber2023threecharacters],
which states these results for at least three taxa, its standing assumption (§2, p. 4); for at most
two taxa they are derived here. -/
theorem_wanted isDefinedByAtMost_characterization {X : Type} [Fintype X] [DecidableEq X] :
    (∀ T : UnrootedBinaryTree X,
      (IsDefinedByAtMost 3 (T : PhylogeneticTree X) ↔
        ¬ HasInternalSubtree (T : PhylogeneticTree X) snowflake) ∧
      (IsDefinedByAtMost 2 (T : PhylogeneticTree X) ↔
        ¬ HasInternalSubtree (T : PhylogeneticTree X) (SimpleGraph.starGraph (0 : Fin 4))) ∧
      (¬ HasInternalSubtree (T : PhylogeneticTree X) (SimpleGraph.starGraph (0 : Fin 4)) ↔
        IsCaterpillar (T : PhylogeneticTree X)) ∧
      (¬ IsDefinedByAtMost 3 (T : PhylogeneticTree X) → 12 ≤ Fintype.card X) ∧
      (Fintype.card X = 12 → (¬ IsDefinedByAtMost 3 (T : PhylogeneticTree X) ↔
        Nonempty (T.G.induce {v | T.G.degree v ≠ 1} ≃g snowflake)))) ∧
    (Fintype.card X = 12 →
      ∃ T : UnrootedBinaryTree X, ¬ IsDefinedByAtMost 3 (T : PhylogeneticTree X))

end WantedExt.Biology.Phylogenetics.TreesDefinedByThreeCharactersWanted
