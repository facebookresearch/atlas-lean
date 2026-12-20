# The diamond principle implies that there is a Suslin tree

If the [diamond principle](../diamond-principle/diamond-principle.md) holds at $\aleph_1$, then there is a [Suslin tree](../aronszajn-suslin-and-special-trees/suslin-trees/suslin-tree.md): a tree of height $\omega_1$ all of whose levels are countable, in which every chain and every antichain is countable.

Monk builds the tree on the underlying set $\omega_1$, with level $\alpha$ the set $\{\omega \cdot \alpha + m : m \in \omega\}$, by recursion on the height, so that every node has extensions on every higher level and every node splits at the next level. At a limit level $\alpha$, if the $\alpha$-th term $A_\alpha$ of the $\Diamond$-sequence is a maximal antichain of the tree built below $\alpha$, every node put on level $\alpha$ is chosen above some member of $A_\alpha$. For a maximal antichain $A$ of the final tree, the ordinals $\alpha$ such that the tree below $\alpha$ has underlying set $\alpha$ and $A \cap \alpha$ is a maximal antichain in it form a club in $\omega_1$, so some such $\alpha$ satisfies $A \cap \alpha = A_\alpha$; every node of height at least $\alpha$ then lies above a member of $A_\alpha$, so $A = A_\alpha$ is countable.

## Informally uses

- [Club set](../clubs-and-stationary-sets-in-well-orders/is-club.md): for the club of good levels of an antichain.
- [Levels at which a maximal antichain of an ω₁-tree stays maximal form a club](club-of-levels-where-a-maximal-antichain-is-maximal.md), Monk's Lemma 23.14 (pp. 420–421).
- [Diamond guessing at limit levels makes an ω₁-tree Suslin](diamond-guessing-at-limit-levels-gives-a-suslin-tree.md), Monk's Lemma 23.15 (p. 421), applied to the tree that Theorem 23.16 builds (pp. 422–423).
- [Branching Antichain](../aronszajn-suslin-and-special-trees/is-suslin-tree-at-of-splits.md), Monk's Proposition 22.8 (p. 383), through Lemma 23.15.

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, Lemma 23.14, Lemma 23.15 and Theorem 23.16 with their proofs; Chapter 22, Proposition 22.8 (for uncountable regular $\kappa$, an eventually branching $\kappa$-tree whose antichains all have size less than $\kappa$ is a $\kappa$-Suslin tree).
