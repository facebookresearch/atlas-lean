# Levels at which a maximal antichain of an ω₁-tree stays maximal form a club

Let $T = (\omega_1, \prec)$ be an $\omega_1$-tree, a [tree at](../aronszajn-suslin-and-special-trees/trees-in-set-theory/tree-at-a-cardinal.md) $\aleph_1$, whose underlying set is the ordinal $\omega_1$. For $\alpha < \omega_1$ let $T_\alpha = \{x \in T : \operatorname{ht}(x) < \alpha\}$ be the part of $T$ below level $\alpha$. An antichain of $T$ is a set of pairwise $\prec$-incomparable elements; it is maximal if every element of $T$ is comparable with one of its members. If $A$ is a maximal antichain of $T$, then

$$\{\alpha < \omega_1 : T_\alpha = \alpha \text{ and } A \cap \alpha \text{ is a maximal antichain of } T_\alpha\}$$

is a [club](../clubs-and-stationary-sets-in-well-orders/is-club.md) in $\omega_1$.

## Depends on

- [Tree at a cardinal](../aronszajn-suslin-and-special-trees/trees-in-set-theory/tree-at-a-cardinal.md), for $\omega_1$-trees, heights and levels
- [Club set](../clubs-and-stationary-sets-in-well-orders/is-club.md), for clubs in $\omega_1$

## Proof depends on

None among the pages. Monk proves closure directly and unboundedness with his Theorem 23.7 (p. 416): for an uncountable regular $\kappa$, the ordinals below $\kappa$ closed under fewer than $\kappa$ finitary operations form a club. He applies it to the height function, the supremum of each level, and a choice, for each node, of a member of $A$ comparable with it. No page states Theorem 23.7.

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, Lemma 23.14 (statement p. 420, proof p. 421), with Theorem 23.7 (p. 416).
