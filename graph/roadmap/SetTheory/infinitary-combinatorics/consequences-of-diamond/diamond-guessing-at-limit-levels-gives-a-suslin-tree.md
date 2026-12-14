# Diamond guessing at limit levels makes an ω₁-tree Suslin

Let $\langle A_\alpha : \alpha < \omega_1 \rangle$ be a sequence as in the [diamond principle](../diamond-principle/diamond-principle.md) at $\omega_1$, and let $T = (\omega_1, \prec)$ be an $\omega_1$-tree, a [tree at](../aronszajn-suslin-and-special-trees/trees-in-set-theory/tree-at-a-cardinal.md) $\aleph_1$, whose underlying set is the ordinal $\omega_1$. Suppose $T$ is eventually branching: for every $t \in T$ the set $\{s \in T : t \preceq s\}$ is not a chain. For $\alpha < \omega_1$ write $T_\alpha = \{x \in T : \operatorname{ht}(x) < \alpha\}$ and $\operatorname{Lev}_\alpha(T)$ for the $\alpha$-th level of $T$. Assume that for every limit ordinal $\alpha < \omega_1$ with $T_\alpha = \alpha$ and $A_\alpha$ a maximal antichain of $T_\alpha$, every $x \in \operatorname{Lev}_\alpha(T)$ lies above some $y \in A_\alpha$, that is, $y \prec x$. Then $T$ is a [Suslin tree](../aronszajn-suslin-and-special-trees/suslin-trees/suslin-tree.md).

## Depends on

- [Diamond principle](../diamond-principle/diamond-principle.md), for the sequence $\langle A_\alpha \rangle$
- [Tree at a cardinal](../aronszajn-suslin-and-special-trees/trees-in-set-theory/tree-at-a-cardinal.md), for $\omega_1$-trees, heights and levels
- [Suslin tree](../aronszajn-suslin-and-special-trees/suslin-trees/suslin-tree.md)

## Proof depends on

- [Branching Antichain](../aronszajn-suslin-and-special-trees/is-suslin-tree-at-of-splits.md), Monk's Proposition 22.8: an eventually branching $\omega_1$-tree all of whose antichains are countable is Suslin, so it suffices that every maximal antichain $A$ is countable
- [Levels at which a maximal antichain of an ω₁-tree stays maximal form a club](club-of-levels-where-a-maximal-antichain-is-maximal.md), for the club of $\alpha$ with $T_\alpha = \alpha$ and $A \cap \alpha$ maximal in $T_\alpha$
- [Stationary set](../clubs-and-stationary-sets-in-well-orders/is-stationary.md): the set of $\alpha$ with $A \cap \alpha = A_\alpha$ is stationary, so it meets that club; at such an $\alpha$ no element of height at least $\alpha$ lies in $A$, hence $A = A_\alpha$ is countable

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, Lemma 23.15 with its proof (p. 421); Chapter 22, the definition of an eventually branching tree (p. 382) and Proposition 22.8 (p. 383).
