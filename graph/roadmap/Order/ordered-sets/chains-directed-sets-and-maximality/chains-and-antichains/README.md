# Chains and antichains

Let $X$ be a partially ordered type in any universe. A nonempty finite chain in $X$ consists of a finite subset $A$ of $X$, a witness that $A$ is nonempty, and the condition that for all $a,b\in A$ either $a\le b$ or $b\le a$.

## Idea

This is a set of points, not a sequence: changing the order in which its points are written does not change the chain.

## Statements

- [Nonempty finite chains (`PartialOrder.NonemptyFiniteChains`)](nonempty-finite-chains.md).
- [Pairwise relations on a union of nested sets (`IsChain.pairwise_sUnion`)](pairwise-relations-on-a-union-of-nested-sets.md). This treats chains whose members are themselves sets and tests a relation across their union.
