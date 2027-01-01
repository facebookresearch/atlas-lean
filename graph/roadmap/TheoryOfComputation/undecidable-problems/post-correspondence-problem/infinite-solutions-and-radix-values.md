# Infinite solutions of the Post correspondence problem and distances of radix values

Let $s \ge 1$, $b = s + 2$, and for a word $u = u_1 \cdots u_m$ over $\{1, \dots, s\}$ let
$r(u) = \sum_{i=1}^m u_i b^{-i} \in [0, 1)$. Let $h, g \colon A^* \to \{1, \dots, s\}^*$ be morphisms, $A$ a finite nonempty alphabet, with
$h(a)$ and $g(a)$ nonempty for every $a \in A$. The following are equivalent:

1. $(h, g)$ has an infinite solution in the sense of
   [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md): an infinite word $\omega$ over $A$ such that for every finite prefix $u$ of
   $\omega$ one of the words $h(u)$, $g(u)$ is a prefix of the other;
2. $\inf\{|r(h(w)) - r(g(w))| : w \in A^*,\ w \text{ nonempty}\} = 0$.

The base matters. For binary expansions with the digits $0$ and $1$, the words $1$ and $10$ have the same value, and the
equivalence fails for $A = \{a\}$, $h(a) = 1$, $g(a) = 10$.

## Expansion

A good expansion adds a page for the estimate that two words which differ at one of their first $m$ positions have values at
distance at least $b^{-m}/(s+1)$.

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md),
  for the passage from a tree of finite words to an infinite word

## Sources

- The result is derived here.
