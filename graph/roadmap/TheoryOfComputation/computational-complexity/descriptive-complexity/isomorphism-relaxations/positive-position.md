# Positive real entries give winning weak bijective positions

Let $k\ge 3$ be an integer. Suppose $X$ is a nonnegative real solution of $\mathrm{ISO}(k-1)$
for finite nonempty simple undirected graphs $G,H$. For every pair of vertex tuples
$\bar a\in V(G)^{k-1}$ and $\bar b\in V(H)^{k-1}$, set $p=\{(a_i,b_i):1\le i<k\}$.
Then

$$
 X_p>0\quad\Longrightarrow\quad (G,\bar a)\equiv_C^{<k}(H,\bar b).
$$

That is, player II has a winning strategy in the weak bijective $k$-pebble game from $p$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Sherali–Adams levels for graph isomorphism](real-levels.md)
- [Weak bijective $k$-pebble equivalence](../pebble-games/weak-bijective-game.md)

## Proof depends on

- [Good solutions of a compatibility equation](good-solutions.md)
- The support lemma and simultaneous stable partitions for the lifted move and edge relations.

## Expansion

Split off Corollary 5.11, retaining positivity wherever the initial solution was positive.
For each marked coordinate, record how II matches the possible replacements by class and
by adjacency to the old entry.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.1.2, Lemma 5.15 and proof, pp. 34–35; Corollary 5.11, p. 31; Lemma 5.3, pp. 24–25.
