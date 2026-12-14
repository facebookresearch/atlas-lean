# Recovering adjacency from a colored flip

Fix a finite partition $\mathcal P$ of the vertices of a simple undirected graph $G$, and a symmetric relation $F$ on the parts. Form the flip $H$ specified by $(\mathcal P,F)$ and give each part its own unary color predicate in $H$. There is a quantifier-free formula in this colored graph that defines the original adjacency of $G$. The formula uses just the table $F$ on the color names, not the individual vertices of $G$.

## Proof

For distinct vertices $u,v$, test whether their colors form a pair in $F$. This test is a finite disjunction of pairs of color predicates. If the test holds, use the negation of adjacency in $H$; otherwise use adjacency in $H$. Each case recovers the corresponding edge decision in $G$. The formula is false for $u=v$, so it defines no loops.

## Depends on

- [Flips on a bounded vertex partition](k-flips.md)

## Proof depends on

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739); [full version](https://arxiv.org/abs/2403.15201v2), Section 4, “Flips,” formula recovering the edge relation.
