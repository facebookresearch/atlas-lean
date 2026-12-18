# Dinur–Mossel–Regev: conditional hardness of approximate coloring

Dinur, Mossel and Regev showed that Khot's 2-to-1 conjecture implies NP-hardness of coloring q-colorable graphs with Q colors for all constants 4 at most q less than Q.

**Theorem (Dinur–Mossel–Regev, 2009).** A 2-to-1 label cover instance is a bipartite graph $(U \cup V, E)$ with label sets $[2R]$ for $U$ and $[R]$ for $V$, and for every edge $e = (u, v)$ a map $\pi_e : [2R] \to [R]$ under which every element of $[R]$ has exactly two preimages; a labeling satisfies $e$ if $\pi_e(\ell(u)) = \ell(v)$. Khot's 2-to-1 conjecture states that for every $\gamma > 0$ there is $R$ such that it is $\mathrm{NP}$-hard to distinguish 2-to-1 label cover instances with label size $R$ that are completely satisfiable from those in which every labeling satisfies at most a $\gamma$ fraction of the edges. Dinur, Mossel and Regev prove: assuming the 2-to-1 conjecture, for all constants $4 \le q < Q$ it is $\mathrm{NP}$-hard to distinguish graphs of chromatic number at most $q$ from graphs of chromatic number greater than $Q$.

## Expansion

The reduction replaces each label-cover vertex by a block of vertices indexed by $[q]^{R}$ (or $[q]^{2R}$) and connects blocks according to a noisy Markov operator on $[q]$ whose transitions are proper-coloring moves, combined with the 2-to-1 projections. Completeness: a satisfying labeling yields a proper $q$-coloring by dictator functions. Soundness: a large independent set in a block is a function with large measure; by a new invariance principle for low-influence functions on correlated product spaces and Borell's Gaussian isoperimetric inequality, a large independent set without influential coordinates cannot exist, and the influential coordinates decode a labeling satisfying a $\gamma$ fraction of the edges. The source also gives a $q = 3$ result under a different hypothesis with $\alpha$-shaped constraints, which is not part of this page.

Key unstated prerequisites needed before this node is ready for formalization:

- 2-to-1 label cover and Khot's 2-to-1 conjecture.
- Invariance principle for functions on correlated product spaces with low influences.
- Borell's Gaussian isoperimetric (noise stability) inequality.

## Depends on

- [Label Cover Theory](../two-to-two-games-and-grassmann-tests/label-cover-theory.md)

## Proof depends on

- [The Unique Games Conjecture](../pcp-constructions/the-unique-games-conjecture.md)
- [Label Cover Theory](../two-to-two-games-and-grassmann-tests/label-cover-theory.md)

## Sources

- I. Dinur, E. Mossel and O. Regev, "Conditional hardness for approximate coloring", SIAM Journal on Computing 39(3) (2009), 843–873, [doi:10.1137/07068062X](https://doi.org/10.1137/07068062X) (main theorem under the 2-to-1 conjecture).
