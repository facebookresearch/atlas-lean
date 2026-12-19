# Hairy path-of-sets systems from large treewidth

**Theorem (Chuzhoy–Tan, Theorem 2.3).** There are constants $c,c'>0$ such that for integers $k,w,\ell>1$ satisfying

$$
\frac{k}{(\log_2 k)^{c'}}>cw\ell^{48},
$$

every finite simple graph $G$ of treewidth at least $k$ has a subgraph of maximum degree at most $3$ containing a hairy path-of-sets system of width $w$ and length $\ell$.

The system consists of a path-of-sets system, strong in the sense of Chuzhoy and Tan, of width $w$ and length $\ell$ with clusters $C_1,\ldots,C_\ell$ and terminal sets $A_i,B_i$, together with pairwise disjoint connected subgraphs $S_1,\ldots,S_\ell$ disjoint from the original clusters and their connecting paths. For each $i$, it has $w$-element sets $X_i\subseteq V(C_i)\setminus(A_i\cup B_i)$ and $Y_i\subseteq V(S_i)$, with $A_i$ and $X_i$ linked in $C_i$ and $Y_i$ node-well-linked in $S_i$, again tested on disjoint subsets. There are $w$ paths from $X_i$ to $Y_i$ for each $i$. Across all $i$ these paths are pairwise vertex-disjoint, avoid the original connecting paths, and have no internal vertices in any $C_j$ or $S_j$.

## Depends on

- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Strong path-of-sets system](strong-path-of-sets-system.md)

## Sources

- J. Chuzhoy and Z. Tan, “Towards tight(er) bounds for the excluded grid theorem,” *Journal of Combinatorial Theory, Series B* 146:219–265, 2021, [DOI](https://doi.org/10.1016/j.jctb.2020.09.010); arXiv:1901.07944v1, §2, logarithm convention, p. 4, and definition of a hairy path-of-sets system and Theorem 2.3, p. 6.
