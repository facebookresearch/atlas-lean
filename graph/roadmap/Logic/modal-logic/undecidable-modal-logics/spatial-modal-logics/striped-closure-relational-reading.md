# Striped closure detects a change of stripe along a spatial path

Let $M$ be a topological temporal model over the nonnegative integers in their usual order. Suppose its spatial topology consists of the upward-closed subsets of a nonempty set $V$ with a reflexive, transitive relation $R$. Fix a spatial variable $s$ and an integer $N\ge 1$, and suppose the extension of $s$ is the same subset $B\subseteq V$ at every time $j$ with $0\le j\le N$. Write $C$ for spatial closure, $\neg$ for spatial complement, $\sqcap$ for intersection, and $\alpha\Rightarrow\beta$ for the union of the complement of $\alpha$ with $\beta$. For any spatio-temporal term $\tau$, put $S\tau=(s\Rightarrow C(\neg s\sqcap C\tau))\sqcap(\neg s\Rightarrow C(s\sqcap C\tau))$. Define $xR_s y$ for $x,y\in V$ by requiring a point $z\in V$ with $xRz$, $zRy$, and exactly one of $x,z$ in $B$. For every $0\le j\le N$ and every $x\in V$, the point $x$ belongs to the extension of $S\tau$ at $j$ if and only if some $y\in V$ with $xR_s y$ belongs to the extension of $\tau$ at $j$.

## Depends on

- [Model](../model.md)
- [Term](../term.md)

## Proof depends on

None.

## Sources

- D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining Spatial and Temporal Logics: Expressiveness vs. Complexity", Journal of Artificial Intelligence Research 23 (2005), doi:10.1613/jair.1537, Appendix B.2, proof of Theorem 3.6, definition of striped closure and its evaluation via the relation preceding the path construction, pp. 204–205.
