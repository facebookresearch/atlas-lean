# Crossbar or strong path-of-sets minor

**Theorem (Chuzhoy–Tan, Theorem 3.1).** There is an absolute constant $c>0$ such that the following holds. Let $g\ge 2$ be an integral power of $2$. Let $A,B,X$ be pairwise disjoint vertex sets of a graph $H$, each of cardinality $\kappa\ge 2^{22}g^9\log_2 g$, and suppose every vertex of $X$ has degree $1$ in $H$. Suppose there are $\kappa$ pairwise vertex-disjoint paths from $A$ to $B$ and $\kappa$ pairwise vertex-disjoint paths from $A$ to $X$. Disjointness is required within each family, but the two families may intersect.

Then at least one of the following holds:

1. $H$ contains an $(A,B,X)$-crossbar of width $g^2$. It consists of $g^2$ pairwise vertex-disjoint paths from $A$ to $B$ and one attachment path $Q_P$ from each such path $P$ to $X$. The attachment paths are pairwise vertex-disjoint; each $Q_P$ meets $P$ only at its endpoint on $P$ and avoids every other $A$-to-$B$ path in the crossbar.
2. Some minor of $H$ contains a path-of-sets system, strong in the sense of Chuzhoy and Tan, of length and width both at least $\lceil c g^2\rceil$.

## Depends on

- [Strong path-of-sets system](strong-path-of-sets-system.md)

## Sources

- J. Chuzhoy and Z. Tan, “Towards tight(er) bounds for the excluded grid theorem,” *Journal of Combinatorial Theory, Series B* 146:219–265, 2021, [DOI](https://doi.org/10.1016/j.jctb.2020.09.010); arXiv:1901.07944v1, §2, logarithm convention, p. 4, and §3, definition of a crossbar and Theorem 3.1, p. 7.
