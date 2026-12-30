# The colored link of a vertex in a triangle division

Let $X=\{1,\ldots,6\}$, let $\mathcal D$ be an [admissible triangle division](admissible-triangle-divisions.md) on $X$, and choose $v\in X$. Put $Y=X\setminus\{v\}$ and write $\binom{Y}{2}$ for the set of two-element subsets of $Y$.

The **colored link at $v$** is the complete graph with vertex set $Y$, whose edge $e\in\binom{Y}{2}$ is colored by the unique part of $\mathcal D$ containing the triangle $e\cup\{v\}$. The parts themselves serve as the two colors, so no ordering of the parts is required.

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303. In arXiv:0710.5916v1 (2007), §1.2, p. 2, gives the edge-color rule for the chosen vertex $6$; relabeling gives the rule for any chosen vertex.
