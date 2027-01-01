# The mod-two class of a closed walk detects its length parity

Let $G$ be a finite, nonempty, simple, connected graph with a parity embedding in the real projective plane $P$. For every closed walk $W$ in $G$, let $\ell(W)$ be its number of edge traversals, counted with multiplicity, and let $[W]$ be the class of its traced loop in $H_1(P;\mathbb F_2)$, the first homology group with coefficients in the field of two elements. Then $[W]=0$ if and only if $\ell(W)$ is even. A length-zero walk is constant and has class zero.

## Depends on

- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md), for the convention of counting each traversal in a walk's length.

## Proof depends on

- [Separating circles have zero mod-two class in the projective plane](projective-plane-circles-and-mod-two-class.md).
- Decomposition of a finite even-degree graph into edge-disjoint simple cycles and the computation $H_1(P;\mathbb F_2)\cong\mathbb F_2$.

Keep precisely the edges traversed an odd number of times by $W$. The resulting subgraph has even degree at each vertex because arrivals and departures in a closed walk pair up. Its mod-two edge chain represents $[W]$, and its edge count has the same parity as $\ell(W)$. Decompose the retained edges into edge-disjoint simple cycles: whenever an edge remains, the even degrees give a cycle, and deleting its edges preserves even degrees. Each even cycle has class zero because it separates $P$; each odd cycle has the unique nonzero class because it does not separate $P$. The sum of the cycle classes is therefore zero exactly when there are an even number of odd cycles, which is exactly when $\ell(W)$ is even. The empty decomposition gives zero on both sides of the parity calculation.

## Sources

- R. Fulek and J. Pach, *Thrackles: An Improved Upper Bound*, GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161, definitions of walk length, cycle, and parity embedding. The closed-walk criterion is derived from these clauses for use in the even-face consequence at the end of the section (not read; unverified).
