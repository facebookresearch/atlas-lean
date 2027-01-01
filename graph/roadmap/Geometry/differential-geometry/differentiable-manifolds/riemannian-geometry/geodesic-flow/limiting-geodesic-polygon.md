# Length comparison for a limiting geodesic polygon

Let $M$ be a compact connected finite-dimensional smooth Riemannian manifold without boundary, with intrinsic distance $d$. Let $(c_k)_{k\ge 1}$ be a sequence of continuous loops on $\mathbb R/\mathbb Z$, each $C^1$ up to the endpoints on the intervals of a finite subdivision of $[0,1]$. Suppose each loop has a single constant speed on all its $C^1$ pieces, bounded by a common $B\ge 0$. Choose $0<r<\operatorname{inj}(M)$, where $\operatorname{inj}(M)$ is the global injectivity radius, and an integer $N\ge 1$ with $B/N\le r/3$. Set $t_j=j/N$ for $0\le j\le N$ and assume $c_k(t_j)\to p_j$ for all these indices; in particular, $p_0=p_N$. For each $1\le j\le N$, join $p_{j-1}$ to $p_j$ on $[t_{j-1},t_j]$ by the unique constant-speed geodesic segment realizing their distance, using a constant segment if the endpoints agree. The resulting loop $c$ is freely homotopic to $c_k$ for all sufficiently large $k$, and

$$
L(c)=\sum_{j=1}^{N}d(p_{j-1},p_j)\le\liminf_{k\to\infty}L(c_k).
$$

Here $L$ is the integral of speed over one traversal, and a free homotopy is a continuous deformation through loops with no fixed base point.

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Geodesic velocity curves](is-geodesic-velocity-curve.md)
- [Injectivity Radius](../riemannian-exponential-map-injectivity-radius-an/injectivity-radius.md)

## Proof depends on

- [Homotopy of loops within the pointwise injectivity radius](short-joining-loop-homotopy.md)
- [Hopf–Rinow theorem](../hopf-rinow-theorem/hopf-rinow.md)

## Sources

- M. Ludewig, More differential geometry, course notes, version of August 30, 2023, §5.7, proof of Theorem 5.15, polygon construction and length comparison, pp. 8–9. https://matthias-ludewig.eu/NotesAddendum.pdf#page=8
