# Vertex links of the Davis complex

Let $(W,S)$ be a Coxeter system with $S$ finite, let $\Sigma(W,S)$ be its [Davis complex](davis-complex-of-a-coxeter-system.md) with the cells and the metric of Moussong, and let $v$ be a vertex of $\Sigma(W,S)$.

1. The [link](../cat-0-geometry-and-flat-torus/link-condition-for-piecewise-euclidean-complexes.md) of $v$ is isometric to the nerve $L(W,S)$ with the following piecewise spherical metric: the simplex of a nonempty spherical set $T\subseteq S$ is the spherical simplex spanned by linearly independent unit vectors $(u_t)_{t\in T}$ with $\langle u_s,u_t\rangle=-\cos(\pi/m_{st})$ for $s,t\in T$, that is, the set of the unit vectors of the form $\sum_{t\in T}c_tu_t$ with all $c_t\ge0$. So the link is a finite simplicial complex. Two vertices $s\ne t$ are joined by an edge if and only if $m_{st}<\infty$, and this edge has the length $\pi-\pi/m_{st}\ge\pi/2$.
2. This complex satisfies the metric flag condition: if $T\subseteq S$ is a nonempty set of vertices that are pairwise joined by edges, and the matrix $(\cos d_{st})_{s,t\in T}$ is positive definite, where $d_{st}$ is the length of the edge for $s\ne t$ and $d_{ss}=0$, then $T$ spans a simplex.

## Depends on

- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md)
- [The link condition for piecewise Euclidean complexes](../cat-0-geometry-and-flat-torus/link-condition-for-piecewise-euclidean-complexes.md), for the link of a vertex

## Proof depends on

- [Length in a Coxeter group and the signs of the images of the simple roots](../../../../GroupTheory/presentations-and-decision-problems/coxeter-matrices-and-coxeter-systems/length-and-the-signs-of-roots.md), for the cone of directions at a vertex of a Coxeter cell
- [A Coxeter group with positive definite canonical form is finite](../../../../GroupTheory/presentations-and-decision-problems/coxeter-matrices-and-coxeter-systems/positive-definite-form-gives-a-finite-group.md), for item 2
- [Matsumoto–Tits word theorem for Coxeter groups](matsumoto-tits-word-theorem-coxeter-groups.md), item 3, for the Coxeter systems of the special subgroups

## Expansion

- Source check: compare with Lemma 12.3.1 of the book cited below.

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Lemma 12.3.1 (not read; unverified). The proof given with this page is written out here.
