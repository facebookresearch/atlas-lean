# For n ≥ 2, the homotopy group π_n of a wedge of n-spheres is free abelian, with basis the classes of the inclusions of the wedge summands

Let $n \ge 2$, let $(S^n_\alpha)_{\alpha \in A}$ be a family of $n$-spheres indexed by an arbitrary set $A$, and let $W = \bigvee_{\alpha \in A} S^n_\alpha$ be their wedge sum with wedge point $x_0$. Let $\iota_\alpha\colon S^n_\alpha \to W$ be the inclusions of the summands. Then $\pi_n(W, x_0)$ is a free abelian group with basis $\{[\iota_\alpha] : \alpha \in A\}$.

## Proof sketch

First let $A$ be finite. The product $P = \prod_\alpha S^n_\alpha$ is a CW complex whose $n$-skeleton is $W$; its other cells have dimension $\ge 2n \ge n+2$. So $(P, W)$ is $(n+1)$-connected, and the long exact sequence of the pair makes $\pi_n(W) \to \pi_n(P)$ an isomorphism. Via the projections, $\pi_n(P) \cong \bigoplus_\alpha \pi_n(S^n_\alpha)$, each factor infinite cyclic on the identity. Projection $\gamma$ composed with $\iota_\alpha$ is the identity or constant, so the $[\iota_\alpha]$ map to a basis. For arbitrary $A$, maps $S^n \to W$ and their homotopies have compact image, which lies in a finite subcomplex, hence in a finite subwedge, so the finite case applies.

## Depends on

- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../higher-homotopy-groups/homotopy-group.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Topological space](../../../topological-spaces/topological-space.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Coinduced topology and the quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Wedge Summand](../../../not-yet-classified/based-cwcomplex/wedge-summand.md)
- [Unit sphere $S^n$ in Euclidean space $\mathbb{R}^{n+1}$](../../../manifolds-geometric-topology/annulus-theorem/sph.md)
- [Wedge sum of pointed spaces](wedge-sum-of-pointed-spaces.md)
- [Free abelian group on a set](../../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/free-abelian-groups-and-the-forgetful-functor/statement.md)

## Proof depends on

- [Long exact sequence of homotopy groups of a pair](../higher-homotopy-groups/homotopy-les-pair.md)
- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](../higher-homotopy-groups/cw-pair-high-cells-connected.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*[\alpha] = [f \circ \alpha]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](../higher-homotopy-groups/homotopy-group-induced-homomorphism.md)
- [For $n \ge 1$, $\pi_n(X, x_0)$ is in bijection with based homotopy classes of maps $(S^n, s_0) \to (X, x_0)$, via $I^n/\partial I^n \cong S^n$](../higher-homotopy-groups/homotopy-group-based-sphere-maps.md)
- [CW complexes](../cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../cw-subcomplex.md)
- [Homotopy groups of a product of spaces](homotopy-group-of-product.md)
- [The $n$-th homotopy group of the $n$-sphere is infinite cyclic](pi-n-sphere-isomorphic-to-integers.md)
- [Compact subset](../../../compactness/compact-subsets/compact-subset.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [The wedge of a family of based CW complexes](../../../not-yet-classified/based-cwcomplex/wedge.md)
- [The one-point CW complex](../../../not-yet-classified/based-cwcomplex/punit.md) for the empty product
- [Product cells for two countable CW complexes](cw-product-of-two-countable-complexes.md) for the binary product step
- [Finite CW complexes are compact](../../../not-yet-classified/is-compact-of-finite.md)
- [Compactness of products](../../../compactness/tychonoff-theorem.md)
- [Continuous images of compact sets are compact](../../../compactness/compact-subsets/image-of-compact-subset.md)
- [Compact subsets of CW complexes lie in finite subcomplexes](cw-compact-subset-finite-subcomplex.md)

## Expansion

- Prove that a finite product of finite [CW complexes](../cw-complex.md) equipped with the [product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) carries the product CW structure whose cells are the products of one cell from each factor (Hatcher, 2002, Appendix, Theorem A.6, p. 524).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, author's revised PDF, §§10.1–10.2, pp. 73–74 (spheres and wedges as CW complexes), §13.2, p. 99 (proof of the suspension lemma for a wedge of spheres), and §15.1, p. 118 (proof of the lemma on the Hurewicz map for a wedge of spheres).
