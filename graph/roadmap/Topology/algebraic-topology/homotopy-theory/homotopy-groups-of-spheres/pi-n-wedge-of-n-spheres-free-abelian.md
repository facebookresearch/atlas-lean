# For n ≥ 2, the homotopy group π_n of a wedge of n-spheres is free abelian, with basis the classes of the inclusions of the wedge summands

Let $n \ge 2$, let $(S^n_\alpha)_{\alpha \in A}$ be a family of $n$-spheres indexed by an arbitrary set $A$, and let $W = \bigvee_{\alpha \in A} S^n_\alpha$ be their wedge sum with wedge point $x_0$. Let $\iota_\alpha\colon S^n_\alpha \to W$ be the inclusions of the summands. Then $\pi_n(W, x_0)$ is a free abelian group with basis $\{[\iota_\alpha] : \alpha \in A\}$.

## Proof sketch

First let $A$ be finite. The product $P = \prod_\alpha S^n_\alpha$ is a CW complex whose $n$-skeleton is $W$; its other cells have dimension $\ge 2n \ge n+2$. So $(P, W)$ is $(n+1)$-connected, and the long exact sequence of the pair makes $\pi_n(W) \to \pi_n(P)$ an isomorphism. Via the projections, $\pi_n(P) \cong \bigoplus_\alpha \pi_n(S^n_\alpha)$, each factor infinite cyclic on the identity. Projection $\gamma$ composed with $\iota_\alpha$ is the identity or constant, so the $[\iota_\alpha]$ map to a basis. For arbitrary $A$, maps $S^n \to W$ and their homotopies have compact image, which lies in a finite subcomplex, hence in a finite subwedge, so the finite case applies.

## Depends on

- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../higher-homotopy-groups/homotopy-group.md)

## Proof depends on

- [Long exact sequence of homotopy groups of a pair](../higher-homotopy-groups/homotopy-les-pair.md)
- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](../higher-homotopy-groups/cw-pair-high-cells-connected.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*[\alpha] = [f \circ \alpha]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](../higher-homotopy-groups/homotopy-group-induced-homomorphism.md)
- [For $n \ge 1$, $\pi_n(X, x_0)$ is in bijection with based homotopy classes of maps $(S^n, s_0) \to (X, x_0)$, via $I^n/\partial I^n \cong S^n$](../higher-homotopy-groups/homotopy-group-based-sphere-maps.md)
- [CW complexes](../cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../cw-subcomplex.md)
- [Homotopy groups of a product of spaces](homotopy-group-of-product.md)
- [The $n$-th homotopy group of the $n$-sphere is infinite cyclic](pi-n-sphere-isomorphic-to-integers.md)
- [Topological space](../../../topological-spaces/topological-space.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Compact subset](../../../compactness/compact-subsets/compact-subset.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Coinduced topology and the quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Wedge Summand](../../../not-yet-classified/based-cwcomplex/wedge-summand.md)

## Expansion

- Define the free abelian group on a set $A$ as the [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) $\bigoplus_{\alpha \in A} \mathbb Z$ of finite formal integer linear combinations of elements of $A$, which form a basis (used without proof in Hatcher, 2002, Section 4.2, Example 4.26, p. 363).
- Define the wedge sum $\bigvee_{\alpha \in A} (X_\alpha, x_\alpha)$ of a family of pointed [topological spaces](../../../topological-spaces/topological-space.md) as the [quotient](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md) of their disjoint union $\bigsqcup_{\alpha \in A} X_\alpha$ obtained by identifying all basepoints $x_\alpha$ to a single wedge point $x_0$, with main's convention (see [Wedge Summand](../../../not-yet-classified/based-cwcomplex/wedge-summand.md)) that for empty $A$ the wedge sum is the one-point space $\{x_0\}$ (Hatcher, 2002, Chapter 0, p. 10).
- Define the unit $n$-sphere $S^n = \{x \in \mathbb{R}^{n+1} : \|x\| = 1\}$ with the [subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md) (Hatcher, 2002, Standard Notations, p. xii).
- Prove that a finite product of finite [CW complexes](../cw-complex.md) equipped with the [product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) carries the product CW structure whose cells are the products of one cell from each factor (Hatcher, 2002, Appendix, Theorem A.6, p. 524).
- Prove that every [compact subset](../../../compactness/compact-subsets/compact-subset.md) of a [CW complex](../cw-complex.md) is contained in a finite [subcomplex](../cw-subcomplex.md) (Hatcher, 2002, Appendix, Proposition A.1, p. 520).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
