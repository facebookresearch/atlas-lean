# Analytic edge refinements and density of smooth holonomies

Let $\Sigma$ be an oriented real-analytic three-manifold and $G=SU(2)$, the group of unitary complex $2\times 2$ matrices of determinant one. Work in a fixed trivialization of the trivial principal $G$-bundle. An edge is an oriented analytically embedded closed interval, analytic and regular through both endpoints. A graph $\gamma$ consists of finitely many such edges meeting only at common endpoints. A refinement expresses each old edge as a concatenation of new edges, allowing reversal.

Paths are finite concatenations of edges, modulo orientation-preserving reparametrization and insertion or deletion of retracings. A generalized connection $\bar A$ assigns an element of $G$ to each path, with no continuity requirement in the path. Constant paths have value one. If $p_1$ comes first, then

$$
\bar A(p_2\circ p_1)=\bar A(p_2)\bar A(p_1),\qquad
\bar A(p^{-1})=\bar A(p)^{-1}.
$$

Give the space $\overline{\mathcal A}$ of these assignments the topology of pointwise convergence on edges. For a graph with edge set $E(\gamma)$ let $p_\gamma$ record its edge values in $G^{E(\gamma)}$. Refinement maps forget unused labels and multiply the labels along each old edge, inverting reversed labels and putting later factors on the left. The empty graph gives a one-point space.

Every finite family of graphs has a common refinement. The map $\bar A\mapsto(p_\gamma(\bar A))_\gamma$ is a homeomorphism onto the compact Hausdorff inverse limit: the subspace of the product of all graph spaces consisting of tuples compatible with every refinement map.

The holonomies of smooth connections realize every tuple on any one graph and form a dense subset of $\overline{\mathcal A}$. Here a smooth connection is given by a smooth one-form $A$ on $\Sigma$ with traceless skew-Hermitian matrix values. Its holonomy along $e:[0,1]\to\Sigma$ is $U(1)$, where

$$
U'(t)=-A_{e(t)}(e'(t))U(t),\qquad U(0)=I.
$$

## Depends on

- [Smooth Manifold](../principal-bundles-and-yang-mills/smooth-manifold.md): here the charts have real-analytic transitions.
- [Principal Bundle](../principal-bundles-and-yang-mills/principal-bundle.md)
- [Connection forms, horizontal distributions and the affine space of principal connections](../principal-bundles-and-yang-mills/principal-ehresmann-connections.md): use the gauge potential in the fixed trivialization.
- [Smooth cylindrical functions of edge holonomies](../spin-networks-and-loop-variables/cylindrical-holonomy-functions.md): the path and graph conventions, not a smoothness condition on generalized connections.
- [Product topology](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Dense subset of a topological space](../../../Topology/topological-spaces/open-and-closed-sets/dense-subset.md)

## Proof depends on

- [Analyticity of a scalar local inverse](../../../Analysis/calculus-in-normed-spaces/analytic-maps/analytic-inverse-functions/analyticity-of-a-scalar-local-inverse.md)
- [The local zero alternative](../../../Analysis/calculus-in-normed-spaces/analytic-maps/isolated-zeros-of-analytic-maps/the-local-zero-alternative.md)
- [The special unitary group is compact](../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-special-unitary-group.md)
- [Tychonoff's theorem](../../../Topology/compactness/tychonoff-theorem.md)
- [A closed subset of a compact space is compact](../../../Topology/compactness/closed-subset-compact.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [A smooth compactly supported cutoff](../../../Analysis/calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)

## Expansion

- Intersections and shared subarcs of analytic edges, and realization of labels in disjoint coordinate neighborhoods.
- Identify the inverse limit with the Gelfand spectrum of the holonomy $C^*$-algebra.

## Sources

- A. Ashtekar and J. Lewandowski, [*Background independent quantum gravity: a status report*](https://arxiv.org/pdf/gr-qc/0404018v2), arXiv:gr-qc/0404018v2 (2004), §IV.C.1, (4.35)–(4.37), for path conventions (not read; unverified); §IV.C.2, (4.42)–(4.44) and the paragraphs surrounding (4.43), for generalized connections and the setting for compactness and smooth holonomies (not read; unverified).
- J. C. Baez, [*Spin Network States in Gauge Theory*](https://arxiv.org/pdf/gr-qc/9411007v1), arXiv:gr-qc/9411007v1 (1994), §2, the restriction map before Lemma 4 (not read; unverified).
- The main result is derived here.
