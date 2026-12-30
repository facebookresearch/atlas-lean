# Maximal compact subgroups of a restricted product

Let $I$ be a set. For each $i\in I$ let $G_i$ be a topological group and $U_i$ an open subgroup of $G_i$.
Assume that $U_i$ is compact for all but finitely many $i$. Give the restricted product

$$G=\prod_{i\in I}'(G_i,U_i)=\{(g_i)\in\prod_{i\in I}G_i : g_i\in U_i\text{ for all but finitely many }i\}$$

coordinatewise operations. For each finite $S\subseteq I$ let $G_S$ consist of the tuples in $G$ with
$g_i\in U_i$ for every $i\notin S$, with the subspace topology from $\prod_{i\in I}G_i$. A subset of $G$
is open if and only if its intersection with each $G_S$ is open in $G_S$.

A subgroup $K\le G$ is maximal among compact subgroups if and only if

$$K=\prod_{i\in I}K_i$$

for maximal compact subgroups $K_i\le G_i$ with $K_i=U_i$ for all but finitely many $i$.
For $I=\varnothing$ the product is the trivial group.

## Expansion

The remaining inputs are containment of each compact subset of $G$ in a single $G_S$
and compactness in $G$ of products of compact subgroups contained in $U_i$ outside a finite set.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Piece of a restricted product supported in a finite set](../../../../Topology/general-topology/restricted-products-of-topological-spaces/xs.md)
- [Direct limit of the finite-support pieces](../../../../Topology/general-topology/restricted-products-of-topological-spaces/direct-limit-xs.md)

## Proof depends on

- [The restricted product is the direct limit of its finite-support pieces](../../../../Topology/general-topology/restricted-products-of-topological-spaces/homeomorph-direct-limit.md)
- [Every element of the restricted product lies in a piece](../../../../Topology/general-topology/restricted-products-of-topological-spaces/mem-xs-of-restricted.md)
- [The pieces grow with the finite set](../../../../Topology/general-topology/restricted-products-of-topological-spaces/xs-mono.md)
- [The union of two finite sets is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md)
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [A map into a product space is continuous iff each coordinate function is continuous](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md)
- [The image of a group homomorphism is a subgroup](../../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the definitions only:
  `RestrictedProduct` and its group operations (`Mathlib/Topology/Algebra/RestrictedProduct/Basic.lean`, lines 78 and 279–282)
  and `RestrictedProduct.topologicalSpace` (`Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`, lines 147–150).
  The characterization of maximal compact subgroups is derived here.
