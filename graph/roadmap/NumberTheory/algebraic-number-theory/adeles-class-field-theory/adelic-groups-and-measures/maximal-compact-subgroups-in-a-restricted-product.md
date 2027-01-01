# Maximal compact subgroups in a restricted product

Let $I$ be a set and $G_i$ a topological group for each $i\in I$. Let $U_i\le G_i$ be open
subgroups, compact for all but finitely many $i$. Form the group

$$
G=\prod_{i\in I}'(G_i,U_i)
 =\left\{g\in\prod_{i\in I}G_i:\{i\in I:g_i\notin U_i\}\text{ is finite}\right\}
$$

with coordinatewise operations. For each finite $S\subseteq I$, give the stage
$G_S=\{g\in G:g_i\in U_i\text{ for every }i\notin S\}$ the subspace topology from the full
product. Use the direct limit topology on $G$: $V\subseteq G$ is open exactly when
$V\cap G_S$ is open in $G_S$ for every finite $S$.

A maximal compact subgroup means a compact subgroup contained in no strictly larger compact
subgroup. A subgroup $K\le G$ is maximal compact if and only if there are maximal compact
subgroups $K_i\le G_i$ such that

$$
K=\prod_{i\in I}K_i
\qquad\text{and}\qquad
\{i\in I:K_i\ne U_i\}\text{ is finite}.
$$

The product on the right consists of all tuples with coordinates in the $K_i$. For
$I=\varnothing$ the trivial group is its own unique maximal compact subgroup.

## Expansion

Distinguish maximality of each coordinate image from agreement with $U_i$ outside a finite
set. The latter assertion uses compactness of all but finitely many of the open subgroups.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Piece of a restricted product supported in a finite set](../../../../Topology/general-topology/restricted-products-of-topological-spaces/xs.md)
- [Direct limit of the finite-support pieces](../../../../Topology/general-topology/restricted-products-of-topological-spaces/direct-limit-xs.md)

## Proof depends on

- [Compact containment in a restricted product stage](compact-containment-in-a-restricted-product-stage.md)
- [The union of two finite sets is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md)
- [The image of a group homomorphism is a subgroup](../../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)

## Sources

The characterization of maximal compact subgroups is derived here.

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the definitions only:
  `RestrictedProduct` and its group operations (`Mathlib/Topology/Algebra/RestrictedProduct/Basic.lean`, lines 78 and 279–282)
  and `RestrictedProduct.topologicalSpace` (`Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`, lines 147–150).
