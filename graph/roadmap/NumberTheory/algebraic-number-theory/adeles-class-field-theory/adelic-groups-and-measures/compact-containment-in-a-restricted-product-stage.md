# Compact containment in a restricted product stage

Let $I$ be a set. For each $i\in I$, let $G_i$ be a topological group and $U_i\le G_i$ an
open subgroup. Their restricted product $G$ consists of the tuples $g=(g_i)\in\prod_{i\in I}G_i$
with $g_i\in U_i$ for all but finitely many $i$. The group operations are coordinatewise.
For a finite set $S\subseteq I$, the stage

$$
G_S=\left\{g\in\prod_{i\in I}G_i:g_i\in U_i\text{ for every }i\notin S\right\}
$$

has the subspace topology from the product. Give $G$ the direct limit topology: a subset
$V\subseteq G$ is open if and only if $V\cap G_S$ is open in $G_S$ for every finite $S$.

Every compact subset $C\subseteq G$ lies in some $G_S$. Thus one finite set of exceptions
works for all elements of $C$ at once.

If $K_i\le G_i$ are compact subgroups
and $K_i\subseteq U_i$ for every $i\notin S$ for some finite $S$, then $\prod_{i\in I}K_i$
is a compact subgroup of $G$ contained in $G_S$. The $U_i$ need not be compact.

For $C=\varnothing$ one can take $S=\varnothing$. If $I=\varnothing$, the only stage and
the product subgroup both consist of the empty tuple.

## Expansion

Separate the openness of the stages in $G$ from compactness of the product subgroup in a
fixed stage. The latter uses the topology on that stage, not a subspace topology on all of $G$.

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

- [The restricted product is the direct limit of its finite-support pieces](../../../../Topology/general-topology/restricted-products-of-topological-spaces/homeomorph-direct-limit.md)
- [Every element of the restricted product lies in a piece](../../../../Topology/general-topology/restricted-products-of-topological-spaces/mem-xs-of-restricted.md)
- [Tuples in a piece are eventually in the $U_i$](../../../../Topology/general-topology/restricted-products-of-topological-spaces/xs-mem-restricted.md)
- [The pieces grow with the finite set](../../../../Topology/general-topology/restricted-products-of-topological-spaces/xs-mono.md)
- [The union of two finite sets is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md)
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [A map into a product space is continuous iff each coordinate function is continuous](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md)

## Sources

The two compactness statements are derived here.

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the definitions only:
  `RestrictedProduct` and its group operations (`Mathlib/Topology/Algebra/RestrictedProduct/Basic.lean`, lines 78 and 279–282)
  and `RestrictedProduct.topologicalSpace` (`Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`, lines 147–150).
