# The restriction of a quotient map $q\colon X \to Y$ of topological spaces to an open (or closed) saturated subset $U$ is a quotient map $U \to q(U)$

Let $q\colon X \to Y$ be a quotient map of topological spaces. Let $A \subseteq X$ be saturated with respect to $q$, meaning $A = q^{-1}(q(A))$, and assume that $A$ is open in $X$ or closed in $X$. Give $A$ and $q(A)$ the subspace topologies. Then the restriction $q|_A\colon A \to q(A)$ is a quotient map.

## Proof sketch

The restriction $q|_A$ is surjective onto $q(A)$, and it is continuous because a restriction of a continuous map to a subspace is continuous. Since $A$ is saturated, $(q|_A)^{-1}(V) = q^{-1}(V)$ for every $V \subseteq q(A)$. Suppose this set is open in $A$. If $A$ is open, then $q^{-1}(V)$ is open in $X$, because open subsets of an open subspace are open in the whole space. So $V$ is open in $Y$, hence open in $q(A)$. If $A$ is closed, pass to complements. The set $q^{-1}(q(A) - V) = A - q^{-1}(V)$ is closed in $A$, hence closed in $X$, because closed subsets of a closed subspace are closed in the whole space. So $q(A) - V$ is closed in $Y$, and therefore $V$ is open in $q(A)$.

## Expansion

A good expansion of this node links each result it uses: For a quotient map $q\colon X \to Y$ of topological spaces, a subset $C \subseteq Y$ is closed iff $q^{-1}(C)$ is closed in $X$.

## Depends on

- [Closed set](../open-and-closed-sets/closed-set.md)
- [Coinduced topology and the quotient topology](../lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Subspace topology](../lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [A set closed in a closed subspace is closed in the whole space](../closed-in-closed-subspace-closed.md)
- [A set open in an open subspace is open in the whole space](../subspace-quotient-and-dependent-product-topologi/open-in-open-subspace-open.md)

## Sources

- James R. Munkres, Topology, 2nd edition, Prentice Hall, 2000.
