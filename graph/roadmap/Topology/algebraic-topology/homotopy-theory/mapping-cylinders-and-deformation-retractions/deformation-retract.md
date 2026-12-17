# Deformation retraction onto a subspace

Let $X$ be a [topological space](../../../topological-spaces/topological-space.md) and let $A \subseteq X$ be a [subspace](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md). A *deformation retraction* of $X$ onto $A$ is a [homotopy](../homotopy.md) $H \colon X \times [0,1] \to X$ such that $H(x, 0) = x$ for every $x \in X$, $H(x, 1) \in A$ for every $x \in X$, and $H(a, t) = a$ for every $a \in A$ and every $t \in [0,1]$. When $A = X$, the constant homotopy $(x, t) \mapsto x$ is a deformation retraction; when $X$ is empty, the empty map is a deformation retraction onto $A = \emptyset$; when $X$ is nonempty and $A = \emptyset$, no deformation retraction exists.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Homotopy of continuous maps](../homotopy.md)

## Proof depends on

None.

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, p. 2; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch0.pdf>.
