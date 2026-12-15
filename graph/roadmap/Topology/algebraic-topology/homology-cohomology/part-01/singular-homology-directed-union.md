# The direct limit of singular homology over a directed family of subspaces containing all compact sets

Let $X$ be a [topological space](../../../topological-spaces/topological-space.md) and $\{X_\alpha\}_{\alpha \in I}$ a set of [subspaces](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md) of $X$ whose union is $X$, forming a [directed set](direct-limit-abelian-groups.md) under inclusion: for every $\alpha, \beta \in I$ there is $\gamma \in I$ with $X_\alpha \subseteq X_\gamma$ and $X_\beta \subseteq X_\gamma$. Suppose every [compact](../../../topological-spaces/compact-space.md) subset of $X$ is contained in some $X_\alpha$. Fix an integer $i$ and an [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) $G$. The inclusions induce a directed system of [singular homology groups](../singular-homology-functor.md) $H_i(X_\alpha; G)$, and the inclusions $X_\alpha \subseteq X$ induce a homomorphism $\varinjlim_\alpha H_i(X_\alpha; G) \to H_i(X; G)$ from its direct limit, which is an isomorphism of abelian groups.

This includes $X = \varnothing$ (all groups zero), a singleton $I = \{\alpha\}$ (both sides are $H_i(X_\alpha; G)$), $i < 0$ (all groups zero) and $G = 0$ (all groups zero). The case $I = \varnothing$ is excluded by the hypotheses: the compact set $\varnothing \subseteq X$ would lie in no member.

## Proof sketch

For surjectivity, represent a cycle in $X$ by a finite sum of singular simplices; the union of their images is compact, hence lies in some $X_\alpha$. For injectivity, if a cycle in some $X_\alpha$ is a boundary in $X$, the same compactness puts the bounding chain in some $X_\beta$ with $X_\alpha \subseteq X_\beta$, so the cycle is zero in the direct limit.

## Expansion

- Prove that a singular chain in a topological space has compact support: the union of the images of its finitely many singular simplices is compact (Hatcher, Section 3.3, p. 244).

## Depends on

- [Singular homology functor](../singular-homology-functor.md)
- [Topological space](../../../topological-spaces/topological-space.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Compact space](../../../topological-spaces/compact-space.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Directed sets, directed systems and direct limits of abelian groups](direct-limit-abelian-groups.md)

## Proof depends on

- [Singular chain complex functor](../singular-chain-complex-functor.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 3.3, Proposition 3.33, p. 244.
