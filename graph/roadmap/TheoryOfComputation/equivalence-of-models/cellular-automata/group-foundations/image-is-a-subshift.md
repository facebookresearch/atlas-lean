# The image of a cellular automaton is a subshift

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, $X \subseteq A^G$ and $Y \subseteq B^G$
[subshifts](subshifts-on-groups.md), and $\tau \colon X \to Y$ a [cellular automaton](cellular-automata-on-groups.md).
Then the image $\tau(X)$ is a subshift of $B^G$ contained in $Y$. Applied to the restriction of $\tau$ to a
subshift $X' \subseteq X$, it shows that $\tau(X')$ is a subshift too.

**Proof sketch.** By the Curtis–Hedlund–Lyndon theorem over groups, $\tau$ is equivariant and continuous.
Equivariance gives $g\tau(x) = \tau(gx) \in \tau(X)$, so $\tau(X)$ is invariant. As a closed subset of the compact
space $A^G$, $X$ is compact; so $\tau(X)$ is compact, hence closed in the Hausdorff space $B^G$.

## Depends on

- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)
- [Subshifts over monoids and groups](subshifts-on-groups.md)

## Proof depends on

- [Curtis–Hedlund–Lyndon theorem over countable groups](curtis-hedlund-lyndon-on-groups.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Tychonoff's theorem](../../../../Topology/compactness/compact-sets-and-compact-spaces/tychonoff-theorem.md)
- [Finite topological spaces are compact](../../../../Topology/compactness/compact-sets-and-compact-spaces/finite-topological-space-compact.md)
- [Products of Hausdorff spaces are Hausdorff](../../../../Topology/general-topology/hausdorff-separation/products-hausdorff.md)
- [A closed subset of a compact space is compact](../../../../Topology/compactness/compact-sets-and-compact-spaces/closed-subset-compact.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-sets-and-compact-spaces/compact-image.md)
- [A compact subset of a Hausdorff space is closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.4 (the definition of Garden of Eden patterns, which treats $\tau(X)$ as a subshift) and the proof of Proposition 3.13 (compactness of $\tau(X)$).
