# The inverse of a bijective cellular automaton over a group is a cellular automaton

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, $X \subseteq A^G$ and $Y \subseteq B^G$
subshifts, and $\tau \colon X \to Y$ a bijective [cellular automaton](cellular-automata-on-groups.md). Then the
inverse map $\tau^{-1} \colon Y \to X$ is a cellular automaton. In particular $\tau$ is a homeomorphism that
commutes with the shift. This is the group form of
[bijective cellular automata are reversible](../bijective-cellular-automata-are-reversible.md) on $\mathbb{Z}^d$.

**Proof sketch.** By the Curtis–Hedlund–Lyndon theorem over groups, $\tau$ is equivariant and continuous. Its
inverse is equivariant, since $\tau(g\tau^{-1}(y)) = g\tau(\tau^{-1}(y)) = gy$. The space $X$ is compact, being
closed in the compact space $A^G$, and $Y \subseteq B^G$ is Hausdorff. For a closed set $K \subseteq X$, $K$ is
compact, so $\tau(K)$ is compact and therefore closed in $Y$; thus $\tau^{-1}$ is continuous, and the
Curtis–Hedlund–Lyndon theorem makes it a cellular automaton.

## Depends on

- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)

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

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.3, the proposition after Remark 3.10 (Proposition 3.11) and its proof.
