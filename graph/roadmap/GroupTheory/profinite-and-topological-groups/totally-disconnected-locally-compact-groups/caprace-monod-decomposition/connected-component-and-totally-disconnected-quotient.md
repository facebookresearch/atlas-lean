# Identity component and totally disconnected quotient of a locally compact group

For every locally compact Hausdorff topological group $G$, the identity component $G^\circ$ is a closed normal subgroup preserved by every topological group automorphism of $G$, and $G / G^\circ$ is a totally disconnected locally compact Hausdorff group.

**Theorem.** Let $G$ be a locally compact Hausdorff topological group, and let $G^\circ$ denote the connected component of the identity $1 \in G$. Then:

1. $G^\circ$ is a closed normal subgroup of $G$ preserved by every topological group automorphism of $G$ (topologically characteristic);
2. equipped with the quotient topology, $G / G^\circ$ is a totally disconnected locally compact Hausdorff topological group.

**Proof outline (following Hewitt–Ross, Theorem II.7.3).** For any $g \in G^\circ$, the continuous image $g^{-1} G^\circ$ is connected and contains $1$, hence lies in $G^\circ$, so $G^\circ$ is a subgroup; connected components are closed in any topological space. Every topological group automorphism (in particular inner conjugation) sends $1$ to $1$ and preserves connectedness, hence preserves $G^\circ$, making $G^\circ$ characteristic and normal. The quotient map $\pi \colon G \to G / G^\circ$ is an open continuous surjection, and because $G^\circ$ is closed, $G / G^\circ$ is locally compact Hausdorff. Let $C \subseteq G / G^\circ$ be any connected subset containing the identity coset $G^\circ$. Because $\pi$ is open, its restriction $\pi^{-1}(C) \to C$ is a quotient map whose fibers (the cosets $x G^\circ$) are all connected; hence $\pi^{-1}(C)$ is connected in $G$. Since $1 \in \pi^{-1}(C)$, we have $\pi^{-1}(C) \subseteq G^\circ$, which forces $C = \{G^\circ\}$. Translating by group elements shows every connected component of $G / G^\circ$ is a singleton, so $G / G^\circ$ is totally disconnected.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../group-basics/quotient-group.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../group-basics/quotient-group.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Sources

- Edwin Hewitt and Kenneth A. Ross, *Abstract Harmonic Analysis, Vol. I*, 2nd ed., Grundlehren der mathematischen Wissenschaften 115, Springer (1979), Theorem II.7.3, [DOI 10.1007/978-1-4419-8638-2](https://doi.org/10.1007/978-1-4419-8638-2).
- Pierre-Emmanuel Caprace and Nicolas Monod, *Decomposing locally compact groups into simple pieces*, Math. Proc. Cambridge Philos. Soc. 150 (2011), 97–128, [DOI 10.1017/S0305004110000368](https://doi.org/10.1017/S0305004110000368); [arXiv:0811.4101v3](https://arxiv.org/abs/0811.4101v3), Section 1.
