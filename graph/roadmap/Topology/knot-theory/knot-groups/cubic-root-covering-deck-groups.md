# Regularity and deck groups of the cubic-root covering tower

Let $U=\{(p,q)\in\mathbb C^2:4p^3+27q^2\ne0\}$. Let $A$ be the space of ordered triples $x=(x_1,x_2,x_3)$ of pairwise distinct complex numbers with sum zero, and let $B$ be the space of pairs $((p,q),r)$ with $(p,q)\in U$ and $r^3+pr+q=0$. Give these spaces their [subspace topologies](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md). Define $c(x)=(x_1x_2+x_1x_3+x_2x_3,-x_1x_2x_3)$, $\pi(x)=(c(x),x_1)$ and $\rho((p,q),r)=(p,q)$. The regularity and deck groups of the covering tower $A\xrightarrow{\pi}B\xrightarrow{\rho}U$ are given by the following table, where $C_2$ is the [cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) of order two and $S_3$ is the [symmetric group](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) on three elements.

| Covering map | Regular | Deck group up to isomorphism |
| --- | --- | --- |
| $\pi:A\to B$ | Yes | $C_2$ |
| $\rho:B\to U$ | No | $\{1\}$ |
| $\rho\circ\pi:A\to U$ | Yes | $S_3$ |

## Depends on

- [Symmetric group](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Subspace topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Finite covering tower for centred cubic roots](centred-cubic-covering-tower.md)
- [Path connectedness of the centred cubic-root spaces](centred-cubic-root-spaces-path-connected.md)

## Sources

Frédéric Paulin, Topologie algébrique élémentaire, ENS course notes, 2009–10, [course notes](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf): E.33(4), p. 59; worked solution, pp. 64–66.
