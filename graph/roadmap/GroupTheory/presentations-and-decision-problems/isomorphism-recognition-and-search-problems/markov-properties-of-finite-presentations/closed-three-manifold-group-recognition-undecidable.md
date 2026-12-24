# The closed 3-manifold group recognition problem is undecidable

Fix an effective encoding of finite group presentations, allowing empty sets of generators and relators. For a presentation $P$, write $G_P$ for the group it presents. Call $P$ a positive instance if there are a nonempty compact connected topological $3$-manifold $M$ without boundary and a point $m\in M$ such that $G_P$ is isomorphic to the fundamental group $\pi_1(M,m)$. The manifold is not required to be orientable.

No Turing machine halts on every finite presentation $P$ and returns yes on the positive instances and no on all other finite presentations.

## Depends on

- [Group](../../../group-basics/group.md)
- [Closed topological 3-manifold](../../../../Topology/manifolds-geometric-topology/linearity-of-3-manifold-groups/closed3-manifold.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Triviality is decidable on the closed 3-manifold group promise](triviality-of-closed-three-manifold-groups-decidable.md)
- [Triviality of finitely presented groups is undecidable](triviality-of-finite-presentations-undecidable.md)

## Remarks

The source's claims beyond the statement above. A partial algorithm halts on each positive instance and returns a triangulation of a closed $3$-manifold whose fundamental group is isomorphic to the presented group. It runs indefinitely on the other finite presentations.

## Sources

- Matthias Aschenbrenner, Stefan Friedl and Henry Wilton, "Decision problems for 3-manifolds and their fundamental groups", arXiv:1405.6274v2, <https://arxiv.org/abs/1405.6274v2>, §3.1, Lemma 3.4 for undecidability and Lemma 3.3 with its accompanying argument for the partial algorithm.
