# Triviality is decidable on the closed 3-manifold group promise

Fix an effective encoding of finite group presentations. For a finite presentation $P$, let $G_P$ denote the group it presents. The promised inputs are exactly those $P$ for which $G_P$ is isomorphic to the fundamental group of some nonempty compact connected topological $3$-manifold without boundary. No orientability condition is imposed.

There is a single Turing machine that halts on each promised input, returning yes if $G_P$ has exactly one element and no otherwise. No termination or correctness condition is imposed on presentations outside the promise. The presentation with no generators and no relators is a promised yes-instance: its group is isomorphic to the fundamental group of the unit sphere $S^3$ in $\mathbb{R}^4$.

## Depends on

- [Group](../../../group-basics/group.md)
- [Closed topological 3-manifold](../../../../Topology/manifolds-geometric-topology/linearity-of-3-manifold-groups/closed3-manifold.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Uniform word problem for closed 3-manifold groups](uniform-word-problem-for-closed-three-manifold-groups.md)

## Sources

- Matthias Aschenbrenner, Stefan Friedl and Henry Wilton, "Decision problems for 3-manifolds and their fundamental groups", arXiv:1405.6274v2, <https://arxiv.org/abs/1405.6274v2>, §2.1, spherical-manifold fundamental group formula for the trivial acting subgroup, and §4.1, Corollary 4.9, triviality assertion restricted to closed manifolds.
