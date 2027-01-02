# Completion of topological groups

The left uniformity of a topological group calls $x$ and $y$ close when $x^{-1}y$ is near the identity ([`IsTopologicalGroup.leftUniformSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/IsUniformGroup/Defs.lean#L670 "IsTopologicalGroup.leftUniformSpace")), the right uniformity when $yx^{-1}$ is ([`IsTopologicalGroup.rightUniformSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/IsUniformGroup/Defs.lean#L627 "IsTopologicalGroup.rightUniformSpace")). The two need not agree, though both induce the topology of the group. For the two-sided uniformity, closeness requires both $x^{-1}y$ and $yx^{-1}$ to be near the identity; [Raikov completeness](is-raikov-complete.md) uses this notion of Cauchy filter. For an abelian group all three agree, and the canonical map into the completion is a group homomorphism ([`UniformSpace.Completion.toCompl`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/GroupCompletion.lean#L167 "UniformSpace.Completion.toCompl")).

- [Kourovka Problem 16.42 (Zelenyuk's question)](complete-coarser-topologies-implies-comp.md)
- [Abelian groups complete in every coarser group topology are compact](complete-coarser-topologies-implies-comp-2.md)
- [Raikov completeness of a group topology](is-raikov-complete.md)
- [Kourovka Problem 10.7 (Arnautov's question on countable groups)](countable-group-topology-strengthening.md)
- [Complete strengthenings of first-countable group topologies on countable groups](countable-group-topology-strengthening-h.md)
