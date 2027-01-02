# Topological groups

Groups carrying a compatible topology: metrizability, profinite groups and profinite completions, and functions on locally compact groups.

Neighbourhoods of the identity. Translations are homeomorphisms, so the neighbourhoods of the identity determine the topology of a topological group ([`IsTopologicalGroup.ext`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Neighborhood.lean#L203 "IsTopologicalGroup.ext")). They also give a practical test: a homomorphism between topological groups is continuous if it is continuous at the identity ([`continuous_of_continuousAt_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Neighborhood.lean#L118 "continuous_of_continuousAt_one")). A countable neighbourhood basis at the identity gives first countability everywhere; for a Hausdorff group the [Birkhoff–Kakutani theorem](birkhoff-kakutani-metrization.md) then gives a compatible metric. Metrizability alone does not say which Cauchy filters converge; for that, see [completion of topological groups](completion-of-topological-groups/README.md).

Coset spaces. Let $H$ be a subgroup of a topological group $G$, and give the coset space $G/H$ the quotient topology. The projection $G \to G/H$ is open, whether or not $H$ is normal ([`QuotientGroup.isOpenQuotientMap_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Quotient.lean#L53 "QuotientGroup.isOpenQuotientMap_mk")). If $H$ is normal, $G/H$ inherits the group operations and is a topological group ([`QuotientGroup.instIsTopologicalGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Quotient.lean#L149 "QuotientGroup.instIsTopologicalGroup")). The coset space is Hausdorff exactly when $H$ is closed ([`QuotientGroup.t1Space_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Quotient.lean#L79 "QuotientGroup.t1Space_iff"), [`QuotientGroup.instT2Space`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ProperAction/Basic.lean#L205 "QuotientGroup.instT2Space")) and discrete exactly when $H$ is open ([`QuotientGroup.discreteTopology_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Quotient.lean#L86 "QuotientGroup.discreteTopology_iff")).

A [Lie group](../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/README.md) gives a topological group by forgetting its smooth structure. Local compactness covers both finite-dimensional real Lie groups and [profinite groups](profinite-groups-and-their-finite-quotients/README.md), without requiring either structure. The [circle group](circle-group/README.md) is compact and connected, so it is not profinite: profinite groups are totally disconnected.

- [Topology on the units of a monoid](topology-on-the-units-of-a-monoid/README.md)
- [Completion of topological groups](completion-of-topological-groups/README.md)
- [Continuous general linear groups and kernel commutators](continuous-general-linear-groups-and-kernel-comm/README.md)
- [Continuous homomorphisms from compact groups to the reals](continuous-homomorphisms-from-compact-groups-to/README.md)
- [Continuous monoid and group actions](continuous-monoid-and-group-actions/README.md)
- [Open subgroups of topological groups](open-subgroups-of-topological-groups/README.md)
- [Discrete subgroups of topological groups](discrete-subgroups-of-topological-groups/README.md)
- [Profinite completion of topological groups](profinite-completion-of-topological-groups/README.md)
- [Proper and properly discontinuous group actions](proper-and-properly-discontinuous-group-actions/README.md)
- [Spaces of closed subgroups](spaces-of-closed-subgroups/README.md)
- [Subgroups and their topological closures](subgroups-and-their-topological-closures/README.md)
- [Birkhoff–Kakutani metrization theorem](birkhoff-kakutani-metrization.md)
- [Locally constant compactly supported functions have uniform stabilizers](exists-is-open-one-mem-forall-mul-eq-of.md)
- [Topological group](topological-group.md)
- [Circle group](circle-group/README.md)
- [Nonarchimedean topological groups](nonarchimedean-topological-groups/README.md)
- [Uniform structures on topological groups](uniform-structures-on-topological-groups/README.md)
- [Continuous monoid homomorphisms](continuous-monoid-homomorphisms/README.md)
- [Profinite groups and their finite quotients](profinite-groups-and-their-finite-quotients/README.md)
- [Topological abelianization](topological-abelianization/README.md)
- [Open mapping theorem for topological groups](open-mapping-theorem-for-topological-groups/README.md)
- [Pontryagin dual groups](pontryagin-dual-groups/README.md)
- [Topological monoids](topological-monoids/README.md)
- [Limit of a finite sum](limit-of-a-finite-sum.md)
- [Limit of a constant multiple](limit-of-a-constant-multiple.md)
