# Recognizing a clean ring by its maximal spectrum

Let $R$ be a commutative ring with identity. Give $\operatorname{Max}(R)$, the set of maximal ideals, the subspace topology from the Zariski topology on the prime spectrum. The following conditions are equivalent:

1. $R$ is clean.
2. $R$ is a Gelfand ring and $\operatorname{Max}(R)$ is totally disconnected.

Total disconnectedness means that no connected subset has more than one point.

## Depends on

- [Maximal ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Prime ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Clean commutative ring](clean-decomposition.md)
- [Gelfand ring](gelfand.md)
- [Every maximal ideal of a commutative ring is prime](../ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md)
- [Reading route: core graduate commutative algebra](../../ideals-and-constructions/core-commutative-algebra-reading-route.md), §1, for the Zariski topology on the prime spectrum.
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Total disconnectedness of a set](../../../Topology/general-topology/connectedness/totally-disconnected-sets/connected-pieces-contain-at-most-one-point.md), here the whole maximal spectrum.
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../ideals-and-ideal-operations/maximal-ideal-field.md)

## Proof depends on

- Couchot uses the cleanness of every commutative local ring in the proof of Theorem 1.1, (2) ⇒ (3) (arXiv v2, p. 2).
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](../ideals-and-ideal-operations/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Every proper ideal of a commutative ring lies in a maximal ideal](../ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md)
- [Ideals maximal among those disjoint from a multiplicative subset are prime](../ideals-and-ideal-operations/prime-ideals-and-radicals/ideals-maximal-disjoint-from-multiplicative-set.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [A closed subset of a compact space is compact](../../../Topology/compactness/closed-subset-compact.md)
- [Finite detection of containment in an open set](../../../Topology/not-yet-classified/compact-intersections/exists-finset-bi-inter-subset-of-is-comp.md)
- [An idempotent basis of opens characterizes clean rings](clopen-basis.md)
- [Idempotents and clopen subsets of the prime spectrum](../../ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotents-and-clopen-subsets.md)
- [The complement of an idempotent](../../ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/complement-of-idempotent.md)

## Expansion

- The Zariski topology on the maximal spectrum and its principal opens.
- Quasi-compactness of the maximal spectrum.
- Separation by idempotents on the maximal spectrum.
- Cleanness of commutative local rings.
- The local-to-global passage for equations in Couchot’s Theorem 1.1.

## Related results

- [Idempotents and clopen subsets of the prime spectrum](https://github.com/facebookresearch/atlas-lean/blob/7e270bd7a3851ef00b5001d61a42df8540f42901/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-clopen-subsets.md)
- [The complement of an idempotent](https://github.com/facebookresearch/atlas-lean/blob/7e270bd7a3851ef00b5001d61a42df8540f42901/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/complement-of-idempotent.md)
- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](../ideals-and-ideal-operations/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md)

## Sources

- François Couchot, [*Indecomposable modules and Gelfand rings*](https://arxiv.org/pdf/math/0510068v2), *Communications in Algebra* **35** (2007), no. 1, 231–241, DOI `10.1080/00927870601041615`. Locators in arXiv:math/0510068v2: §1, Theorem 1.1, conditions (1) and (3), pp. 2–3; the topology is fixed on p. 1.
