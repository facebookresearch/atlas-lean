# Topological rings, fields and algebras

Rings, fields and algebras with compatible topologies: ideals, localization and completion of topological rings, adic and linear topologies, nonarchimedean and valued rings and fields, topological algebras and star algebras, and topological monoids with zero; topological modules and vector spaces have their own field.

Linear and adic topologies. The topology of a topological ring need not come from ideals. In a [linear topology](linear-topologies-on-rings-and-modules/README.md) on a commutative topological ring the open ideals form a neighbourhood basis at zero ([`isLinearTopology_iff_hasBasis_open_ideal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/LinearTopology.lean#L285 "isLinearTopology_iff_hasBasis_open_ideal")); in an adic topology [the powers of a single ideal](ideal-powers-as-a-neighbourhood-basis-at-zero/README.md) do. The ideals $p^n\mathbb Z$ are such a basis for the $p$-adic topology on $\mathbb Z$, while the usual topology on $\mathbb R$ is not built from ideals.

Subrings and quotient rings. A subring of a topological ring inherits the subspace topology. For an ideal $I$ of a commutative topological ring $R$, give $R/I$ the quotient topology: a set of cosets is open when its preimage in $R$ is open. The quotient map is open ([`QuotientRing.isOpenQuotientMap_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Ring/Ideal.lean#L80 "QuotientRing.isOpenQuotientMap_mk")), because saturating an open set by $I$ amounts to taking a union of its translates. In particular, the product of two copies of the quotient map is again a quotient map ([`QuotientRing.isQuotientMap_coe_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Ring/Ideal.lean#L83 "QuotientRing.isQuotientMap_coe_coe")), which is what lets joint continuity of multiplication descend to $R/I$. The ideal need not be closed for this. Closedness of $I$ is exactly the condition for the quotient to be Hausdorff, and openness is exactly the condition for it to be discrete; these are different tests, since $\{0\}$ is closed but not open in $\mathbb R$. A quotient of a Hausdorff ring need not be Hausdorff: give $\mathbb Z$ the $p$-adic topology and take $q\mathbb Z$ for a prime $q \ne p$. Multiples of $q$ meet every congruence class modulo $p^n$, so $q\mathbb Z$ is dense and the finite quotient $\mathbb Z/q\mathbb Z$ has the indiscrete topology.

Completion. For an arbitrary topological ring, start with the uniformity of its additive group: $x$ and $y$ are close when $x-y$ is close to zero. The [Hausdorff completion](ring-structure-on-the-uniform-completion/README.md) carries a ring structure, and every continuous ring homomorphism to a complete Hausdorff topological ring extends to it ([`UniformSpace.Completion.extensionHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/UniformRing.lean#L126 "UniformSpace.Completion.extensionHom")). No ideal basis is needed. For the $I$-adic topology on a commutative ring $R$ the completion is the inverse limit of the discrete quotients $R/I^n$ with the inverse-limit topology. Distinguish that topology, given by the kernels of the projections to the $R/I^n$, from the one defined by the powers of the extended ideal on the limit ring; the two agree if $I$ is finitely generated, since then [the kernel of each projection is a power of the extended ideal](../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/functoriality-of-adic-completions/kernel-of-reduction-for-a-finitely-generated-ideal.md). The [field $\mathbb Q_p$](../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md) is the completion of $\mathbb Q$ for its $p$-adic absolute value, and its [subring $\mathbb Z_p$](../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md) is the completion of $\mathbb Z$ for the $p$-adic topology: they are completions of different rings.

- [Ideal powers as a neighbourhood basis at zero](ideal-powers-as-a-neighbourhood-basis-at-zero/README.md)
- [Topologies defined by ideal filters](topologies-defined-by-ideal-filters/README.md)
- [Coefficientwise convergence of multivariable power series](coefficientwise-convergence-of-multivariable-pow/README.md)
- [Continuous algebra homomorphisms](continuous-algebra-homomorphisms/README.md)
- [Topological division rings](topological-division-rings/README.md)
- [Open embedding of the unit group](open-embedding-of-the-unit-group/README.md)
- [Linear topologies on rings and modules](linear-topologies-on-rings-and-modules/README.md)
- [The coinduced ring topology on a localization](the-coinduced-ring-topology-on-a-localization/README.md)
- [Nonzero multiplicative functionals in the weak dual](nonzero-multiplicative-functionals-in-the-weak-d/README.md)
- [Continuity of polynomial evaluation](continuity-of-polynomial-evaluation/README.md)
- [The order topology makes a linearly ordered field a topological ring](the-order-topology-makes-a-linearly-ordered-fiel/README.md)
- [Topological rings](topological-rings/README.md)
- [Finiteness of compact Hausdorff commutative Artinian rings](finiteness-of-compact-hausdorff-commutative-arti/README.md)
- [Closure of a left ideal in a topological ring](closure-of-a-left-ideal-in-a-topological-ring/README.md)
- [The real numbers form a topological ring](the-real-numbers-form-a-topological-ring/README.md)
- [Topologically nilpotent elements](topologically-nilpotent-elements/README.md)
- [Products of two families tending to zero](products-of-two-families-tending-to-zero.md)
- [Ring structure on the uniform completion](ring-structure-on-the-uniform-completion/README.md)
- [The extended valuation agrees on the original field](the-extended-valuation-agrees-on-the-original-fi/README.md)
- [Valuation topologies on rings](valuation-topologies-on-rings/README.md)
- [Properness of a rank-one valued field via its unit ball](properness-of-a-rank-one-valued-field-via-its-un/README.md)
- [Real size from a valuation of rank at most one](real-size-from-a-valuation-of-rank-at-most-one/README.md)
- [Topological commutative rings](topological-commutative-rings/README.md)
- [Classification of closed complex subfields](classification-of-closed-complex-subfields/README.md)
