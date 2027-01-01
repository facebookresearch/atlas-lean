# When every indecomposable module has finite length

Let $R$ be a commutative ring with identity, and take unital $R$-modules. A module is indecomposable if it is nonzero and is not a direct sum of two nonzero submodules. For a maximal ideal $P$ write $R_P=(R\setminus P)^{-1}R$.

The following conditions are equivalent:

1. Every indecomposable $R$-module has finite composition length.
2. For each maximal ideal $P$, the ideals of $R_P$ satisfy the descending chain condition and are totally ordered by inclusion.

The local condition says that $R_P$ is an Artinian **chain ring**. Couchot calls a ring whose ideals are totally ordered a *valuation ring*; in this convention it may have zero divisors. The first condition quantifies over all indecomposables, not just finitely generated ones, and does not specify a common length bound.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Indecomposable modules](../../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-indecomposable.md)
- [Length of a module](../../graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), for localization at $R\setminus P$ and extension of $P$ to $R_P$.
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Artinian ring](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)

## Proof depends on

- [Support of a module](../../../modules/module-support.md), for the maximal ideals in the support of a module.
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md), for passage from an indecomposable module to its localization.
- [A module has finite length iff it is both Artinian and Noetherian](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/finite-length-iff-artinian-noetherian.md), for the chain conditions implied by finite length.
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Injective hull of a module](../../graduate-commutative-algebra/local-cohomology-and-duality/injective-hull.md), applied to the simple module $R/P$.
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)

In Theorem 3.4 Couchot uses Proposition 3.2 to pass from the local chain-ring condition to a single localization for each indecomposable. The proof then invokes Griffith’s Theorem 4.3. In the other direction, Couchot passes through finite generation, uses the injective hull of $R/P$ and Vámos’s results to obtain Artinianness of $R_P$, and uses Lemma 3.3 or Griffith’s Theorem 2.3 to obtain the ordering of its ideals.
- [Indecomposable modules over a clean ring localize at one maximal ideal](indecomposable-modules-over-a-clean-ring-localize-at-one-maximal-ideal.md)
- [Restriction from a maximal localization preserves indecomposability](restriction-from-a-maximal-localization-preserves-indecomposability.md)
- [A local ring with incomparable ideals has a non-finitely generated indecomposable module](non-chain-local-ring-indecomposable-witness.md)
- [Finite generation of indecomposable modules forces Noetherian residue-field injective hulls](noetherian-residue-field-injective-hulls.md)

## Expansion

For (2) implies (1), the clean-ring localization result reduces each indecomposable module to one maximal localization. The remaining steps are to derive cleanness from the local Artinian chain-ring hypothesis and apply Griffith’s Theorem 4.3 to obtain finite length. For (1) implies (2), finite generation of indecomposables gives Noetherian residue-field injective hulls, and restriction of scalars lets the non-finitely generated witness rule out incomparable ideals in $R_P$. The remaining step is to deduce that $R_P$ is Artinian from the Noetherian injective hull using Vámos’s Proposition 3 and Theorem 3, as in Couchot, Theorem 3.4, p. 6.

## Related results

- [Artinian rings and modules](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/README.md)

## Sources

- François Couchot, [*Indecomposable Modules and Gelfand Rings*](https://doi.org/10.1080/00927870601041615), *Communications in Algebra* **35** (2007), 231–241. Locators in the author’s [arXiv:math/0510068v2](https://arxiv.org/pdf/math/0510068v2): conventions on rings and modules, p. 1; §2 for uniserial rings, p. 3; §3, Proposition 3.2, pp. 4–5, Lemma 3.3, pp. 5–6, and Theorem 3.4, clauses (1) and (8), p. 6. P. Griffith, *On the decomposition of modules and generalized left uniserial rings*, Theorems 2.3 and 4.3, and P. Vámos, *The dual of the notion of “finitely generated”*, Proposition 3 and Theorem 3, as invoked in Couchot’s proof on p. 6.
