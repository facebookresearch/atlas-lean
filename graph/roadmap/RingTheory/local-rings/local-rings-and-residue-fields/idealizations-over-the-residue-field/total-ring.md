# Every nonzerodivisor in the residue-field idealization is a unit

Let $(A,\mathfrak m)$ be a commutative local ring with identity, $k=A/\mathfrak m$ its residue field, and $E$ a nonzero $k$-vector space. Form the idealization $R=A\ltimes E$ using the action of $A$ on $E$ through $k$. The canonical map $R\to Q(R)$ is an isomorphism, where $Q(R)$ inverts all nonzerodivisors of $R$. In other words, every nonzerodivisor in $R$ is already a unit. The ring $R$ is therefore Prüfer in the sense for rings with zero divisors: every finitely generated ideal containing a nonzerodivisor is invertible.

## Depends on

- [Idealization by a residue-field vector space](construction.md)
- [Total Quotient](../../../../Algebra/not-yet-classified/perfect-torsion-determinants/total-quotient.md)
- [Non-zero-divisor](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-non-zero-divisor.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [Idealization by a residue-field vector space](construction.md)
- [The maximal ideal in the residue-field idealization](maximal-ideal.md)

## Expansion

The nonzerodivisor test uses the unit criterion for pairs and the fact that the maximal ideal of the base acts by zero on the nonzero vector space.

## Related results

- [The total ring of fractions as a product of minimal-prime localizations](https://github.com/facebookresearch/atlas-lean/blob/69cd36c8d822d26689935d89a26b938f99672b34/graph/roadmap/RingTheory/commutative-rings/minimal-primes-and-total-fractions/total-decomposition.md)

## Sources

- C. Bakkari, S. Kabbaj and N. Mahdou, [*Trivial extensions defined by Prüfer conditions*](https://arxiv.org/pdf/0808.0275v1), J. Pure Appl. Algebra 214 (2010), 53–60, [DOI](https://doi.org/10.1016/j.jpaa.2009.04.011); locators in arXiv:0808.0275v1: §3, Theorem 3.1(1), p. 7, and §1, p. 1, for the Prüfer condition on regular ideals.
