# Idealizing a vector space over the residue field

Let $(A,\mathfrak m)$ be a commutative local ring and $E$ a nonzero vector space over its residue field. Idealizing $E$ appends a square-zero module coordinate to each element of $A$. The resulting ring is its own total ring of quotients. Two ideal-theoretic properties behave differently: Gaussianity is inherited exactly from the base, while being arithmetical also forces the base to be a field and the vector space to have dimension one.

## The ring and its maximal ideal

- [Idealization by a residue-field vector space](construction.md)
- [The maximal ideal in the residue-field idealization](maximal-ideal.md)

## Three tests on the idealization

- [Every nonzerodivisor in the residue-field idealization is a unit](total-ring.md)
- [Gaussianity is equivalent for the local ring and its residue-field idealization](gaussian-transfer.md)
- [When the residue-field idealization is arithmetical](arithmetical-test.md)

## Examples from the residue-field construction

- [Idealizing the residue field of a valuation domain that is not a field](valuation-domain-example.md)
- [A field idealized by a vector space of dimension at least two](field-example.md)
- [Idealizing the residue field of a local domain that is not a valuation domain](nonvaluation-domain-example.md)

## Related results

- [Gaussian polynomials and Gaussian rings](https://github.com/facebookresearch/atlas-lean/blob/683cb0605545be6abf54517c9defaa9b7e23c9c2/graph/roadmap/RingTheory/factorization-domains/dedekind-mertens-and-gaussian-polynomials/gaussian.md)
- [Multiplication in difference coordinates](https://github.com/facebookresearch/atlas-lean/blob/7efbc11b9b3fea060cf4b0fe0ad17be51bc6f3ab/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/amalgamated-duplication-along-an-ideal/multiplication-in-difference-coordinates.md)
- [The total ring of fractions as a product of minimal-prime localizations](https://github.com/facebookresearch/atlas-lean/blob/69cd36c8d822d26689935d89a26b938f99672b34/graph/roadmap/RingTheory/commutative-rings/minimal-primes-and-total-fractions/total-decomposition.md)

## Sources

- C. Bakkari, S. Kabbaj and N. Mahdou, [*Trivial extensions defined by Prüfer conditions*](https://arxiv.org/pdf/0808.0275v1), J. Pure Appl. Algebra 214 (2010), 53–60, [DOI](https://doi.org/10.1016/j.jpaa.2009.04.011); locators in arXiv:0808.0275v1: §1, pp. 1–2, for the definitions; §3, Theorem 3.1(1)–(3), p. 7, and Examples 3.2–3.4, p. 8, for the tests and examples above.
