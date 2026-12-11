# Idealizing the residue field of a local domain that is not a valuation domain

Let $A$ be a commutative local integral domain that is not a valuation domain. Write $\mathfrak m$ for its maximal ideal and $k=A/\mathfrak m$. The idealization $A\ltimes k$ is its own total ring of quotients and is not Gaussian.

## Depends on

- [Idealization by a residue-field vector space](construction.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Local ring](../local-ring.md)
- [Residue field of a local ring](../residue-field-local-ring.md)
- [Total Quotient](../../../../Algebra/not-yet-classified/perfect-torsion-determinants/total-quotient.md)
- [Gaussianity is equivalent for the local ring and its residue-field idealization](gaussian-transfer.md)

## Proof depends on

- [Every nonzerodivisor in the residue-field idealization is a unit](total-ring.md)
- [Gaussianity is equivalent for the local ring and its residue-field idealization](gaussian-transfer.md)

## Expansion

The remaining input is that a Gaussian local integral domain is a valuation domain. The conclusion concerns the one-stage extension by the residue field, not an iterated idealization.

## Related results

- [Gaussian polynomials and Gaussian rings](https://github.com/facebookresearch/atlas-lean/blob/683cb0605545be6abf54517c9defaa9b7e23c9c2/graph/roadmap/RingTheory/factorization-domains/dedekind-mertens-and-gaussian-polynomials/gaussian.md)
- [The ideal ordering characterizes valuation rings](https://github.com/facebookresearch/atlas-lean/blob/6e1014c77afdddf2beee6a453635a497c75b9edf/graph/roadmap/RingTheory/valuation-rings/discrete-valuation-rings/comparable-ideals.md)

## Sources

- C. Bakkari, S. Kabbaj and N. Mahdou, [*Trivial extensions defined by Prüfer conditions*](https://arxiv.org/pdf/0808.0275v1), J. Pure Appl. Algebra 214 (2010), 53–60, [DOI](https://doi.org/10.1016/j.jpaa.2009.04.011); locators in arXiv:0808.0275v1: §3, Example 3.4, p. 8, for the residue field over a nonvaluation local domain.
