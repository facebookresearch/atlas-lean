# Idealizing the residue field of a valuation domain that is not a field

Let $V$ be a valuation domain that is not a field, with maximal ideal $\mathfrak m$ and residue field $k=V/\mathfrak m$. Use $k$ itself as the module over $V$. The resulting ring $V\ltimes k$ is Gaussian and is its own total ring of quotients, but it is not arithmetical.

## Depends on

- [Idealization by a residue-field vector space](construction.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Local ring](../local-ring.md)
- [Residue field of a local ring](../residue-field-local-ring.md)
- [Total Quotient](../../../../Algebra/not-yet-classified/perfect-torsion-determinants/total-quotient.md)
- [Gaussianity is equivalent for the local ring and its residue-field idealization](gaussian-transfer.md)
- [When the residue-field idealization is arithmetical](arithmetical-test.md)

## Proof depends on

- [Every nonzerodivisor in the residue-field idealization is a unit](total-ring.md)
- [Gaussianity is equivalent for the local ring and its residue-field idealization](gaussian-transfer.md)
- [When the residue-field idealization is arithmetical](arithmetical-test.md)

## Expansion

The further input from the base is Gaussianity of a valuation domain. The base is not a field even though the module has residue-field dimension one.

## Related results

- [The ideal ordering characterizes valuation rings](https://github.com/facebookresearch/atlas-lean/blob/6e1014c77afdddf2beee6a453635a497c75b9edf/graph/roadmap/RingTheory/valuation-rings/discrete-valuation-rings/comparable-ideals.md)

## Sources

- C. Bakkari, S. Kabbaj and N. Mahdou, [*Trivial extensions defined by Prüfer conditions*](https://arxiv.org/pdf/0808.0275v1), J. Pure Appl. Algebra 214 (2010), 53–60, [DOI](https://doi.org/10.1016/j.jpaa.2009.04.011); locators in arXiv:0808.0275v1: §3, Example 3.2, p. 8, for the nontrivial valuation-domain case with the residue field itself as module.
