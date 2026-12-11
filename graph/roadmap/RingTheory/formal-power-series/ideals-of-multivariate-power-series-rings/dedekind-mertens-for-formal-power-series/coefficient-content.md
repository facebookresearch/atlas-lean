# The coefficient content of a formal power series

For a univariate formal power series $f=\sum_{i\geq0}a_i X^i$ over a commutative ring $R$ with identity, its **content** is the ideal

$$c(f)=(a_i\mid i\geq0)\subseteq R.$$

All coefficients are allowed in this generating family. The ideal belongs to $R$, not to $R[[X]]$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/semirings-and-formal-power-series.md), with one letter: a word of length $i$ labels the coefficient of $X^i$.
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

None; this is a definition.

## Expansion

Realize the ideal as the span in the coefficient ring of the image of the full coefficient sequence.

## Related results

- [The content ideal of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/683cb0605545be6abf54517c9defaa9b7e23c9c2/graph/roadmap/RingTheory/factorization-domains/dedekind-mertens-and-gaussian-polynomials/content-ideal.md), for a finite coefficient list.
- [A coefficient test for extension of a finitely generated ideal](https://github.com/facebookresearch/atlas-lean/blob/44e170e9ea98ccd92780d584310dbab0dec6ec19/graph/roadmap/RingTheory/formal-power-series/ideals-of-multivariate-power-series-rings/finitely-generated-coefficient-test.md), for the corresponding membership question in an extended ideal.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §1, pp. 1–2, introduction of content for a single formal variable. Published in *Proceedings of the American Mathematical Society* 144 (2016), 917–924.
