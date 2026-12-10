# Going down for integral extensions of a normal domain

Let $R \subseteq S$ be an inclusion of integral domains, with $R$ a subring of $S$ containing its identity. Assume that $R$ is a [normal domain](normal-domain.md), containing every element of its field of fractions that is integral over it, and that $S$ is integral over $R$: every element of $S$ is a root of a monic polynomial with coefficients in $R$. Let $\mathfrak p \subseteq \mathfrak p'$ be prime ideals of $R$, and let $\mathfrak q'$ be a prime ideal of $S$ with $\mathfrak q' \cap R = \mathfrak p'$. Then there is a prime ideal $\mathfrak q$ of $S$ with $\mathfrak q \subseteq \mathfrak q'$ and $\mathfrak q \cap R = \mathfrak p$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Normal domain](normal-domain.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../integral-extension.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [A finite-type integral commutative algebra over a commutative ring is module-finite](../integral-algebra-finite.md)
- [Integrality via the coefficients of the minimal polynomial](../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Sources

- The Stacks Project Authors, *The Stacks Project*, Proposition 10.38.7, Tag 00H8, https://stacks.math.columbia.edu/tag/00H8 (read 10 December 2026).
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf: Theorem (14.9), pp. 85–86, stated for strictly nested primes $\mathfrak p \subsetneq \mathfrak p'$. Its proof uses Theorem (10.28), p. 64, the Determinant Trick (10.2), p. 60, Lemma (14.7) and Proposition (14.8), p. 85, on the minimal polynomial of an element integral over a normal domain, and Corollary (11.20)(2), p. 69, for the primes of a localization.
