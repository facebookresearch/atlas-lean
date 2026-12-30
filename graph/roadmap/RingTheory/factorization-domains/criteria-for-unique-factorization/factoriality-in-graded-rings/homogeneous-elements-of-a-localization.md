# Homogeneous elements of a localization at homogeneous elements

Let $K$ be an abelian group and $R$ a $K$-graded commutative ring with $1\ne0$ in which the product of two nonzero homogeneous elements is never $0$. Let $S$ be a set of nonzero homogeneous elements that contains $1$ and is closed under multiplication.

1. The map $R\to S^{-1}R$ is injective, and $S^{-1}R$ is graded by $K$, where $(S^{-1}R)_w$ consists of the fractions $r/s$ with $s\in S$ and $r\in R_{w+\deg s}$. The product of two nonzero homogeneous elements of $S^{-1}R$ is never $0$.
2. The [monoid of homogeneous elements](monoid-of-homogeneous-elements.md) $H(S^{-1}R)$ is the localization of the monoid $H(R)$ at $S$.
3. If $R$ is factorially $K$-graded, then so is $S^{-1}R$. The image of a $K$-prime of $R$ in $S^{-1}R$ is a unit or a $K$-prime.

## Depends on

- [The monoid of homogeneous elements of a graded ring](monoid-of-homogeneous-elements.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Localization of rings and modules](../../../ideals-and-constructions/localization-of-rings-and-modules/README.md), for the fractions
- [Internal direct sum decompositions](../../../../Algebra/graded-structures/internal-direct-sum-decompositions/statement.md), for the components of an element

## Proof depends on

- [Injectivity of localization at non-zero-divisors](../../../ideals-and-constructions/localization-of-rings-and-modules/injectivity-at-non-zero-divisors.md), for item 1
- [Prime elements that remain nonzero nonunits after localization](../primes-after-localization.md)
- [Unique factorization tested by products of primes](../prime-factor-test.md)

## Expansion

The proof of item 3 applies the statement on prime elements for localizations of monoids to $H(R)\to H(S^{-1}R)$. A source check compares the items with the cited places.

## Sources

- Benjamin Bechtold, *Factorially graded rings and Cox rings*, *Journal of Algebra* **369** (2012), 351–359. DOI: `10.1016/j.jalgebra.2012.07.030`. Locators for [arXiv:1201.3773v1](https://arxiv.org/pdf/1201.3773v1): grading of a localization, p. 2; Proposition 2.1, p. 3, for item 3.

The proof through the monoid of homogeneous elements is derived here.
