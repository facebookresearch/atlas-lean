# Nagata's criterion for homogeneous elements

Let $K$ be an abelian group and $R$ a $K$-graded commutative ring with $1\ne0$ in which the product of two nonzero homogeneous elements is never $0$. Let $S$ be the set of all finite products, with the empty product $1$, of the members of a set of $K$-primes of $R$. Suppose that

- every nonzero homogeneous nonunit of $R$ is a product of irreducible elements of the [monoid of homogeneous elements](monoid-of-homogeneous-elements.md) $H(R)$, and
- the localization $S^{-1}R$ with its [grading](homogeneous-elements-of-a-localization.md) is factorially $K$-graded.

Then $R$ is factorially $K$-graded.

## Depends on

- [The monoid of homogeneous elements of a graded ring](monoid-of-homogeneous-elements.md), for $K$-primes and factorially graded rings
- [Homogeneous elements of a localization at homogeneous elements](homogeneous-elements-of-a-localization.md)
- [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [The monoid of homogeneous elements of a graded ring](monoid-of-homogeneous-elements.md)
- [Homogeneous elements of a localization at homogeneous elements](homogeneous-elements-of-a-localization.md)

## Related results

- [Nagata’s criterion for localization at a family of primes](../nagata-prime-generated.md): the case of an integral domain without a grading

## Expansion

An irreducible homogeneous element that divides an element of $S$ is one of the given primes up to a unit. The others stay irreducible in the localization, so they are prime there, and this property descends to $R$ because the given primes can be cancelled. A source check compares the statement with the cited lemma.

## Sources

- Benjamin Bechtold, *Factorially graded rings and Cox rings*, *Journal of Algebra* **369** (2012), 351–359. DOI: `10.1016/j.jalgebra.2012.07.030`. Locators for [arXiv:1201.3773v1](https://arxiv.org/pdf/1201.3773v1): Lemma 2.3, p. 3.

The proof is derived here.
