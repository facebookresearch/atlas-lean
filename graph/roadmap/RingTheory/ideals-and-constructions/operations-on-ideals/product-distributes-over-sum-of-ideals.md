# The product of ideals distributes over the sum

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $R$ be a ring and let $\mathfrak a$, $\mathfrak b$ and $\mathfrak c$ be ideals of $R$. Then the product of $\mathfrak a$ with the sum $\mathfrak b + \mathfrak c$ is the sum of the two products:

$$
\mathfrak a(\mathfrak b + \mathfrak c) = \mathfrak a\mathfrak b + \mathfrak a\mathfrak c ,
$$

where sums and products of ideals are as in [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md).

## Remarks

Mathlib states this identity for ideals of a semiring that need not be commutative, as [Ideal.mul_sup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L334 "Ideal.mul_sup"), with the sum of ideals written as their supremum.

## Depends on

- [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md)

## Proof depends on

- [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, (1.4) (Ideals), p. 3, which states the distributive law right after defining the sum, intersection and product.
