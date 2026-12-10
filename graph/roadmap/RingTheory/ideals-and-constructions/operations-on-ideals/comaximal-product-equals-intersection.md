# For comaximal ideals the product equals the intersection

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $R$ be a ring and let $\mathfrak a$ and $\mathfrak b$ be [comaximal](comaximal-ideals.md) ideals of $R$, that is, $\mathfrak a + \mathfrak b = R$. Then their [product and intersection](sum-intersection-product-of-ideals.md) coincide:

$$
\mathfrak a\mathfrak b = \mathfrak a \cap \mathfrak b .
$$

## Remarks

Mathlib states this for ideals of a commutative semiring that are coprime, as [Ideal.mul_eq_inf_of_isCoprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L769 "Ideal.mul_eq_inf_of_isCoprime").

## Depends on

- [Comaximal ideals](comaximal-ideals.md)
- [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md)

## Proof depends on

- [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, Exercise (1.14) (Chinese Remainder Theorem), part (1)(a), p. 5, with its solution on p. 163.
